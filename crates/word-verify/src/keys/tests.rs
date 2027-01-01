use crate::{CrateCapPolicy, ProofOptions, Verifier, VerifyReport};
use word_ast::Program;
use word_hash::ProofCache;
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(source: &str) -> Program {
    Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap()
}

fn cache_dir(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!(
        "word_keys_{name}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ))
}

fn checked(verifier: &mut Verifier<'_>, cache: &mut ProofCache) -> VerifyReport {
    let result = verifier.verify_program(cache, true);
    let cold = verifier.verify_uncached();
    let diagnostics = |r: &VerifyReport| {
        r.diagnostics
            .iter()
            .map(crate::Diagnostic::to_json)
            .collect::<Vec<_>>()
    };
    assert_eq!(diagnostics(&result), diagnostics(&cold));
    assert_eq!(result.runtime_checks, cold.runtime_checks);
    result
}

fn policy(sealed: bool) -> CrateCapPolicy {
    let mut policy = CrateCapPolicy::default();
    if sealed {
        policy
            .sealed
            .insert("arena".into(), ["raw_mem".into()].into());
    }
    policy
}

#[test]
fn relaxed_modes_prefer_strict_proofs_without_sharing_their_own_entries() {
    let dir = cache_dir("modes");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let source = (0..33)
        .map(|i| format!("fn f{i}() -> i64 ens ret == {i} {{ ret {i}; }}"))
        .collect::<String>();
    let program = word_mono::elaborate_program(&parse(&source)).unwrap();
    let mut run = |z3, runtime| {
        let mut options = ProofOptions::default();
        options.runtime_checks = runtime;
        if z3 {
            options.enable_z3();
        }
        let mut verifier = Verifier::new(&program).with_options(&options);
        let report = verifier.verify_program(&mut cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(report.runtime_checks.is_empty());
        assert!(!options.used_z3());
        report
    };
    let modes = [(false, true), (true, false), (true, true)];
    for (z3, runtime) in modes {
        assert_eq!(run(z3, runtime).cached_hits, 0);
    }
    let strict = run(false, false);
    assert_eq!(strict.cached_hits, 0);
    assert!(strict.fresh_queries > 0);
    for (z3, runtime) in modes {
        let hit = run(z3, runtime);
        assert_eq!(hit.cached_hits, 33);
        assert_eq!(hit.fresh_queries, 0);
        assert_eq!(hit.proven_obligations, strict.proven_obligations);
        assert_eq!(hit.proof_hashes["f0"], strict.proof_hashes["f0"]);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn recursive_reader_rechecks_owned_projection_evidence() {
    let source = "
        pub opaque struct Link<T> { ptr:i64, spare:i64 }
        drop Link<T>(self) eff { mem, raw_mem } {
            if self.ptr != 0 {
                if true { let value = mem.take::<T>(self.ptr, 0); }
                mem.free(self.ptr, mem.size_of::<T>());
            }
        }
        pub fn read<T>(view b:Link<T>) -> view T eff { mem, raw_mem } {
            ret mem.place::<T>(b.ptr, 0);
        }
        enum Tree { Leaf, Branch(Link<Tree>) }
        fn follow(view t:Link<Tree>) -> i64 dec t eff { mem } {
            let view node = read(t);
            match node {
                Tree::Leaf => { ret 0; }
                Tree::Branch(next) => { ret follow(next); }
            }
        }
        fn independent() -> i64 { ret 7; }";
    let dir = cache_dir("descent");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let program = |src: &str| {
        let mut p = parse(src);
        p.structs[0].crate_name = "arena".into();
        p.drops[0].crate_name = "arena".into();
        p.functions[0].crate_name = "arena".into();
        p.enums[0].crate_name = "app".into();
        for f in &mut p.functions[1..] {
            f.crate_name = "app".into();
        }
        word_mono::monomorphize_program(&p).unwrap()
    };
    let mut run = |p: Program, sealed: bool| {
        let mut verifier = Verifier::new(&p).with_cap_policy(policy(sealed));
        checked(&mut verifier, &mut cache)
    };
    let valid = run(program(source), true);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert_eq!(
        run(program(source), true).cached_hits,
        valid.total_functions
    );
    let equivalent = run(
        program(&source.replace(
            "ret mem.place::<T>(b.ptr, 0)",
            "let offset = 0; ret mem.place::<T>(b.ptr, offset)",
        )),
        true,
    );
    assert!(
        equivalent.diagnostics.is_empty(),
        "{:?}",
        equivalent.diagnostics
    );
    assert_ne!(
        equivalent.proof_hashes["follow"],
        valid.proof_hashes["follow"]
    );
    let mut missing_identity = program(source);
    let owner = missing_identity
        .structs
        .iter_mut()
        .find(|s| !s.instance_args.is_empty())
        .unwrap();
    owner.instance_args.clear();
    for (changed, sealed) in [
        (program(&source.replace("b.ptr, 0", "b.ptr, 8")), true),
        (program(&source.replace("b.ptr, 0", "b.spare, 0")), true),
        (
            program(&source.replace("self.ptr, 0", "self.spare, 0")),
            true,
        ),
        (program(&source.replace("opaque struct", "struct")), true),
        (missing_identity, true),
        (program(source), false),
    ] {
        let result = run(changed, sealed);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| d.code == "E_RECURSION_DEC_FAIL" && d.function == "follow"),
            "{:?}",
            result.diagnostics
        );
        assert_ne!(result.proof_hashes["follow"], valid.proof_hashes["follow"]);
        assert_eq!(
            result.proof_hashes["independent"],
            valid.proof_hashes["independent"]
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_dependencies_recheck_readers_and_reuse_independent_units() {
    for (source, before, after) in [
        (
            "fn lower(n:i64) -> bool { ret n >= 0; }
             fn valid(n:i64) -> bool { ret lower(n); }
             fn reader() { assert(valid(0)); }",
            "n >= 0",
            "n > 0",
        ),
        (
            "enum Response { Code(i64), Empty }
             fn get_code() -> Response { ret Response::Code(1); }
             fn reader() { match get_code() { Response::Code(n) => { assert(n == 1); }, _ => {} } }",
            "Code(1)",
            "Code(2)",
        ),
        (
            "ghost fn lower(n:i64) -> bool { ret n >= 0; }
             ghost fn valid(n:i64) -> bool { ret lower(n); }
             fn reader() { assert(valid(0)); }",
            "n >= 0",
            "n > 0",
        ),
        (
            "struct Counter { limit:i64, ghost count:i64 = 0 }
             fn reader() { let c = Counter { limit:2 }; assert(c.count == 0); }",
            "count:i64 = 0",
            "count:i64 = 1",
        ),
        (
            "struct Cell { address:i64 }
             impl Cell { fn clear(view self, p:i64) eff { mem, raw_mem } {} }
             fn reader(view c:Cell, p:i64) eff { mem, raw_mem } { c.clear(p); mem.free(p, 8); }",
            "raw_mem } {}",
            "raw_mem } { mem.free(p, 8); }",
        ),
    ] {
        let dir = cache_dir("reader");
        let mut cache = ProofCache::load(dir.to_str().unwrap());
        let mut run = |src: &str| {
            let p = word_mono::elaborate_program(&parse(&format!("{src} fn independent() {{}}")))
                .unwrap();
            let mut verifier = Verifier::new(&p);
            checked(&mut verifier, &mut cache)
        };
        let first = run(source);
        assert!(
            first.diagnostics.is_empty(),
            "{source} {:?}",
            first.diagnostics
        );
        assert_eq!(run(source).cached_hits, first.total_functions, "{source}");
        let changed = run(&source.replace(before, after));
        assert!(
            changed.diagnostics.iter().any(|d| d.function == "reader"),
            "{source} {:?}",
            changed.diagnostics
        );
        assert_ne!(changed.proof_hashes["reader"], first.proof_hashes["reader"]);
        assert_eq!(changed.cached_hits, 1, "{source}");
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn runtime_guard_requires_the_current_model_extent() {
    let src = "
        struct Buffer { used:i64, limit:i64, slots:[i64; 3] }
        model count:i64 = used
        model data:Seq<i64> = seq_view(slots, used)
        impl Buffer {
            pub fn read(view self, i:i64{0..self.count}) -> i64 { ret self.slots[i]; }
        }
        fn reader(view b:Buffer, i:i64) -> i64 { ret b.read(i); }
        fn independent() {}";
    let dir = cache_dir("guard");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |source: &str, enabled| {
        let p = word_mono::elaborate_program(&parse(source)).unwrap();
        let mut options = ProofOptions::default();
        options.runtime_checks = enabled;
        let mut verifier = Verifier::new(&p).with_options(&options);
        checked(&mut verifier, &mut cache)
    };
    let valid = run(src, true);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert!(valid
        .runtime_checks
        .keys()
        .any(|(_, _, kind)| *kind == word_hir::RuntimeCheck::VecIndex));
    assert_eq!(run(src, true).cached_hits, valid.total_functions);
    let strict = run(src, false);
    assert_eq!(strict.cached_hits, 0);
    assert!(strict.diagnostics.iter().any(|d| d.function == "reader"));
    let changed = run(&src.replace("slots, used", "slots, limit"), true);
    assert_eq!(changed.cached_hits, 1);
    assert!(
        changed.diagnostics.iter().any(|d| d.function == "reader"),
        "{:?}",
        changed.diagnostics
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn trusted_model_depends_on_the_representation_seal() {
    let mut p = parse(
        "
        pub opaque struct Storage { ptr:i64 }
        opaque struct Buffer { raw:Storage, n:i64 }
        model data:Seq<i64> = trusted_model(n)
        fn reader(view b:Buffer) -> i64 ens trusted_model(ret == seq_len(b.data)) { ret b.n; }
        fn independent() {}",
    );
    p.structs[0].crate_name = "arena".into();
    let dir = cache_dir("model");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut unrelated = Verifier::new(&p).with_cap_policy(policy(true));
    assert!(checked(&mut unrelated, &mut cache)
        .diagnostics
        .iter()
        .any(|d| d.code == "E_MODEL_AUTHORITY"));
    let mut run = |sealed| {
        let mut caps = policy(sealed);
        caps.model_sources
            .insert(String::new(), ["arena".into()].into());
        let mut verifier = Verifier::new(&p).with_cap_policy(caps);
        checked(&mut verifier, &mut cache)
    };
    let valid = run(true);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert_eq!(run(true).cached_hits, valid.total_functions);
    let invalid = run(false);
    assert!(invalid
        .diagnostics
        .iter()
        .any(|d| d.code == "E_MODEL_AUTHORITY"));
    assert_ne!(invalid.proof_hashes["reader"], valid.proof_hashes["reader"]);
    assert_eq!(invalid.cached_hits, 1);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn layout_only_container_instances_reuse_all_proofs() {
    let dir = cache_dir("layout");
    let cache = word_hash::CrateProofCache::new(&dir, "containers");
    let run = |name: &str, fields: &str| {
        let src = format!(
            "
            struct {name} {{ {fields} }}
            struct RawBuf<T> {{ ptr:i64 }}
            drop RawBuf<T>(self) eff {{mem,raw_mem}} {{
                let width = mem.size_of::<T>();
                assert(width > 0);
                mem.free(self.ptr,width);
            }}
            fn raw_push<T>(inout b:RawBuf<T>, own x:T) eff {{mem,raw_mem}} {{
                mem.put::<T>(b.ptr,mem.size_of::<T>(),x);
            }}
            fn raw_get<T>(view b:RawBuf<T>)->T eff {{mem,raw_mem}} {{
                ret mem.copy::<T>(b.ptr,mem.size_of::<T>());
            }}
            struct Vec<T> {{ buf:RawBuf<T> }}
            impl<T> Vec<T> {{
                fn push(inout self,own x:T) eff {{mem,raw_mem}} {{ raw_push(self.buf,x); }}
                fn sort_by<F:Fn(view T,view T)->bool>(inout self,cmp:F)->bool eff {{mem,raw_mem}} {{
                    let a = raw_get(self.buf);
                    ret cmp(a,a);
                }}
            }}
            fn compare(view a:{name},view b:{name})->bool {{ ret true; }}
            fn driver(inout v:Vec<{name}>,own x:{name})->bool eff {{mem,raw_mem}} {{
                v.push(x);
                ret v.sort_by(compare);
            }}"
        );
        let mut p =
            word_mono::elaborate_program_with(&parse(&src), crate::checked_closure_plan).unwrap();
        for f in &mut p.functions {
            if matches!(f.name.as_str(), "driver" | "compare") {
                f.crate_name = "driver".into();
            }
        }
        let report = Verifier::new(&p).verify_program_with_crate_cache(&cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let mut keys = std::collections::BTreeMap::new();
        for f in &p.functions {
            if let Some(origin) = &f.mono_origin {
                if !word_ast::is_closure_body_name(&f.name) {
                    keys.insert(origin.clone(), report.proof_hashes[&f.name].clone());
                }
            }
        }
        for (key, digest) in &report.proof_hashes {
            if key.starts_with("drop$") {
                keys.insert(key.replace(name, "T"), digest.clone());
            }
        }
        (keys, report)
    };
    let (first, cold) = run("Rec", "a:i64,b:i64");
    assert!(cold.fresh_queries > 0);
    assert!(first.len() >= 6, "{first:?}");
    let (same, warm) = run("Item", "id:u64,score:i64");
    assert_eq!(first, same);
    assert_eq!((warm.cached_hits, warm.fresh_queries), (first.len(), 0));
    let (small, _) = run("Small", "x:i64");
    let (packed, _) = run("Packed", "a:i32,b:i32,c:i32,d:i32");
    for (key, digest) in &first {
        let reads_layout = key.starts_with("raw_") || key.starts_with("drop$");
        assert_eq!(digest != &small[key], reads_layout, "{key}");
        assert_eq!(digest != &packed[key], reads_layout, "{key}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dependency_keys_follow_referenced_symbols() {
    let dir = cache_dir("symbols");
    let cache = word_hash::CrateProofCache::new(&dir, "app");
    let src = "
        pub struct Data { n:i64 } inv n>=0
        pub fn read(view d:Data)->i64 req d.n>=0 ens ret>=0 { ret d.n; }
        pub fn other()->i64 ens ret>=1 { ret 2; }
        fn caller(view d:Data)->i64 ens ret>=0 { ret dep::read(d); }";
    let run = |source: &str| {
        let mut p = parse(source);
        p.structs[0].crate_name = "dep".into();
        for f in &mut p.functions {
            f.crate_name = if f.is_pub { "dep" } else { "app" }.into();
        }
        let abi = word_hash::crate_abi_hash("dep", &p, &Default::default(), None);
        let report = Verifier::new(&p)
            .with_dep_abi_hashes([("dep".into(), abi.clone())].into())
            .verify_program_with_crate_cache(&cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        (
            abi,
            report.proof_hashes["caller"].clone(),
            report.cached_hits,
        )
    };
    let (abi, key, _) = run(src);
    for source in [
        src.replace("ret>=1", "ret>=2"),
        format!("{src} pub fn extra() {{}}"),
    ] {
        let (changed, same, hits) = run(&source);
        assert_ne!(changed, abi);
        assert_eq!(same, key);
        assert_eq!(hits, 1);
    }
    assert_eq!(run(&src.replace("ret 2", "ret 3")).1, key);
    for source in [
        src.replace("req d.n>=0", "req d.n>=-1"),
        src.replace("ens ret>=0 { ret d.n", "ens ret==d.n { ret d.n"),
        src.replace("n:i64", "n:i64, flag:bool"),
        src.replace("inv n>=0", "inv n>=1"),
    ] {
        let (_, changed, hits) = run(&source);
        assert_ne!(changed, key);
        assert_eq!(hits, 0);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn layout_keys_preserve_contracts_and_struct_obligations() {
    let key = |name: &str, declaration: &str, guarantee: &str| {
        let p = word_mono::elaborate_program(&parse(&format!(
            "{declaration}
             fn stride<T>(view x:T)->i64 ens {guarantee} {{ ret mem.size_of::<T>(); }}
             fn driver(view x:{name})->i64 {{ ret stride(x); }}"
        )))
        .unwrap();
        let f = p
            .functions
            .iter()
            .find(|f| f.mono_origin.as_deref() == Some("stride"))
            .unwrap();
        let report = Verifier::new(&p).verify_uncached();
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report.proof_hashes[&f.name].clone()
    };
    let decl = "struct Rec { x:i64, y:i64 }";
    let plain = key("Rec", decl, "ret>0");
    assert_eq!(
        plain,
        key("Item", "struct Item { id:u64, score:i64 }", "ret>0")
    );
    assert_ne!(plain, key("Rec", decl, "ret==16"));
    for guarded in [
        "struct Rec { x:i64, y:i64 } inv x>=0",
        "struct Rec { x:i64{0..100}, y:i64 }",
        "struct Rec { x:i64, y:i64 = 1 }",
        "struct Rec { x:i64, y:i64 } model count:i64 = x",
        "struct Rec { x:i64, y:i64 } drop Rec(self) {}",
    ] {
        let guarded_key = key("Rec", guarded, "ret>0");
        assert_ne!(plain, guarded_key);
        assert_ne!(
            guarded_key,
            key("Item", &guarded.replace("Rec", "Item"), "ret>0")
        );
    }
}

fn sort_program(owner: &str, client: &str) -> (Program, CrateCapPolicy) {
    try_sort_program(owner, client).unwrap()
}

fn try_sort_program(owner: &str, client: &str) -> Result<(Program, CrateCapPolicy), String> {
    sort_with_dependencies(owner, client, &[])
}

fn sort_with_dependencies(
    owner: &str,
    client: &str,
    dependencies: &[(&str, &str)],
) -> Result<(Program, CrateCapPolicy), String> {
    let mut program = Program::default();
    for (i, (owner, source)) in [
        (
            "std-core",
            include_str!("../../../../std/word-std/crates/std-core/src/lib.word"),
        ),
        (
            "storage",
            include_str!("../../../../std/word-std/crates/std-alloc/src/lib.word"),
        ),
        (
            "std-collections",
            include_str!("../../../../std/word-std/crates/std-collections/src/lib.word"),
        ),
    ]
    .into_iter()
    .chain(dependencies.iter().copied())
    .chain([(owner, client)])
    .enumerate()
    {
        let mut part = Parser::with_known_types_and_file(
            tokenize(source).unwrap(),
            Default::default(),
            program.structs.iter().map(|s| s.name.clone()).collect(),
            program.enums.iter().map(|e| e.name.clone()).collect(),
            i as u32,
        )
        .parse_program_raw()
        .unwrap();
        macro_rules! extend {
            ($($field:ident),*) => {
                $(for item in &mut part.$field {
                    item.crate_name = owner.to_string();
                }
                program.$field.append(&mut part.$field);)*
            };
        }
        extend!(
            functions,
            structs,
            enums,
            ifaces,
            iface_impls,
            drops,
            consts
        );
    }
    let mut policy = CrateCapPolicy {
        crate_name: match owner {
            "std-collections" => "root",
            _ => owner,
        }
        .into(),
        ..Default::default()
    };
    policy
        .sealed
        .insert("storage".into(), ["raw_mem".into()].into());
    policy
        .model_sources
        .insert("std-collections".into(), ["storage".into()].into());
    policy
        .crate_budgets
        .insert(owner.into(), ["mem".into()].into());
    policy
        .crate_budgets
        .insert("std-collections".into(), ["mem".into()].into());
    let p = word_mono::elaborate_program_with(&program, |resolved| {
        crate::checked_closure_plan_with_policy(resolved, &policy)
    })?;
    Ok((p, policy))
}

fn sort_keys(name: &str, cmp: &str, init: &str) -> std::collections::BTreeMap<String, String> {
    owned_sort_keys("client", name, cmp, init, false)
}

fn owned_sort_keys(
    owner: &str,
    name: &str,
    cmp: &str,
    init: &str,
    effect: bool,
) -> std::collections::BTreeMap<String, String> {
    let src = format!("pub struct Rec {{ a:i64, b:i64 }} pub struct Item {{ id:i64, score:i64 }}
        fn driver(inout xs:Vec<{name}>, direction:i64) eff {{mem}} {{ let dir:i64 = {init}; xs.sort_by(|a,b| {cmp}); }}");
    sort_proof_keys(owner, name, &src, effect).0
}

fn sort_proof_keys(
    owner: &str,
    name: &str,
    src: &str,
    effect: bool,
) -> (std::collections::BTreeMap<String, String>, String, String) {
    let (p, policy) = sort_program(owner, src);
    let mut v = Verifier::new(&p).with_cap_policy(policy);
    prepared_sort_keys(&mut v, owner, name, effect)
}

fn prepared_sort_keys(
    v: &mut Verifier<'_>,
    owner: &str,
    name: &str,
    effect: bool,
) -> (std::collections::BTreeMap<String, String>, String, String) {
    v.prepare();
    let frozen = &mut v.frozen;
    let p = frozen.program;
    let mut seen = std::collections::BTreeSet::new();
    let mut pending = vec![format!("{owner}::driver")];
    while let Some(key) = pending.pop() {
        if seen.insert(key.clone()) {
            pending.extend(
                frozen
                    .call_graph
                    .edges
                    .get(&key)
                    .into_iter()
                    .flatten()
                    .cloned(),
            );
        }
    }
    if effect {
        let callback = seen
            .iter()
            .find(|s| word_ast::is_closure_body_name(s.rsplit("::").next().unwrap()))
            .unwrap();
        let effects = frozen.fn_effects.get_mut(callback).unwrap();
        assert!(effects.is_empty());
        effects.insert(
            word_cap::EffectSource {
                effect: "io".into(),
                origin: owner.into(),
                via_type: None,
            },
            None,
        );
    }
    let units = p
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| {
            seen.contains(&crate::fn_canonical_key(f))
                && (f.name == "driver" || f.mono_origin.is_some())
        })
        .map(|(i, _)| super::UnitId::Function(i))
        .collect();
    let mut keys = std::collections::BTreeMap::new();
    let env = frozen.environment(&frozen.options);
    let view_capture = p.functions.iter().any(|f| {
        f.crate_name == owner
            && f.name == "driver"
            && f.params
                .iter()
                .any(|p| p.ownership == word_ast::Ownership::View)
    });
    for group in frozen.proof_groups(units) {
        assert!(group.reusable);
        for key in group.keys(&env) {
            let f = key.unit.declaration(frozen);
            if view_capture {
                let canonical = crate::fn_canonical_key(f);
                if word_ast::is_static_instance_name(&f.name) {
                    assert!(
                        !key.aliases.forwarded_captures(&canonical).is_empty(),
                        "{canonical}"
                    );
                    assert!(frozen.capture_facts(&canonical, &key.aliases).is_none());
                } else if f.crate_name == owner {
                    assert!(key.aliases.forwarded_captures(&canonical).is_empty());
                    let mut cx = crate::UnitCx::new(frozen);
                    cx.verify_with_aliases(key.unit, key.aliases.clone());
                    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
                }
            }
            let id = word_hash::proof_name(&f.name).replace(name, "T");
            assert!(keys.insert(id, key.digest).is_none());
        }
    }
    for helper in [
        "Vec__m_sort_by$mono",
        "sort_sift$mono",
        "sort_heap$mono",
        "sort_prefix$mono",
        "try_insertion$mono",
    ] {
        assert!(keys.contains_key(helper), "{helper} {keys:?}");
    }
    let callback = keys.remove("$closure").unwrap();
    let driver = keys.remove("driver").unwrap();
    (keys, callback, driver)
}

#[test]
fn sort_keys_ignore_unreferenced_target_sources() {
    let src = "pub struct Rec { a:i64, b:i64 }
        fn driver(inout xs:Vec<Rec>) eff {mem} { xs.sort_by(|a,b| cmp_i64(a.a,b.a)); }";
    let baseline = sort_proof_keys("app", "Rec", src, false).0;
    assert!(baseline.len() >= 16);
    for (package, effect, library, target) in [
        (
            "std-os",
            "os",
            include_str!("../../../../std/word-std/crates/std-os/src/lib.word"),
            include_str!("../../../../std/word-std/crates/std-os/src/exec_sh.word"),
        ),
        (
            "std-fs",
            "fs",
            include_str!("../../../../std/word-std/crates/std-fs/src/lib.word"),
            include_str!("../../../../std/word-std/crates/std-fs/src/sys_apple.word"),
        ),
    ] {
        let client = format!("use {}::*; {src}", package.replace('-', "_"));
        let (p, mut policy) =
            sort_with_dependencies("app", &client, &[(package, library), (package, target)])
                .unwrap();
        policy
            .crate_budgets
            .insert(package.into(), ["mem".into(), effect.into()].into());
        let context = [
            (package.into(), word_hash::sha256_hex(library.as_bytes())),
            (
                format!("target-source:{package}"),
                word_hash::sha256_hex(target.as_bytes()),
            ),
        ]
        .into();
        let mut v = Verifier::new(&p)
            .with_cap_policy(policy)
            .with_dep_abi_hashes(context);
        assert_eq!(
            baseline,
            prepared_sort_keys(&mut v, "app", "Rec", false).0,
            "{package}"
        );
    }
}

#[test]
fn target_sources_and_budgets_follow_the_callee() {
    for package in ["std-os", "std-fs"] {
        let mut p = parse("pub fn read() -> i64 {ret 1;} fn caller() -> i64 {ret read();}");
        p.functions[0].crate_name = package.into();
        p.functions[1].crate_name = "app".into();
        let key = |target: &str, allowed: &str| {
            let mut policy = CrateCapPolicy::for_crate("app", Default::default());
            policy
                .crate_budgets
                .insert(package.into(), [allowed.into()].into());
            let mut v = Verifier::new(&p)
                .with_cap_policy(policy)
                .with_dep_abi_hashes([(format!("target-source:{package}"), target.into())].into());
            v.prepare();
            let group = v
                .frozen
                .proof_groups(vec![super::UnitId::Function(1)])
                .remove(0);
            assert!(group.reusable);
            group.keys("test").remove(0).digest
        };
        assert_ne!(key("one", "mem"), key("two", "mem"));
        assert_ne!(key("one", "mem"), key("one", "io"));
    }
}

#[test]
fn sort_proofs_across_crates() {
    for (name, cmp) in [("Rec", "cmp_i64(a.a,b.a)"), ("i64", "cmp_i64(a,b)")] {
        let keys = |owner, effect| owned_sort_keys(owner, name, cmp, "direction", effect);
        let alpha = keys("alpha", false);
        for owner in ["beta", "std-collections", "root", "a_app", "rec16", "zeta"] {
            let other = keys(owner, false);
            assert_eq!(alpha, other, "{owner} {name}");
        }
        let noisy = keys("alpha", true);
        assert_ne!(alpha["sort_sift$mono"], noisy["sort_sift$mono"]);
        assert_ne!(
            noisy["sort_sift$mono"],
            keys("beta", true)["sort_sift$mono"]
        );
    }
}

#[test]
fn sort_proofs() {
    let plain = sort_keys("Rec", "cmp_i64(a.a,b.a)", "direction");
    assert_eq!(plain, sort_keys("Item", "cmp_i64(a.id,b.id)", "direction"));
    for (name, left, right) in [("Rec", "a.a", "b.a"), ("i64", "a", "b")] {
        let direct = sort_keys(name, &format!("cmp_i64({left},{right})"), "direction");
        let cmp = format!("cmp_i64({left} +% dir,{right})");
        let reverse = format!("cmp_i64({right} -% dir,{left})");
        let opaque = sort_keys(name, &cmp, "direction");
        for (key, digest) in &direct {
            assert_eq!(digest, &opaque[key], "{name} {key}");
        }
        let fixed = sort_keys(name, &cmp, "1");
        assert_eq!(fixed, sort_keys(name, &reverse, "1"));
        assert_eq!(fixed, opaque);
    }
}

#[test]
fn sort_capture_facts_belong_to_the_callback() {
    let run = |req: &str, init: &str| {
        let src = format!(
            "fn driver(inout xs:Vec<i64>, n:i64) {req} eff {{mem}} {{
            let k:i64 = {init};
            xs.sort_by(|a,b| cmp_i64(a +% k,b));
        }}"
        );
        sort_proof_keys("client", "i64", &src, false)
    };
    let plain = sort_keys("i64", "cmp_i64(a,b)", "direction");
    assert!(plain.len() >= 16, "{plain:?}");
    for [(left, a, _), (right, b, _)] in [
        [run("", "3"), run("", "4")],
        [run("req n >= 0", "n"), run("req n >= 1", "n")],
    ] {
        assert_eq!(left, plain);
        assert_eq!(right, plain);
        assert_ne!(a, b);
    }
}

#[test]
fn sort_copy_captures_reuse_seed_layout() {
    let seed = owned_sort_keys(
        "std-collections",
        "Seed16",
        "cmp_i64(a.a,b.a)",
        "direction",
        false,
    );
    for (ty, field) in [("Rec", "a"), ("Item", "id")] {
        let src = format!("pub struct Rec {{ a:i64, b:i64 }} pub struct Item {{ id:i64, score:i64 }}
            fn driver(inout xs:Vec<{ty}>) eff {{mem}} {{
                let k:i64 = 1;
                let reverse = true;
                xs.sort_by(|a,b| if reverse {{cmp_i64(b.{field} +% k,a.{field})}} else {{cmp_i64(a.{field},b.{field})}});
            }}");
        let (helpers, _, _) = sort_proof_keys("client", ty, &src, false);
        assert_eq!(helpers, seed);
    }
}

#[test]
fn sort_literal_edit_rechecks_only_client_code() {
    let dir = cache_dir("sort_edit");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    for k in [3, 4] {
        let src = format!(
            "fn driver(inout xs:Vec<i64>) eff {{mem}} {{
            let k = {k};
            xs.sort_by(|a,b| cmp_i64(a +% k,b));
        }}"
        );
        let (p, policy) = sort_program("client", &src);
        let mut v = Verifier::new(&p).with_cap_policy(policy);
        let report = v.verify_program(&mut cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        if k == 3 {
            assert!(report.fresh_queries > 0);
            continue;
        }
        let mut declarations = crate::UnitCx::new(&v.frozen);
        declarations.verify_iface_decls_and_bounds("");
        declarations.verify_iface_impls_inner("", false);
        declarations.verify_extern_contracts("");
        let mut client_queries = 0;
        let mut clients = 0;
        for (i, f) in p.functions.iter().enumerate() {
            if f.crate_name == "client" {
                let mut cx = crate::UnitCx::new(&v.frozen);
                cx.verify_fn(super::UnitId::Function(i));
                client_queries += cx.fresh_queries.get();
                clients += 1;
            }
        }
        assert_eq!(clients, 2);
        assert_eq!(report.total_functions - report.cached_hits, clients);
        assert_eq!(
            report.fresh_queries,
            declarations.fresh_queries.get() + client_queries
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

const SORT_CHAIN: &str = "
    struct Rec { a:i64, b:i64 }
    enum Order { Less, Equal, Greater }
    struct RawBuf<T> { x:T, y:T }
    struct Vec<T> { buf:RawBuf<T> }
    fn sift_down<T,F:Fn(view T,view T)->Order>(view b:RawBuf<T>,view cmp:F)->Order {
        let width = mem.size_of::<T>();
        assert(width > 0);
        ret cmp(b.x,b.y);
    }
    fn heap_sort<T,F:Fn(view T,view T)->Order>(view b:RawBuf<T>,view cmp:F)->Order {
        ret sift_down(b,cmp);
    }
    impl<T> Vec<T> {
        fn sort_by<F:Fn(view T,view T)->Order>(view self,cmp:F)->Order {
            ret heap_sort(self.buf,cmp);
        }
    }
    fn driver(view v:Vec<Rec>,dir:i64)->Order {
        ret v.sort_by(|a,b| if a.a < b.a {Order::Less} else {Order::Greater});
    }";

fn expand_sort(src: &str) -> Program {
    word_mono::elaborate_program_with(&parse(src), crate::checked_closure_plan).unwrap()
}

fn check_bad_sort(guard: &str, contract: &str, result: &str, code: &str) {
    let dir = cache_dir(&format!("bad_sort_{code}"));
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let call = "ret w.bad_sort(|a,b| if a +% k < b {Order::Less} else {Order::Greater});";
    for body in [guard.replace("CALL", call), call.to_owned()] {
        let p = expand_sort(&format!(
            "enum Order {{ Less, Greater }}
            struct Wrap<T> {{ x:T, y:T }}
            impl<T> Wrap<T> {{
                fn bad_sort<F:Fn(view T,view T)->Order>(view self,cmp:F)->i64 {contract} {{
                    let order = cmp(self.x,self.y);
                    ret {result};
                }}
            }}
            fn driver(view w:Wrap<i64>,k:i64)->i64 {{ {body} }}"
        ));
        let mut v = Verifier::new(&p);
        v.prepare();
        let helper = p
            .functions
            .iter()
            .find(|f| f.mono_origin.as_deref() == Some("Wrap__m_bad_sort"))
            .unwrap();
        assert!(v
            .frozen
            .forwarded_captures(helper, &Default::default())
            .is_some());
        let report = checked(&mut v, &mut cache);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == code && d.function == helper.name),
            "{body}: {:?}",
            report.diagnostics
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn forwarded_capture_contradiction_cannot_prove_postcondition() {
    check_bad_sort(
        "if k == 0 { if k != 0 { CALL } } ret 0;",
        "ens ret == 999",
        "0",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn forwarded_capture_contradiction_cannot_prove_division() {
    check_bad_sort(
        "if k > 0 && k < 0 { CALL } ret 0;",
        "",
        "1 / 0",
        "E_DIV_BY_ZERO",
    );
}

#[test]
fn sort_chain_reuses_helpers_across_callback_changes() {
    let dir = cache_dir("chain");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut clients = std::collections::BTreeSet::new();
    let mut run = |src: &str| {
        let p = expand_sort(src);
        let mut verifier = Verifier::new(&p);
        let report = checked(&mut verifier, &mut cache);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        let mut keys = std::collections::BTreeMap::new();
        let mut client_queries = 0;
        for (i, f) in p.functions.iter().enumerate() {
            if (f.name == "driver" || word_ast::is_closure_body_name(&f.name))
                && clients.insert(report.proof_hashes[&f.name].clone())
            {
                let mut cx = crate::UnitCx::new(&verifier.frozen);
                cx.verify_fn(super::UnitId::Function(i));
                client_queries += cx.fresh_queries.get();
            }
            if let Some(origin) = &f.mono_origin {
                let id = if word_ast::is_closure_body_name(&f.name) {
                    "callback"
                } else {
                    origin
                };
                keys.insert(id.to_owned(), report.proof_hashes[&f.name].clone());
            }
        }
        let helper_queries = report.fresh_queries.checked_sub(client_queries).unwrap();
        (keys, report.cached_hits, helper_queries)
    };
    let (first, _, cold) = run(SORT_CHAIN);
    assert!(cold > 0);
    let renamed = SORT_CHAIN
        .replace("Rec", "Item")
        .replace("a:i64, b:i64", "id:i64, score:i64")
        .replace(".a ", ".id ");
    let captured = renamed.replace("a.id < b.id", "b.id +% dir < a.id");
    let fixed = captured
        .replace("ret v.sort_by", "let k = 3; ret v.sort_by")
        .replace("+% dir", "+% k");
    let bounded = captured.replace("dir:i64)->Order", "dir:i64)->Order req dir >= 0");
    let aggregate = captured
        .replace("fn driver", "struct Offset { value:i64 } fn driver")
        .replace("dir:i64", "offset:Offset, small:u8, large:u64")
        .replace(
            "|a,b| if",
            "|a,b| { let saved = offset; ret if small > 0 && large > 0 &&",
        )
        .replace("+% dir", "+% saved.value")
        .replace("Order::Greater});", "Order::Greater}; });");
    let mut callbacks = std::collections::BTreeSet::new();
    for src in [
        &renamed,
        &captured.replace("Item", "Rec"),
        &captured,
        &fixed,
        &fixed.replace("k = 3", "k = 4"),
        &bounded,
        &bounded.replace("dir >= 0", "dir >= 1"),
        &aggregate,
    ] {
        let (next, hits, fresh) = run(src);
        for helper in ["sift_down", "heap_sort", "Vec__m_sort_by"] {
            assert_eq!(first[helper], next[helper], "{helper}");
        }
        assert_ne!(first["callback"], next["callback"]);
        let rename_only = src == &captured;
        assert_eq!(
            callbacks.insert(next["callback"].clone()),
            !rename_only,
            "{src}"
        );
        assert_eq!((hits, fresh), (if rename_only { 5 } else { 3 }, 0), "{src}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sort_capture_constraints_stay_at_the_boundary_and_callback() {
    let dir = cache_dir("sort_guard");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let source = SORT_CHAIN.replace("a.a < b.a", "a.a +% (1 / dir) < b.a");
    let guarded = source.replace("dir:i64)->Order", "dir:i64)->Order req dir > 0");
    let p = expand_sort(&guarded);
    let mut v = Verifier::new(&p);
    let report = checked(&mut v, &mut cache);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let helper = p
        .functions
        .iter()
        .find(|f| f.mono_origin.as_deref() == Some("sift_down"))
        .unwrap();
    let callback = p
        .functions
        .iter()
        .find(|f| word_ast::is_closure_body_name(&f.name))
        .unwrap();
    let helper_key = crate::fn_canonical_key(helper);
    let callback_key = crate::fn_canonical_key(callback);
    let forwards = |v: &Verifier<'_>| {
        v.frozen
            .forwarded_captures(helper, &Default::default())
            .is_some()
    };
    assert!(forwards(&v));
    let facts = v.frozen.capture_lengths.remove(&callback_key).unwrap();
    assert!(!forwards(&v));
    v.frozen.capture_lengths.insert(callback_key, facts.clone());
    v.frozen.capture_lengths.insert(helper_key, facts);
    assert!(!forwards(&v));

    let p = expand_sort(&source);
    let rejected = checked(&mut Verifier::new(&p), &mut cache);
    assert_eq!(rejected.cached_hits, 3);
    assert!(
        rejected
            .diagnostics
            .iter()
            .any(|d| d.code == "E_DIV_BY_ZERO" && word_ast::is_closure_body_name(&d.function)),
        "{:?}",
        rejected.diagnostics
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sort_slice_capture_preserves_bounds() {
    let key = |len: usize| {
        let src = SORT_CHAIN
            .replace(
                "dir:i64)->Order",
                &format!("view s:Slice<i64>)->Order req s.len == {len}"),
            )
            .replace("a.a < b.a", "a.a +% s[0] < b.a");
        let p = expand_sort(&src);
        let mut v = Verifier::new(&p);
        v.prepare();
        let i = p
            .functions
            .iter()
            .position(|f| f.mono_origin.as_deref() == Some("sift_down"))
            .unwrap();
        let f = &p.functions[i];
        assert_eq!(
            f.params.last().unwrap().ownership,
            word_ast::Ownership::View
        );
        assert!(v
            .frozen
            .capture_lengths
            .contains_key(&crate::fn_canonical_key(f)));
        assert!(v
            .frozen
            .forwarded_captures(f, &Default::default())
            .is_some());
        v.frozen.proof_groups(vec![super::UnitId::Function(i)])[0]
            .keys("test")
            .remove(0)
            .digest
    };
    assert_eq!(key(1), key(2));
}

#[test]
fn sort_capture_erasure_requires_an_empty_contract() {
    let src = SORT_CHAIN.replace("a.a < b.a", "a.a +% dir < b.a");
    let original = expand_sort(&src);
    let contract = parse("fn f(k:i64{0..=10}) req true ens true {}")
        .functions
        .remove(0);
    let key = |p: &Program, erased| {
        let mut v = Verifier::new(p);
        v.prepare();
        let i = p
            .functions
            .iter()
            .position(|f| f.mono_origin.as_deref() == Some("sift_down"))
            .unwrap();
        assert_eq!(
            v.frozen
                .forwarded_captures(&p.functions[i], &Default::default())
                .is_some(),
            erased
        );
        v.frozen.proof_groups(vec![super::UnitId::Function(i)])[0]
            .keys("test")
            .remove(0)
            .digest
    };
    let plain = key(&original, true);
    for field in ["req", "ens", "refinement"] {
        let mut p = original.clone();
        let callback = p
            .functions
            .iter_mut()
            .find(|f| word_ast::is_closure_body_name(&f.name))
            .unwrap();
        match field {
            "req" => callback.requires.clone_from(&contract.requires),
            "ens" => callback.ensures.clone_from(&contract.ensures),
            _ => callback.params[0]
                .refinement
                .clone_from(&contract.params[0].refinement),
        }
        assert_ne!(plain, key(&p, false), "{field}");
    }
}

#[test]
fn sort_callback_obligations_remain_separate() {
    let dir = cache_dir("overflow");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let valid = expand_sort(SORT_CHAIN);
    assert!(checked(&mut Verifier::new(&valid), &mut cache)
        .diagnostics
        .is_empty());
    let overflow = expand_sort(&SORT_CHAIN.replace("a.a < b.a", "a.a + dir < b.a"));
    let rejected = checked(&mut Verifier::new(&overflow), &mut cache);
    assert!(
        rejected
            .diagnostics
            .iter()
            .any(|d| d.code == "E_INT_OVERFLOW" && word_ast::is_closure_body_name(&d.function)),
        "{:?}",
        rejected.diagnostics
    );
    std::fs::remove_dir_all(dir).unwrap();
    let noisy = SORT_CHAIN
        .replace(
            "fn driver",
            "fn noisy()->i64 eff {io} { io.println(1); ret 0; } fn driver",
        )
        .replace("a.a < b.a", "a.a +% dir < noisy()");
    let err =
        word_mono::elaborate_program_with(&parse(&noisy), crate::checked_closure_plan).unwrap_err();
    assert!(err.contains("E_CLOSURE_EFFECT"), "{err}");
}

#[test]
fn sort_keys_retain_layout_and_drop_obligations() {
    let key = |src: &str| {
        let p = expand_sort(src);
        let mut v = Verifier::new(&p);
        v.prepare();
        let i = p
            .functions
            .iter()
            .position(|f| f.mono_origin.as_deref() == Some("sift_down"))
            .unwrap();
        v.frozen.proof_groups(vec![super::UnitId::Function(i)])[0]
            .keys("test")
            .remove(0)
            .digest
    };
    let independent = SORT_CHAIN.replace("mem.size_of::<T>()", "8");
    let plain = key(&independent);
    for (name, decl) in [
        ("WithInv", "struct WithInv { a:i64, b:i64 } inv a>=0"),
        ("Refined", "struct Refined { a:i64{0..100}, b:i64 }"),
        (
            "Noisy",
            "struct Noisy { a:i64, b:i64 } drop Noisy(self) eff {io} { io.println(1); }",
        ),
    ] {
        assert_ne!(
            plain,
            key(&independent
                .replace("struct Rec { a:i64, b:i64 }", decl)
                .replace("Vec<Rec>", &format!("Vec<{name}>"))),
            "{name}"
        );
    }
    let original = key(SORT_CHAIN);
    for decl in [
        "struct Rec { a:i64 }",
        "struct Rec { a:i64, b:i64, c:i64 }",
        "struct Rec { a:i64, b:i64 } inv a>=0",
        "struct Rec { a:i64{0..100}, b:i64 }",
        "struct Rec { a:i64, b:i64 } drop Rec(self) eff {io} { io.println(1); }",
    ] {
        assert_ne!(
            original,
            key(&SORT_CHAIN.replace("struct Rec { a:i64, b:i64 }", decl)),
            "{decl}"
        );
    }
}

#[test]
fn forwarded_wrapping_callbacks_keep_specification_reads() {
    let key = |ty: &str, expr: &str, spec: bool| {
        let p = expand_sort(&format!(
            "struct {ty} {{ a:i64, b:i64 }}
            fn apply<T,F:Fn(view T,view T)->i64>(view a:T,view b:T,cmp:F)->i64 {{
                ret cmp(a,b);
            }}
            fn driver(view a:{ty},view b:{ty})->i64 {{
                ret apply(a,b,|a,b| {expr});
            }}"
        ));
        let mut v = Verifier::new(&p);
        v.prepare();
        let i = p
            .functions
            .iter()
            .position(|f| f.mono_origin.as_deref() == Some("apply"))
            .unwrap();
        let callback = crate::summary::forwarded_callback(&p.functions[i]).unwrap();
        let mut reads = super::ProofReads::default();
        if spec {
            reads.spec_calls.insert(callback.into());
        }
        let m = v
            .frozen
            .member(super::UnitId::Function(i), &mut reads, None);
        (m.body, m.interface, m.dependencies)
    };
    let wrap = "wrapping_sub(a.a,b.a)";
    assert_eq!(key("Rec", wrap, false), key("Item", wrap, false));
    assert_ne!(key("Rec", wrap, true), key("Item", wrap, true));
    assert_ne!(
        key("Rec", wrap, true),
        key("Rec", "wrapping_sub(b.a,a.a)", true)
    );
    assert_ne!(key("Rec", "a.a", false), key("Item", "a.a", false));
}

#[test]
fn sort_callback_effects_must_fit_the_helper() {
    for (effect, bound, helper) in [
        ("mem", "", ""),
        ("mem", "eff {mem}", ""),
        ("io", "eff {mem}", "eff {mem}"),
    ] {
        let src = format!(
            "enum Order {{ Less, Greater }}
             fn read(x:i64)->i64 eff {{{effect}}} {{ret x;}}
             fn apply<F:Fn(i64)->Order {bound}>(f:F)->Order {helper} {{ret f(1);}}
             fn driver(n:i64)->Order eff {{mem,io}} {{
                 ret apply(|x| if read(n) < x {{Order::Less}} else {{Order::Greater}});
             }}"
        );
        let err = word_mono::elaborate_program_with(&parse(&src), crate::checked_closure_plan)
            .unwrap_err();
        assert!(err.contains("E_CLOSURE_EFFECT"), "{err}");
    }
}

#[test]
fn mem_callback_erasure_requires_matching_declared_and_transitive_effects() {
    let src = "enum Order { Less, Greater }
        fn read(x:i64)->i64 eff {mem} {ret x;}
        fn apply<F:Fn(i64)->Order eff {mem}>(f:F)->Order eff {mem} {ret f(1);}
        fn driver(n:i64)->Order eff {mem} {
            ret apply(|x| if read(n) < x {Order::Less} else {Order::Greater});
        }";
    let mut p = expand_sort(src);
    let helper = p
        .functions
        .iter()
        .position(|f| word_ast::is_static_instance_name(&f.name))
        .unwrap();
    let callback = p
        .functions
        .iter()
        .position(|f| word_ast::is_closure_body_name(&f.name))
        .unwrap();
    let check = |v: &mut Verifier<'_>, expected| {
        v.prepare();
        let frozen = &v.frozen;
        let f = &frozen.program.functions[helper];
        let hir = &frozen.view.program;
        let specs = Default::default();
        assert_eq!(
            frozen.erased_callback(f, &hir.fns[helper], &hir.fns[callback], &specs),
            expected
        );
        assert_eq!(frozen.forwarded_captures(f, &specs).is_some(), expected);
    };
    check(&mut Verifier::new(&p), true);
    for index in [helper, callback] {
        let key = crate::fn_canonical_key(&p.functions[index]);
        for effect in ["io", "raw_mem", "ffi", "diverge"] {
            let mut v = Verifier::new(&p);
            let effects = v.frozen.fn_effects.get_mut(&key).unwrap();
            effects.insert(
                word_cap::EffectSource {
                    effect: effect.into(),
                    origin: String::new(),
                    via_type: None,
                },
                None,
            );
            check(&mut v, false);
        }
        let mut v = Verifier::new(&p);
        v.frozen.fn_effects.remove(&key);
        check(&mut v, false);
    }
    let mut policy = CrateCapPolicy::for_crate("app", Default::default());
    check(
        &mut Verifier::new(&p).with_cap_policy(policy.clone()),
        false,
    );
    policy.allowed_effects = None;
    policy.sealed.insert("app".into(), ["mem".into()].into());
    check(&mut Verifier::new(&p).with_cap_policy(policy), false);
    p.functions[helper].effects.clear();
    check(&mut Verifier::new(&p), false);
}

#[test]
fn sort_get_reuses_pure_seed_only_with_memory_budget() {
    let src = "fn driver(inout xs:Vec<i64>, view ys:Vec<i64>) req ys.len > 0 eff {mem} {
        xs.sort_by(|a,b| cmp_i64(a +% ys.get(0),b));
    }";
    let (p, mut policy) = sort_program("app", src);
    policy.crate_budgets.remove("app");
    let dir = cache_dir("sort_budget");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let (stdlib, seed_policy) = sort_program("app", "fn marker() {}");
    let seed = Verifier::new(&stdlib)
        .with_cap_policy(seed_policy)
        .verify_program(&mut cache, true);
    assert!(seed.diagnostics.is_empty(), "{:?}", seed.diagnostics);
    let mut run = |allowed| {
        policy.allowed_effects = Some(allowed);
        Verifier::new(&p)
            .with_cap_policy(policy.clone())
            .verify_program(&mut cache, true)
    };
    let valid = run(["mem".into()].into());
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert_eq!(valid.total_functions - valid.cached_hits, 2);
    let denied = run(Default::default());
    assert_ne!(valid.proof_hashes["driver"], denied.proof_hashes["driver"]);
    assert!(
        denied
            .diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED" && d.function == "driver"),
        "{:?}",
        denied.diagnostics
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sort_get_reuses_helpers_and_rechecks_capture_bounds() {
    let dir = cache_dir("sort_get");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let source = |req: &str, index, guard: &str| {
        let call = format!("xs.sort_by(|a,b| cmp_i64(a +% ys.get({index}),b));");
        let body = guard.replace("CALL", &call);
        format!("fn driver(inout xs:Vec<i64>, view ys:Vec<i64>) {req} eff {{mem}} {{ {body} }}")
    };
    let mut run = |src: String| {
        let (p, policy) = sort_program("app", &src);
        let mut v = Verifier::new(&p).with_cap_policy(policy);
        let report = v.verify_program(&mut cache, true);
        let callback = p
            .functions
            .iter()
            .find(|f| f.crate_name == "app" && word_ast::is_closure_body_name(&f.name))
            .unwrap();
        (report.proof_hashes[&callback.name].clone(), report)
    };
    let (a, cold) = run(source("req ys.len > 0", 0, "CALL"));
    let (b, warm) = run(source("req ys.len > 1", 0, "CALL"));
    for report in [&cold, &warm] {
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    }
    assert_ne!(a, b);
    assert_ne!(cold.proof_hashes["driver"], warm.proof_hashes["driver"]);
    assert_eq!(warm.total_functions - warm.cached_hits, 2);

    let (c, strong) = run(source("req ys.len > 1", 1, "CALL"));
    assert!(strong.diagnostics.is_empty(), "{:?}", strong.diagnostics);
    let (d, weak) = run(source("req ys.len > 0", 1, "CALL"));
    assert_ne!(c, d);
    let guard = "if ys.len == 0 { if ys.len != 0 { CALL } }";
    let err = try_sort_program("app", &source("", 0, guard)).unwrap_err();
    assert!(err.contains("E_PROOF_ESCAPE"), "{err}");
    let (guarded, dead) = run(source("", 0, &guard.replace("ys.len", "ys.len()")));
    let (unguarded, live) = run(source("", 0, "CALL"));
    assert_ne!(guarded, unguarded);
    for (report, code) in [
        (weak, "E_PRECOND_FAIL"),
        (dead, "E_REQ_UNSAT"),
        (live, "E_PRECOND_FAIL"),
    ] {
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == code && word_ast::is_closure_body_name(&d.function)),
            "{:?}",
            report.diagnostics
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sort_get_matches_pure_seed_keys() {
    let seed = owned_sort_keys("std-collections", "i64", "cmp_i64(a,b)", "direction", false);
    let src = "fn driver(inout xs:Vec<i64>, view ys:Vec<i64>) req ys.len > 0 eff {mem} {
        xs.sort_by(|a,b| cmp_i64(a +% ys.get(0),b));
    }";
    let (keys, _, _) = sort_proof_keys("app", "i64", src, false);
    assert!(seed.len() >= 16);
    for (name, digest) in seed {
        assert_eq!(digest, keys[&name], "{name}");
    }
}

#[test]
fn sort_view_capture_keys() {
    for (ty, expr, lo, hi) in [
        ("Slice<i64>", "ys[1]", 2, 1),
        ("Vec<i64>", "ys.len()", 0, 2),
        ("Vec<i64>", "ys.get(0)", 0, 1),
    ] {
        let run = |bound| {
            let src = format!(
                "fn driver(inout xs:Vec<i64>, view ys:{ty}) req ys.len > {bound} eff {{mem}} {{
                xs.sort_by(|a,b| cmp_i64(a +% {expr},b));
            }}"
            );
            sort_proof_keys("app", "i64", &src, false)
        };
        let (first, a, caller) = run(lo);
        let (second, b, changed) = run(hi);
        assert_ne!(caller, changed);
        assert_eq!(first, second, "{ty}");
        if ty == "Slice<i64>" {
            assert_ne!(a, b);
        }
    }
}

#[test]
fn sort_plain_layout_keys() {
    let run = |name: &str, width: usize, owner: &str| {
        let fields = (0..width)
            .map(|i| format!("a{i}:i64"))
            .collect::<Vec<_>>()
            .join(",");
        let src = format!(
            "pub struct {name} {{ {fields} }}
            fn driver(inout xs:Vec<{name}>, own x:{name}) eff {{mem}} {{
                xs.push(x);
                let n = xs.len();
                let v = xs.get(0);
                xs.set(0,v);
                xs.swap(0,0);
                xs.sort_by(|a,b| cmp_i64(a.a0,b.a0));
            }}"
        );
        sort_proof_keys(owner, name, &src, false)
    };
    let (base, callback, driver) = run("Rec", 2, "app");
    for (name, width, owner) in [
        ("Item", 2, "app"),
        ("Rec", 2, "zeta"),
        ("S24", 3, "app"),
        ("S32", 4, "app"),
        ("S8", 1, "app"),
        ("S48", 6, "app"),
    ] {
        let (next, other, wrapper) = run(name, width, owner);
        let misses: Vec<_> = base
            .iter()
            .filter(|(key, value)| next.get(*key) != Some(*value))
            .map(|(k, _)| k.as_str())
            .collect();
        if width == 2 {
            assert!(misses.is_empty(), "{name} {owner} {misses:?}");
            assert_eq!(callback, other, "{name} {owner}");
            assert_eq!(driver, wrapper, "{name} {owner}");
        } else {
            assert_ne!(callback, other);
            assert_eq!(
                misses,
                [
                    "rawbuf_at__T",
                    "rawbuf_get__T",
                    "rawbuf_push__T",
                    "rawbuf_replace__T",
                    "rawbuf_reserve__T",
                    "rawbuf_swap__T"
                ],
                "{name}"
            );
        }
    }
}

#[test]
fn slice_guard_cannot_seed_a_reachable_callback() {
    let dir = cache_dir("slice_guard");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let source = SORT_CHAIN
        .replace("dir:i64", "view sl:Slice<i64>")
        .replace("a.a < b.a", "a.a +% sl[2] < b.a");
    let mut run = |src: &str| {
        let p = expand_sort(src);
        let mut v = Verifier::new(&p);
        let report = checked(&mut v, &mut cache);
        let callback = p
            .functions
            .iter()
            .find(|f| word_ast::is_closure_body_name(&f.name))
            .unwrap();
        assert!(v
            .frozen
            .forwarded_captures(callback, &Default::default())
            .is_none());
        (report.proof_hashes[&callback.name].clone(), report)
    };
    let bound = |n| {
        source.replace(
            ")->Order {\n        ret v.sort",
            &format!(")->Order req sl.len > {n} {{\n        ret v.sort"),
        )
    };
    let (strong, valid) = run(&bound(2));
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    let (weak, bad) = run(&bound(1));
    assert_ne!(strong, weak);
    assert_eq!(bad.cached_hits, 3);
    let oob = |r: &VerifyReport| {
        assert!(
            r.diagnostics
                .iter()
                .any(|d| d.code == "E_SLICE_BOUNDS" && word_ast::is_closure_body_name(&d.function)),
            "{:?}",
            r.diagnostics
        )
    };
    oob(&bad);
    let (_, short) = run(&bound(0).replace("sl[2]", "sl[1]"));
    oob(&short);
    let dead = source
        .replace("ret v.sort", "if sl.len > 2 && sl.len < 1 { ret v.sort")
        .replace("Order::Greater});", "Order::Greater}); } ret Order::Less;");
    let (guarded, _) = run(&dead);
    let (live, bad) = run(&source);
    assert_ne!(guarded, live);
    oob(&bad);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn forwarding_stops_at_slice_reads() {
    let src = SORT_CHAIN
        .replace("dir:i64", "view sl:Slice<i64>")
        .replace("a.a < b.a", "a.a +% sl.len < b.a");
    let p = expand_sort(&src);
    let i = p
        .functions
        .iter()
        .position(|f| f.mono_origin.as_deref() == Some("sift_down"))
        .unwrap();
    let forwards = |p: &Program| {
        let mut v = Verifier::new(p);
        v.prepare();
        v.frozen
            .forwarded_captures(&p.functions[i], &Default::default())
            .is_some()
    };
    assert!(forwards(&p));
    for part in ["req", "ens", "body"] {
        let mut p = p.clone();
        let f = &mut p.functions[i];
        let mut read = parse("fn read(view sl:Slice<i64>) req sl.len > 0 {}")
            .functions
            .remove(0)
            .requires
            .remove(0);
        let word_ast::ExprKind::BinOp(_, lhs, _) = &mut read.kind else {
            panic!()
        };
        let word_ast::ExprKind::FieldAccess(base, _) = &mut lhs.kind else {
            panic!()
        };
        base.kind = word_ast::ExprKind::Var(f.params.last().unwrap().name.clone());
        match part {
            "req" => f.requires.push(read),
            "ens" => f.ensures.push(read),
            _ => f.body.insert(
                0,
                word_ast::Stmt {
                    span: read.span,
                    kind: word_ast::StmtKind::Expr(read),
                },
            ),
        }
        assert!(!forwards(&p), "{part}");
    }
}

#[test]
fn layout_contract_and_inline_dependencies() {
    let run = |fields: &str, contract: &str, body: &str, effects: &str| {
        let p = expand_sort(&format!(
            "struct Rec {{ {fields} }}
            fn inner<T>(view x:T)->i64 {contract} {effects} {{ {body} }}
            fn outer<T>(view x:T)->i64 {effects} {{ ret inner(x); }}
            fn driver(view x:Rec)->i64 {effects} {{ ret outer(x); }}"
        ));
        let mut v = Verifier::new(&p);
        v.prepare();
        let mut keys = std::collections::BTreeMap::new();
        for (i, f) in p.functions.iter().enumerate() {
            if let Some(origin) = &f.mono_origin {
                let digest = v.frozen.proof_groups(vec![super::UnitId::Function(i)])[0]
                    .keys("test")
                    .remove(0)
                    .digest;
                keys.insert(origin.clone(), digest);
            }
        }
        keys
    };
    for (contract, body, effects, outer) in [
        ("", "ret mem.size_of::<T>();", "", true),
        ("", "ret mem.size_of::<T>();", "eff {mem}", false),
        (
            "ens ret == mem.size_of::<T>()",
            "ret mem.size_of::<T>();",
            "eff {mem}",
            true,
        ),
        ("req mem.size_of::<T>() == 16", "ret 0;", "eff {mem}", true),
        (
            "",
            "assert(mem.size_of::<T>() == 16); ret 0;",
            "eff {mem}",
            false,
        ),
    ] {
        let a = run("x:i64,y:i64", contract, body, effects);
        let b = run("x:i64,y:i64,z:i64", contract, body, effects);
        assert_ne!(a["inner"], b["inner"], "{contract} {body}");
        assert_eq!(a["outer"] != b["outer"], outer, "{contract} {body}");
    }
}

#[test]
fn local_callback_retains_opaque_privacy_boundary() {
    let key = |owner: &str| {
        let mut p = expand_sort(&SORT_CHAIN.replace("struct Rec", "pub opaque struct Rec"));
        p.structs
            .iter_mut()
            .find(|s| s.name == "Rec")
            .unwrap()
            .crate_name = "app".into();
        let i = p
            .functions
            .iter()
            .position(|f| word_ast::is_closure_body_name(&f.name))
            .unwrap();
        p.functions[i].crate_name = owner.into();
        let policy = CrateCapPolicy {
            crate_name: owner.into(),
            ..Default::default()
        };
        let mut v = Verifier::new(&p).with_cap_policy(policy);
        v.prepare();
        let group = v
            .frozen
            .proof_groups(vec![super::UnitId::Function(i)])
            .remove(0);
        assert!(group.reusable);
        group.keys("test").remove(0).digest
    };
    assert_ne!(key("app"), key("zeta"));
}

fn check_f64_contract(source: &str) -> VerifyReport {
    let dir = cache_dir("f64_contract");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |element: &str| {
        let mut p = expand_sort(&source.replace("ELEMENT", element));
        p.functions.retain(|f| f.mono_origin.is_some());
        assert_eq!(p.functions.len(), 1);
        let f = &p.functions[0];
        let mut verifier = Verifier::new(&p);
        let report = checked(&mut verifier, &mut cache);
        assert_eq!(report.cached_hits, 0, "{source}");
        assert_eq!(
            verifier.frozen.borrowed_container(f).is_some(),
            element == "i64",
            "{source}"
        );
        if element == "i64" {
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(verifier.verify_program(&mut cache, true).cached_hits, 1);
        }
        (report.proof_hashes[&f.name].clone(), report)
    };
    let (integer, _) = run("i64");
    let (float, report) = run("f64");
    assert_ne!(integer, float);
    std::fs::remove_dir_all(dir).unwrap();
    report
}

fn assert_float_postcondition_error(report: &VerifyReport) {
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| matches!(d.code, "E_POSTCOND_FAIL" | "E_PROOF_UNKNOWN")
                && d.violated_contract
                    .as_deref()
                    .is_some_and(|s| s.starts_with("ens "))),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn f64_view_reflexive_postcondition_stays_unprojected() {
    let report = check_f64_contract(
        "opaque struct BoxArr<T> { ptr:i64 }
        fn read_at<T>(view b:BoxArr<T>, i:i64) -> view T
            req i >= 0
            ens ret == ret eff {mem,raw_mem} {
            ret mem.place::<T>(b.ptr, i);
        }
        fn driver(view b:BoxArr<ELEMENT>) -> view ELEMENT eff {mem,raw_mem} {
            ret read_at(b, 0);
        }",
    );
    assert_float_postcondition_error(&report);
}

#[test]
fn f64_swap_element_equality_stays_unprojected() {
    let swap = |equality: &str| {
        check_f64_contract(&format!(
            "opaque struct BoxArr<T> {{ ptr:i64, ghost items:Seq<T> = seq_empty() }}
            fn swap_at<T>(inout b:BoxArr<T>, i:i64, j:i64)
                req 0 <= i && i < j && j < seq_len(b.items)
                ens {equality} eff {{mem,raw_mem}} {{
                let a = mem.take::<T>(b.ptr, i);
                let z = mem.take::<T>(b.ptr, j);
                mem.put::<T>(b.ptr, i, z);
                mem.put::<T>(b.ptr, j, a);
            }}
            fn driver(inout b:BoxArr<ELEMENT>) eff {{mem,raw_mem}} {{
                swap_at(b, 0, 1);
            }}"
        ))
    };
    assert_float_postcondition_error(&swap("seq_get(b.items, i) == seq_get(b.items, i)"));
    swap("b.items == b.items");
    swap("b.items == old(b.items)");
}

#[test]
fn f64_projection_checks_requirements_and_storage_invariants() {
    let projects = |storage: &str, container: &str, contract: &str| {
        let p = expand_sort(&format!(
            "opaque struct Storage<T> {{ ptr:i64, ghost items:Seq<T> = seq_empty() }}
             {storage}
             opaque struct BoxArr<T> {{ buf:Storage<T> }}
             model items:Seq<T> = buf.items
             {container}
             fn read_at<T>(view b:BoxArr<T>, i:i64) -> view T
                 req 0 <= i && i < seq_len(b.items)
                 {contract}
                 eff {{mem,raw_mem}} {{
                 ret mem.place::<T>(b.buf.ptr, i);
             }}
             fn driver(view b:BoxArr<f64>) -> view f64 eff {{mem,raw_mem}} {{
                 ret read_at(b, 0);
             }}"
        ));
        let mut v = Verifier::new(&p);
        v.prepare();
        let f = p
            .functions
            .iter()
            .find(|f| f.mono_origin.as_deref() == Some("read_at"))
            .unwrap();
        v.frozen.borrowed_container(f).is_some()
    };
    let length = "inv seq_len(items) >= 0";
    let equality = "inv items == items";
    assert!(projects(
        length,
        length,
        "ens perm(b.items, old(b.items)) ens seq_len(old(b.items)) > 0"
    ));
    assert!(!projects(equality, length, ""));
    assert!(!projects(length, equality, ""));
    assert!(!projects(length, length, "req b.items == b.items"));
    assert!(!projects(
        length,
        length,
        "ens seq_len(old(old(b.items))) > 0"
    ));
}

fn check_seeded_sort_helpers(owner: &str, cases: &[(&str, &str)]) {
    let (stdlib, policy) = sort_program(owner, "fn marker() {}");
    let mut v = Verifier::new(&stdlib).with_cap_policy(policy);
    v.prepare();
    let frozen = &v.frozen;
    let env = frozen.environment(&frozen.options);
    let units = (0..stdlib.functions.len())
        .map(super::UnitId::Function)
        .collect();
    let seed: std::collections::BTreeSet<_> = frozen
        .proof_groups(units)
        .into_iter()
        .filter(|group| group.reusable)
        .flat_map(|group| group.keys(&env))
        .map(|key| key.digest)
        .collect();
    for &(name, cmp) in cases {
        let src = format!("struct Row {{key:i64, name:String}}
            struct Fixed {{id:i64, score:i64, extra:[i64;3]}}
            struct Mixed {{id:i64, score:i64, extra:[i64;3], name:String}}
            fn driver(inout rows:Vec<{name}>) eff {{mem}} {{let rev=false; rows.sort_by(|a,b| {cmp});}}");
        let (keys, _, _) = sort_proof_keys(owner, name, &src, false);
        let helpers: Vec<_> = keys
            .iter()
            .filter(|(key, _)| {
                key.ends_with("$mono") || matches!(key.as_str(), "rawbuf_at__T" | "rawbuf_swap__T")
            })
            .collect();
        assert_eq!(helpers.len(), 16, "{name} {helpers:?}");
        let misses: Vec<_> = helpers
            .into_iter()
            .filter(|(_, v)| !seed.contains(*v))
            .map(|(k, _)| k.as_str())
            .collect();
        let expected: &[&str] = if matches!(name, "Fixed" | "Mixed") {
            &["rawbuf_at__T", "rawbuf_swap__T"]
        } else {
            &[]
        };
        assert_eq!(misses, expected, "{name} {cmp}");
    }
}

#[test]
fn sort_seeded_capture_and_fixed_arrays() {
    check_seeded_sort_helpers(
        "client",
        &[
            (
                "String",
                "{ if false { ret Ordering::Equal; } ret a.cmp(b); }",
            ),
            (
                "String",
                "{ if rev { ret Ordering::Equal; } ret a.cmp(b); }",
            ),
            ("Fixed", "cmp_i64(a.id,b.id)"),
            ("Mixed", "cmp_i64(a.id,b.id)"),
        ],
    );
}

#[test]
fn sort_string_capture_preserves_callback_constraints() {
    let src = "fn driver(inout xs:Vec<String>) eff {mem} {
        let rev=false; xs.sort_by(|a,b| {if rev {ret Ordering::Equal;} ret a.cmp(b);});
    }";
    let (p, policy) = sort_program("client", src);
    let i = p
        .functions
        .iter()
        .position(|f| f.crate_name == "client" && word_ast::is_closure_body_name(&f.name))
        .unwrap();
    let key = |p: &Program| {
        let mut v = Verifier::new(p).with_cap_policy(policy.clone());
        v.prepare();
        let j = p
            .functions
            .iter()
            .position(|f| f.mono_origin.as_deref() == Some("sort_sift") && f.params.len() == 5)
            .unwrap();
        v.frozen.proof_groups(vec![super::UnitId::Function(j)])[0]
            .keys("test")
            .remove(0)
            .digest
    };
    let original = key(&p);
    for change in ["requires", "ownership", "effects"] {
        let mut edited = p.clone();
        let callback = &mut edited.functions[i];
        match change {
            "requires" => {
                callback.requires = parse("fn f() req true {}").functions.remove(0).requires
            }
            "ownership" => callback.params[0].ownership = word_ast::Ownership::Inout,
            _ => callback.effects.push("io".into()),
        }
        assert_ne!(key(&edited), original, "{change}");
    }
}

#[test]
fn sort_opaque_elements() {
    check_seeded_sort_helpers(
        "client",
        &[
            (
                "f64",
                "if a < b { Ordering::Less } else { Ordering::Greater }",
            ),
            ("String", "a.cmp(b)"),
            ("String", "Ordering::Equal"),
            ("String", "cmp_i64(a.len(), b.len())"),
            ("Row", "cmp_i64(a.key,b.key)"),
        ],
    );
}

#[test]
fn sort_row_string_comparators_reuse_all_seeded_helpers() {
    check_seeded_sort_helpers(
        "root",
        &[
            ("Row", "a.name.cmp(b.name)"),
            ("Row", "cmp_bytes(a.name.as_slice(), b.name.as_slice())"),
            ("Row", "string_new().cmp(b.name)"),
        ],
    );
}

#[test]
fn sort_opaque_rechecks_callback_invariant_drop_and_clone() {
    let dir = cache_dir("opaque_failures");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let src = "struct Row { key:i64, name:String }
        fn driver(inout xs:Vec<Row>) eff {mem} {xs.sort_by(|a,b| cmp_i64(a.key,b.key));}
        fn make() -> Row eff {mem} {ret Row {key:0,name:string_new()};}";
    let run = |src: &str, cache: &mut ProofCache| {
        let (p, policy) = sort_program("client", src);
        Verifier::new(&p)
            .with_cap_policy(policy)
            .verify_program(cache, true)
    };
    let valid = run(src, &mut cache);
    assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
    assert_eq!(run(src, &mut cache).cached_hits, valid.total_functions);
    let (mut p, policy) = sort_program("client", src);
    let comparator = p
        .functions
        .iter_mut()
        .find(|f| f.crate_name == "client" && word_ast::is_closure_body_name(&f.name))
        .unwrap();
    let word_ast::StmtKind::Return(ret) = &mut comparator.body[0].kind else {
        panic!()
    };
    let word_ast::ExprKind::Call { args, .. } = &mut ret.kind else {
        panic!()
    };
    let key = args[0].clone();
    let one = word_ast::Expr {
        kind: word_ast::ExprKind::Int(1),
        span: key.span,
    };
    args[0].kind = word_ast::ExprKind::BinOp(word_ast::BinOp::Add, Box::new(key), Box::new(one));
    let rejected = Verifier::new(&p)
        .with_cap_policy(policy)
        .verify_program(&mut cache, true);
    assert!(
        rejected.cached_hits < valid.total_functions
            && rejected
                .diagnostics
                .iter()
                .any(|d| d.code == "E_INT_OVERFLOW" && word_ast::is_closure_body_name(&d.function)),
        "{:?}",
        rejected.diagnostics
    );
    let (mut p, policy) = sort_program("client", src);
    let copy = p
        .functions
        .iter_mut()
        .find(|f| {
            f.name.contains("__m_copy_at") && f.ret_ty == word_ast::Type::Struct("String".into())
        })
        .unwrap();
    let name = copy.name.clone();
    let mut broken = parse("fn bad(i:i64) { let n = i + 1; }");
    copy.body.insert(0, broken.functions[0].body.remove(0));
    let rejected = Verifier::new(&p)
        .with_cap_policy(policy)
        .verify_program(&mut cache, true);
    assert!(
        rejected.cached_hits < valid.total_functions
            && rejected
                .diagnostics
                .iter()
                .any(|d| d.function == name && d.code == "E_INT_OVERFLOW"),
        "{:?}",
        rejected.diagnostics
    );
    for (bad, code) in [
        (
            src.replace("name:String }", "name:String } inv key > 0"),
            "E_TYPE_INV",
        ),
        (
            format!("{src} drop Row(self) eff {{mem}} {{let n = self.key + 1;}}"),
            "E_INT_OVERFLOW",
        ),
    ] {
        let report = run(&bad, &mut cache);
        assert!(
            report.cached_hits < report.total_functions
                && report.diagnostics.iter().any(|d| d.code == code),
            "{bad}: {:?}",
            report.diagnostics
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn straight_line_string_pushes() {
    let src = format!(
        r#"fn driver() eff {{mem}} {{
        let s = vec_new::<String>();
        {}
        assert(s.len == 16);
        for x in s {{ let _ = x.len(); }}
    }}"#,
        r#"s.push(match true { _ => { let t = string_new(); t.push_str("a"); t } });"#.repeat(16)
    );
    let (p, policy) = sort_program("client", &src);
    let mut v = Verifier::new(&p).with_cap_policy(policy);
    v.prepare();
    let mut cx = crate::UnitCx::new(&v.frozen);
    let i = p.functions.iter().position(|f| f.name == "driver").unwrap();
    cx.verify_fn(super::UnitId::Function(i));
    assert!(cx.diagnostics.is_empty(), "{:?}", cx.diagnostics);
    assert!(cx.fresh_queries.get() < 100, "{}", cx.fresh_queries.get());
}

#[test]
fn sort_allocating_comparators_reuse_seed() {
    check_seeded_sort_helpers("root", &[
        ("Row", "{ let t = string_new(); ret t.cmp(b.name); }"),
        ("String", "{ let t = string_new(); ret t.cmp(b); }"),
        ("f64", "{ let t = string_new(); let _ = t.len(); ret Ordering::Less; }"),
        ("Row", "{ let t = string_new(); let _ = t.len(); if a.key < b.key { ret Ordering::Less; } ret Ordering::Greater; }"),
        ("String", "{ let t = string_new(); if a.len() < b.len() { ret Ordering::Less; } ret t.cmp(b); }"),
        ("f64", "{ let t = string_new(); let _ = t.len(); if a < b { ret Ordering::Less; } ret Ordering::Greater; }"),
    ]);
}

#[test]
fn allocating_comparators_keep_effect_and_body_checks() {
    let src = "fn driver(inout xs:Vec<f64>) eff {mem} {
        xs.sort_by(|a,b| {
            let t = string_new();
            assert(t.len() == 1);
            if a < b { ret Ordering::Less; }
            ret Ordering::Greater;
        });
    }";
    let (p, policy) = sort_program("root", src);
    let mut v = Verifier::new(&p).with_cap_policy(policy);
    v.prepare();
    let mut cx = crate::UnitCx::new(&v.frozen);
    let i = p
        .functions
        .iter()
        .position(|f| f.crate_name == "root" && word_ast::is_closure_body_name(&f.name))
        .unwrap();
    cx.verify_fn(super::UnitId::Function(i));
    assert!(
        cx.diagnostics.iter().any(|d| d.code == "E_ASSERT_FAIL"),
        "{:?}",
        cx.diagnostics
    );
    for bad in ["io.println(1);", "mem.free(0, 8);"] {
        let err = try_sort_program("root", &src.replace("assert(t.len() == 1);", bad)).unwrap_err();
        assert!(err.contains("E_CLOSURE_EFFECT"), "{err}");
    }
}
