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
        assert_ne!(digest, &small[key], "{key}");
        assert_ne!(digest, &packed[key], "{key}");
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
