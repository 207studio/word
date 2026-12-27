use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use word_ast::Program;
use word_hir::{HirExprId, HirExprKind, HirNodeIndex, RuntimeCheck};
use word_ir::debug::DebugEvent;
use word_ir::{verify_module, Inst, IrModule};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{
    compile_cached, compile_checked, CacheStats, CompileOptions, FragmentCache, LowerOptions,
    OptLevel,
};
use word_own::{ExitPlans, TypeTable};
use word_parse::{lexer::tokenize_with_file, parser::Parser};

#[derive(Default)]
struct Store {
    entries: RefCell<BTreeMap<(String, String), Vec<u8>>>,
    missing: BTreeSet<String>,
    target: String,
    disabled: bool,
}

impl FragmentCache for Store {
    fn enabled(&self) -> bool {
        !self.disabled
    }
    fn digest(&self, domain: &str, fields: &[&[u8]]) -> String {
        assert!(!self.disabled);
        let mut h = DefaultHasher::new();
        (domain, fields).hash(&mut h);
        format!("{:016x}", h.finish()).repeat(4)
    }
    fn load(&self, domain: &str, key: &str) -> Option<Vec<u8>> {
        self.entries
            .borrow()
            .get(&(domain.into(), key.into()))
            .cloned()
    }
    fn store(&self, domain: &str, key: &str, bytes: &[u8]) {
        self.entries
            .borrow_mut()
            .insert((domain.into(), key.into()), bytes.to_vec());
    }
    fn proof(&self, name: &str) -> Option<&str> {
        assert!(!self.disabled);
        (!self.missing.contains(name)).then_some("verified")
    }
    fn target(&self) -> &str {
        &self.target
    }
}

fn parsed(src: &str, file: u32) -> (Program, ExitPlans) {
    let raw = Parser::new_with_file(tokenize_with_file(src, file).unwrap(), file)
        .parse_program()
        .unwrap();
    let program = word_mono::elaborate_program(&raw).unwrap();
    let table = TypeTable::new(&program);
    let plans = program
        .functions
        .iter()
        .map(|f| (f.name.clone(), word_own::analyze(&table, f, None).exits))
        .collect();
    (program, plans)
}

fn options(level: OptLevel, lines: bool, contract_only: &BTreeSet<String>) -> CompileOptions<'_> {
    CompileOptions {
        runtime_checks: Default::default(),
        opts: LowerOptions {
            keep_pub_exports: true,
        },
        opt_level: level,
        track_lines: lines,
        contract_only,
    }
}

fn check(store: &Store, src: &str, file: u32, level: OptLevel) -> (IrModule, CacheStats) {
    let (program, plans) = parsed(src, file);
    let hir = word_hir::build_hir(&program);
    let skip = BTreeSet::new();
    let opts = options(level, file != 0, &skip);
    let cold = compile_checked(
        &hir,
        &program,
        &plans,
        opts.opts,
        level,
        opts.track_lines,
        &skip,
    )
    .unwrap();
    let (module, stats) = compile_cached(&hir, &program, &plans, opts, store).unwrap();
    equivalent(&module, &cold);
    (module, stats)
}

fn equivalent(module: &IrModule, cold: &IrModule) {
    verify_module(module).unwrap();
    assert_eq!(module.functions, cold.functions);
    assert_eq!(module.fn_index, cold.fn_index);
    assert_eq!(module.entry, cold.entry);
    assert_eq!(module.strings, cold.strings);
    assert_eq!(module.used_intrinsics, cold.used_intrinsics);
    assert_eq!(module.externs, cold.externs);
}

#[test]
fn index_guards_track_the_declared_extent_across_cache_hits() {
    let store = Store::default();
    let source = r#"
        struct Storage { limit: i64, used: i64, slots: [i64; 3] }
        model extent: i64 = used
        model data: Seq<i64> = seq_view(slots, used)
        struct Shelf { spare: i64, backing: Storage }
        model available: i64 = spare
        model count: i64 = backing.extent
        model entries: Seq<i64> = backing.data
        impl Shelf {
            pub fn read(view self, i: i64{0..self.count}) -> i64 {
                ret self.backing.slots[i];
            }
        }
        pub fn fetch(view s: Shelf, i: i64{0..s.count}) -> i64 {
            ret s.backing.slots[i];
        }
        fn main() -> i64 {
            let s = Shelf { spare: 9, backing: Storage { limit: 3, used: 1, slots: [7, 8, 9] } };
            ret s.read(1);
        }
    "#;
    let build = |src: &str| {
        let (program, plans) = parsed(src, 0);
        let hir = word_hir::build_hir(&program);
        let (decl, f) = program
            .functions
            .iter()
            .zip(&hir.fns)
            .find(|(decl, _)| decl.name == "main")
            .unwrap();
        let index = HirNodeIndex::for_fn(decl, f).unwrap();
        let id = index
            .expressions()
            .position(|(_, e)| matches!(e.kind, HirExprKind::Call { .. }))
            .unwrap();
        let skip = BTreeSet::new();
        let mut opts = options(OptLevel::Release, false, &skip);
        opts.runtime_checks
            .insert((f.def_id, HirExprId(id), RuntimeCheck::VecIndex), None);
        compile_cached(&hir, &program, &plans, opts, &store)
    };
    let wider = source
        .replace("= used", "= limit")
        .replace("slots, used", "slots, limit");
    for (run, src) in [source, &wider, source].into_iter().enumerate() {
        let (module, stats) = build(src).unwrap();
        if run == 2 {
            warm(stats, module.functions.len());
        }
        let result = interpret_entry(&module);
        if src == source {
            assert!(result.unwrap_err().contains("rt.trap"));
        } else {
            assert_eq!(result.unwrap().ret, InterpVal::Scalar(8));
        }
    }
    for invalid in [
        source.replace("= used", "= limit"),
        source.replace("= used", "= used + 1"),
        source.replace("slots, used", "slots, used + 1"),
        source.replace("0..self.count", "0..=self.count"),
        source.replace("0..self.count", "0..self.available"),
        source.replace("pub fn read", "fn read"),
        source.replace("s.read(1)", "fetch(s, 1)"),
        source.replace("model entries: Seq<i64> = backing.data", ""),
    ] {
        let error = build(&invalid).unwrap_err();
        assert!(error.contains("index guard"), "{error} {invalid}");
    }
}

fn warm(stats: CacheStats, count: usize) {
    assert_eq!((stats.lower_runs, stats.opt_runs), (0, 0), "{stats:?}");
    assert_eq!((stats.lower_hits, stats.opt_hits), (count, count));
}

#[test]
fn runtime_sites_invalidate_the_body_and_its_inline_consumers() {
    use RuntimeCheck::*;
    let source = "fn add(x:i64) -> i64 { ret x+1+2; }
        pub fn caller(x:i64) -> i64 { ret add(x); }
        pub fn other() -> i64 { ret 7; }";
    let store = Store::default();
    let uncached = Store {
        disabled: true,
        ..Default::default()
    };
    let run = |src: &str, site: usize, kind, path: Option<&str>| {
        let (program, plans) = parsed(src, 0);
        let hir = word_hir::build_hir(&program);
        let f = &hir.fns[0];
        let index = HirNodeIndex::for_fn(&program.functions[0], f).unwrap();
        let (id, _) = index
            .expressions()
            .enumerate()
            .filter(|(_, (_, e))| matches!(e.kind, HirExprKind::BinOp(..)))
            .nth(site)
            .unwrap();
        let skip = BTreeSet::new();
        let build = |cache: &Store| {
            let mut opts = options(OptLevel::Release, false, &skip);
            opts.runtime_checks
                .insert((f.def_id, HirExprId(id), kind), path.map(str::to_owned));
            compile_cached(&hir, &program, &plans, opts, cache)
        };
        let cold = build(&uncached).unwrap().0;
        let (module, stats) = build(&store).unwrap();
        equivalent(&module, &cold);
        let (again, hits) = build(&store).unwrap();
        equivalent(&again, &cold);
        warm(hits, 3);
        (module, stats)
    };
    check(&store, source, 0, OptLevel::Release);
    let (module, stats) = run(source, 0, Arithmetic, Some("a.word"));
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 2));
    assert_eq!(
        module.strings,
        ["a.word:1: runtime check failed: arithmetic overflow\n"]
    );
    let moved = format!("\n{source}");
    for (src, site, kind, path) in [
        (source, 0, Arithmetic, Some("b.word")),
        (&moved, 0, Arithmetic, Some("b.word")),
        (source, 0, Arithmetic, None),
        (source, 1, Narrow { min: 0, max: 255 }, None),
        (source, 1, Narrow { min: 0, max: 127 }, None),
        (source, 1, Arithmetic, None),
    ] {
        let (_, stats) = run(src, site, kind, path);
        assert_eq!((stats.lower_runs, stats.opt_runs), (1, 2));
    }
    warm(run(&moved, 1, Arithmetic, None).1, 3);
    let (strict, stats) = check(&store, source, 0, OptLevel::Release);
    assert!(!strict
        .used_intrinsics
        .contains(&word_ir::IntrinsicKind::Trap));
    assert_eq!(stats.lower_hits, 3);
}

#[test]
fn warm_fragments_do_not_hide_unhandled_runtime_sites() {
    let store = Store::default();
    let source = "fn main() -> i64 { ret 42; }";
    check(&store, source, 0, OptLevel::Release);
    let (program, plans) = parsed(source, 0);
    let hir = word_hir::build_hir(&program);
    let skip = BTreeSet::new();
    for id in [0, usize::MAX] {
        let mut opts = options(OptLevel::Release, false, &skip);
        opts.runtime_checks.insert(
            (hir.fns[0].def_id, HirExprId(id), RuntimeCheck::Arithmetic),
            None,
        );
        let error = compile_cached(&hir, &program, &plans, opts, &store).unwrap_err();
        assert!(error.contains("missing runtime check"), "{error}");
    }
    warm(check(&store, source, 0, OptLevel::Release).1, 1);
}

#[test]
fn last_inline_removes_private_body_and_dead_references_on_cache_hits() {
    let source = r#"extern "C" fn missing(x:i64) -> i64;
        fn helper(x:i64) -> i64 eff {io,ffi} {
            if false { io.println("discard"); ret missing(x); }
            io.write_str("keep"); ret x+1;
        }
        fn main() -> i64 eff {io,ffi} { ret helper(41); }"#;
    let store = Store::default();
    let (fast, _) = check(&store, source, 0, OptLevel::Fast);
    assert_eq!(fast.functions.len(), 2);
    assert_eq!(fast.externs.len(), 1);
    assert_eq!(fast.strings, ["discard", "keep"]);
    for file in [0, 3] {
        check(&store, source, file, OptLevel::Release);
        let (m, stats) = check(&store, source, file, OptLevel::Release);
        warm(stats, 2);
        assert_eq!(m.functions.len(), 1);
        assert_eq!(m.entry, Some(word_ir::FuncId(0)));
        assert_eq!(m.strings, ["keep"]);
        assert!(m.externs.is_empty());
        assert_eq!(
            m.used_intrinsics,
            BTreeSet::from([word_ir::IntrinsicKind::IoWriteStr])
        );
        let result = interpret_entry(&m).unwrap();
        assert_eq!(
            (result.ret, result.stdout),
            (InterpVal::Scalar(42), b"keep".to_vec())
        );
    }
}

#[test]
fn moved_return_does_not_request_a_destructor_plan_or_cache_fragment() {
    let src = r#"struct Token { id: i64 }
        fn unused() eff {io} { io.println("discard"); }
        drop Token(self) eff {io} { unused(); }
        pub fn pass(t: Token) -> Token { ret t; }"#;
    let store = Store::default();
    let (m, stats) = check(&store, src, 0, OptLevel::Fast);
    assert_eq!(stats.lower_runs, 1);
    assert_eq!(m.functions.len(), 1);
    assert!(m.strings.is_empty());
    assert_eq!(check(&store, src, 0, OptLevel::Fast).1.lower_hits, 1);
}

#[test]
fn reordered_functions_restore_literal_order_and_inline_origins() {
    let a = r#"pub fn first(x: i64) -> i64 eff { io } { io.write_str("A"); ret x+1; }"#;
    let b = r#"fn next(x: i64) -> i64 eff { io } { io.write_str("B"); ret x+2; }"#;
    let entry = "fn main() -> i64 eff { io } { let x = first(39); ret next(x); }";
    let source = format!("{a} {b} {entry}");
    let moved = format!("\n{b}\n{entry}\n{a}").replace("; ret", ";\nret");
    for (file, other) in [(0, 0), (2, 47)] {
        let store = Store::default();
        let (before, cold) = check(&store, &source, file, OptLevel::Release);
        assert_eq!((cold.lower_runs, cold.opt_runs), (3, 3));
        let (after, hits) = check(&store, &moved, other, OptLevel::Release);
        warm(hits, 3);
        assert_ne!(before.entry, after.entry);
        assert_ne!(before.strings, after.strings);
        assert_eq!(after.functions.len(), 2);
        assert!(!after.fn_index.contains_key("next"));
        let result = interpret_entry(&after).unwrap();
        assert_eq!(result.stdout, b"AB");
        assert_eq!(result.ret, InterpVal::Scalar(42));
        if other != 0 {
            assert!(after.functions.iter().flat_map(|f| &f.blocks).flat_map(|b| &b.insts).any(|i|
                matches!(i,Inst::Debug(e) if matches!(&**e, DebugEvent::Scope(s) if s.iter().any(|site|site.call.file_id==other && site.call.line>1)))));
        }
        warm(check(&store, &source, file, OptLevel::Release).1, 3);
    }
}

#[test]
fn rejected_candidate_shrinks_and_changes_a_nested_expansion() {
    let source = |body: &str| {
        format!(
            "fn leaf(x:i64) -> i64 eff {{ io }} {{ {body} ret x+1; }}
        fn wrapper(x:i64) -> i64 eff {{ io }} {{ ret leaf(x); }}
        pub fn other() -> i64 {{ ret 7; }}
        fn main() -> i64 eff {{ io }} {{ ret wrapper(41); }}"
        )
    };
    let large = source(&"io.write(x);".repeat(75));
    let small = source("");
    let store = Store::default();
    let (before, _) = check(&store, &large, 0, OptLevel::Release);
    let calls = |m: &IrModule| {
        m.functions[m.entry.unwrap().0 as usize]
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i, Inst::Call { .. }))
            .count()
    };
    assert_eq!(calls(&before), 1);
    warm(check(&store, &large, 0, OptLevel::Release).1, 4);
    let (after, changed) = check(&store, &small, 0, OptLevel::Release);
    assert_eq!((changed.lower_runs, changed.opt_runs), (1, 3));
    assert_eq!(calls(&after), 0);
    warm(check(&store, &small, 0, OptLevel::Release).1, 4);
    check(&store, &large, 0, OptLevel::Release);
}

#[test]
fn both_global_stability_decisions_and_extern_abis_are_dependencies() {
    let source = |cond: &str| {
        format!(
            r#"extern "C" fn tick(x:i64) -> i64;
        pub fn hazard(x:i64) -> i64 eff {{ ffi }} {{ if {cond} {{ ret tick(x); }} ret x; }}
        fn add(x:i64) -> i64 {{ ret x+1; }}
        fn main() -> i64 {{ ret add(41); }}"#
        )
    };
    let store = Store::default();
    let dead = source("false");
    let live = source("x == 0");
    let (m, _) = check(&store, &dead, 0, OptLevel::Release);
    assert!(m.externs.is_empty());
    warm(check(&store, &dead, 0, OptLevel::Release).1, 3);
    let (m, changed) = check(&store, &live, 0, OptLevel::Release);
    assert_eq!(m.externs.len(), 1);
    assert_eq!((changed.lower_runs, changed.opt_runs), (1, 3));
    warm(check(&store, &live, 0, OptLevel::Release).1, 3);
    let narrower = live.replace("tick(x:i64)", "tick(x:i32)");
    let (m, changed) = check(&store, &narrower, 0, OptLevel::Release);
    assert_eq!(changed.lower_runs, 1);
    assert_eq!(m.externs[0].arg_tys, vec![word_ir::IrType::I32]);
    warm(check(&store, &narrower, 0, OptLevel::Release).1, 3);
    let pure = live.replace("tick(x)", "x+1");
    let (_, changed) = check(&store, &pure, 0, OptLevel::Release);
    assert_eq!((changed.lower_runs, changed.opt_runs), (1, 3));
}

#[test]
fn function_addresses_and_generated_trampolines_are_relocated() {
    let a = "fn inc(x:i64) -> i64 { ret x+1; } pub fn spawn_a() -> i64 eff {thread,mem} { let h = thread.spawn(inc, 3); ret thread.join(h); }";
    let b = "fn twice(x:i64) -> i64 { ret x*2; } pub fn spawn_b() -> i64 eff {thread,mem} { let h = thread.spawn(twice, 5); ret thread.join(h); }";
    let store = Store::default();
    check(&store, &format!("{a} {b}"), 0, OptLevel::Release);
    let (m, hits) = check(&store, &format!("{b} {a}"), 0, OptLevel::Release);
    assert_eq!(m.functions.len(), 4);
    for (caller, target) in [("spawn_a", "thread$inc"), ("spawn_b", "thread$twice")] {
        let f = &m.functions[m.fn_index[caller].0 as usize];
        assert_eq!(
            word_ir::live::targets(f).collect::<Vec<_>>(),
            [m.fn_index[target]]
        );
        assert!(!m.functions[m.fn_index[target].0 as usize].is_pub);
    }
    warm(hits, 6);
}

#[test]
fn damaged_records_missing_proofs_and_target_changes_fail_closed() {
    let source = "fn main() -> i64 { ret 42; }";
    let mut store = Store::default();
    check(&store, source, 0, OptLevel::Release);
    warm(check(&store, source, 0, OptLevel::Release).1, 1);
    for entry in store.entries.get_mut().values_mut() {
        entry.truncate(3);
    }
    let (_, stats) = check(&store, source, 0, OptLevel::Release);
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 1));
    for entry in store.entries.get_mut().values_mut() {
        entry[5] ^= 1;
    }
    let (_, stats) = check(&store, source, 0, OptLevel::Release);
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 1));
    store.missing.insert("main".into());
    let (_, stats) = check(&store, source, 0, OptLevel::Release);
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 1));
    store.missing.clear();
    store.target = "wasm32".into();
    let (_, stats) = check(&store, source, 0, OptLevel::Fast);
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 0));
    let (_, stats) = check(&store, source, 0, OptLevel::Release);
    assert_eq!((stats.lower_hits, stats.opt_runs), (1, 1));
}

#[test]
fn plans_and_layouts_are_checked_even_with_unchanged_proof_tokens() {
    let source =
        "const N: i64 = 42; struct S { a:i64 = 2 } fn main() -> i64 { let v = S {}; ret v.a + N; }";
    let store = Store::default();
    check(&store, source, 0, OptLevel::Release);
    warm(check(&store, source, 0, OptLevel::Release).1, 1);
    for edited in [
        source.replace("42", "40"),
        source.replace("= 2", "= 6"),
        source.replace("a:i64", "x:i64 = 4, a:i64"),
    ] {
        let (_, stats) = check(&store, &edited, 0, OptLevel::Release);
        assert_eq!((stats.lower_runs, stats.opt_runs), (1, 1));
    }
    let (program, mut plans) = parsed(source, 0);
    let hir = word_hir::build_hir(&program);
    plans
        .get_mut("main")
        .unwrap()
        .values_mut()
        .next()
        .unwrap()
        .span
        .line += 1;
    let error = compile_cached(
        &hir,
        &program,
        &plans,
        options(OptLevel::Release, false, &BTreeSet::new()),
        &store,
    )
    .unwrap_err();
    assert!(error.contains("E_EXIT_PLAN"), "{error}");
}

#[test]
fn disabled_cache_never_reads_keys_or_publishes_fragments() {
    let store = Store {
        disabled: true,
        ..Default::default()
    };
    let source = "fn add(x:i64) -> i64 { ret x+1; } fn main() -> i64 {ret add(41);}";
    let (_, stats) = check(&store, source, 7, OptLevel::Release);
    assert_eq!((stats.lower_runs, stats.opt_runs), (2, 2));
    assert!(store.entries.borrow().is_empty());
}

#[test]
fn recursive_components_preserve_their_order_independent_call_boundaries() {
    let odd = "fn odd(n:i64) -> i64 { if n == 0 { ret 0; } ret even(n-1); }";
    let even = "fn even(n:i64) -> i64 { if n == 0 { ret 1; } ret odd(n-1); }";
    let main = "fn main() -> i64 { ret even(6); }";
    let store = Store::default();
    check(&store, &format!("{even}{odd}{main}"), 1, OptLevel::Release);
    let (m, stats) = check(&store, &format!("{odd}{even}{main}"), 2, OptLevel::Release);
    warm(stats, 3);
    assert_eq!(interpret_entry(&m).unwrap().ret, InterpVal::Scalar(1));
    let leaf = "fn odd(n:i64) -> i64 { ret n; }";
    let (m, stats) = check(&store, &format!("{leaf}{even}{main}"), 2, OptLevel::Release);
    assert_eq!((stats.lower_runs, stats.opt_runs), (1, 3));
    assert_eq!(interpret_entry(&m).unwrap().ret, InterpVal::Scalar(5));
}

#[test]
fn changed_hir_call_target_cannot_replay_an_old_call() {
    use word_hir::{HirCallTarget, HirExprKind, HirStmtKind};
    let source =
        "fn one() -> i64 { ret 1; } fn two() -> i64 { ret 2; } fn main() -> i64 { ret one(); }";
    let store = Store::default();
    check(&store, source, 0, OptLevel::Release);
    let (program, plans) = parsed(source, 0);
    let mut hir = word_hir::build_hir(&program);
    let changed = hir.fns[1].def_id;
    let HirStmtKind::Return(value) = &mut hir.fns[2].body[0].kind else {
        panic!()
    };
    let HirExprKind::Call { target, .. } = &mut value.kind else {
        panic!()
    };
    *target = HirCallTarget::Direct(changed, Vec::new());
    let error = compile_cached(
        &hir,
        &program,
        &plans,
        options(OptLevel::Release, false, &BTreeSet::new()),
        &store,
    )
    .unwrap_err();
    assert!(error.contains("missing signature"), "{error}");
}

#[test]
fn structurally_invalid_records_are_misses_even_with_valid_checksums() {
    use word_ir::reloc::{Fragment, RelocFunc};
    use word_ir::{BlockId, Terminator, ValueId};
    let source = "fn main() -> i64 { ret 42; }";
    let store = Store::default();
    let (module, _) = check(&store, source, 0, OptLevel::Fast);
    let (domain, key) = store.entries.borrow().keys().next().unwrap().clone();
    for term in [
        Terminator::Jump {
            target: BlockId(u32::MAX),
            args: vec![],
        },
        Terminator::Return {
            val: Some(ValueId(u32::MAX)),
            len: None,
        },
    ] {
        let mut f = module.functions[0].clone();
        f.blocks[0].term = term;
        let fragment = Fragment {
            function: RelocFunc::capture(&f, &[], &[], &[], &[], vec![]),
            optimization: None,
        };
        let bytes = fragment.encode(&store, &domain, &key).unwrap();
        store.store(&domain, &key, &bytes);
        let (_, stats) = check(&store, source, 0, OptLevel::Fast);
        assert_eq!(stats.lower_runs, 1);
    }
    let mut bytes = store.load(&domain, &key).unwrap();
    bytes.truncate(bytes.len() - 64);
    bytes[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    let checksum = store.digest(&domain, &[key.as_bytes(), &bytes]);
    bytes.extend(checksum.as_bytes());
    store.store(&domain, &key, &bytes);
    assert_eq!(check(&store, source, 0, OptLevel::Fast).1.lower_runs, 1);
}

#[test]
fn cache_and_debug_visibility_follow_each_artifacts_exports() {
    use word_ir::debug::{DebugInfo, LineTable};
    let src = r#"pub fn internal(x:i64) -> i64 { ret x+1; }
        extern "C" fn bridge(x:i64) -> i64 { ret internal(x); }
        pub fn spare() -> i64 { ret 7; }
        fn main() -> i64 { ret internal(41); }"#;
    let (program, plans) = parsed(src, 0);
    let hir = word_hir::build_hir(&program);
    let mut sources = word_ast::SourceMap::new();
    sources.add_file("", "artifact.word");
    let store = Store::default();
    let build = |level, exports, skip: &[&str]| {
        let hidden = skip.iter().map(|s| s.to_string()).collect();
        let mut opts = options(level, true, &hidden);
        opts.opts.keep_pub_exports = exports;
        compile_cached(&hir, &program, &plans, opts, &store)
            .unwrap()
            .0
    };
    for level in [OptLevel::Fast, OptLevel::Release] {
        let object = build(level, true, &[]);
        assert!(object.functions[object.fn_index["internal"].0 as usize].is_pub);
        let exe = build(level, false, &[]);
        assert!(!exe.fn_index.contains_key("spare"));
        let bridge = &exe.functions[exe.fn_index["bridge"].0 as usize];
        assert!(bridge.is_extern_c);
        assert_eq!(bridge.export_name.as_deref(), Some("bridge"));
        let internal = &exe.functions[exe.fn_index["internal"].0 as usize];
        assert!(!internal.is_pub);
        let offsets = exe
            .functions
            .iter()
            .map(|f| (f.name.clone(), f.id.0 as usize * 4))
            .collect();
        let debug = DebugInfo::for_module(&program, &sources, &exe);
        let funcs = debug
            .functions(
                &offsets,
                &LineTable::default(),
                "main",
                0,
                exe.functions.len() * 4,
            )
            .unwrap();
        assert_eq!(funcs.len(), 3);
        assert!(funcs.iter().all(|f| f.global == (f.name != "internal")));
        let hidden = build(level, true, &["main", "bridge", "internal"]);
        assert_eq!(hidden.entry, None);
        assert_eq!(hidden.functions.len(), 1);
        assert_eq!(hidden.functions[0].name, "spare");
        assert_eq!(build(level, true, &[]).functions, object.functions);
    }
}

#[test]
fn unsigned_print_survives_helper_relocation() {
    let store = Store::default();
    let src = r#"fn main() -> i64 eff { io } {
        io.println(18446744073709551615);
        io.print(0 as usize);
        io.write(9223372036854775808);
        ret 0;
    }"#;
    check(&store, src, 0, OptLevel::Release);
    let (module, stats) = check(&store, src, 0, OptLevel::Release);
    warm(stats, 2);
    assert_eq!(
        interpret_entry(&module).unwrap().stdout,
        b"18446744073709551615\n09223372036854775808"
    );
}

#[test]
fn float_helpers_are_transitive_and_disappear_with_the_last_use() {
    let store = Store::default();
    for (cond, expected) in [("true", "-1.5\n"), ("false", "")] {
        let src =
            format!("fn main() -> i64 eff {{io}} {{ if {cond} {{ io.println(-1.5); }} ret 0; }}");
        check(&store, &src, 0, OptLevel::Release);
        let (module, stats) = check(&store, &src, 0, OptLevel::Release);
        warm(stats, 3);
        let names: Vec<_> = module.functions.iter().map(|f| f.name.as_str()).collect();
        if cond == "true" {
            assert_eq!(names, ["main", "float$text", "float$scale"]);
        } else {
            assert_eq!(names, ["main"]);
            assert!(module.strings.is_empty());
            assert!(module.used_intrinsics.is_empty());
        }
        assert_eq!(
            interpret_entry(&module).unwrap().stdout,
            expected.as_bytes()
        );
    }
}

#[test]
fn selected_dispatch_only_retains_referenced_bodies() {
    let source = r#"fn main() -> i64 { ret 42; }
        pub fn test_skipped() -> i64 { ret 0; }
        extern "C" fn external() -> i64 { ret 9; }
        pub fn test_selected() -> i64 { if false { ret external(); } ret main(); }
        pub fn dispatch() -> i64 { ret test_selected(); }"#;
    let (program, plans) = parsed(source, 0);
    let hir = word_hir::build_hir(&program);
    let skip = program
        .functions
        .iter()
        .filter(|f| f.name != "dispatch")
        .map(|f| f.name.clone())
        .collect();
    let store = Store::default();
    for level in [OptLevel::Fast, OptLevel::Release] {
        let opts = options(level, false, &skip);
        let cold = compile_checked(&hir, &program, &plans, opts.opts, level, false, &skip).unwrap();
        compile_cached(&hir, &program, &plans, opts, &store).unwrap();
        let (module, stats) =
            compile_cached(&hir, &program, &plans, options(level, false, &skip), &store).unwrap();
        assert_eq!(module.functions, cold.functions);
        assert_eq!(stats.lower_hits, 4);
        assert_eq!(module.entry, None);
        let names: Vec<_> = module.functions.iter().map(|f| f.name.as_str()).collect();
        if level == OptLevel::Fast {
            assert_eq!(names, ["main", "external", "test_selected", "dispatch"]);
            assert!(module.functions[1].is_extern_c);
        } else {
            assert_eq!(names, ["dispatch"]);
            warm(stats, 4);
            assert_eq!(module.functions[0].leaf_const_ret, Some(42));
        }
        assert!(module
            .functions
            .iter()
            .all(|f| f.is_pub == (f.name == "dispatch")));
    }
}

#[test]
fn cached_copy_parameters_and_shifts_keep_value_semantics() {
    let source = r#"
        struct P { x: i64 }
        fn adjust(p: P, b: u8) -> i64 {
            p.x = p.x >> 1;
            ret p.x + ((b >> 1) as i64);
        }
        fn main() -> i64 {
            let p = P { x: -8 };
            let result = adjust(p, 254);
            ret result + p.x;
        }
    "#;
    let store = Store::default();
    check(&store, source, 0, OptLevel::Release);
    let (module, stats) = check(&store, source, 0, OptLevel::Release);
    warm(stats, 2);
    assert_eq!(
        interpret_entry(&module).unwrap().ret,
        InterpVal::Scalar(115)
    );
}

#[test]
fn binary_array_fragments_relocate_and_invalidate_on_byte_changes() {
    let store = Store::default();
    for byte in [255, 128] {
        let source = format!(
            "const DATA: [u8; 3] = [0, {byte}, 1];
             fn main() -> i64 {{ ret DATA[1]; }}"
        );
        let (_, cold) = check(&store, &source, 1, OptLevel::Release);
        assert_eq!(cold.lower_runs, 1);
        let (module, stats) = check(&store, &source, 2, OptLevel::Release);
        warm(stats, 1);
        assert_eq!(
            interpret_entry(&module).unwrap().ret,
            InterpVal::Scalar(byte)
        );
    }
}
