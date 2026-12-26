use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use word_ast::Program;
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
    verify_module(&module).unwrap();
    assert_eq!(module.functions, cold.functions);
    assert_eq!(module.fn_index, cold.fn_index);
    assert_eq!(module.entry, cold.entry);
    assert_eq!(module.strings, cold.strings);
    assert_eq!(module.used_intrinsics, cold.used_intrinsics);
    assert_eq!(module.externs, cold.externs);
    (module, stats)
}

fn warm(stats: CacheStats, count: usize) {
    assert_eq!((stats.lower_runs, stats.opt_runs), (0, 0), "{stats:?}");
    assert_eq!((stats.lower_hits, stats.opt_hits), (count, count));
}

#[test]
fn reordered_functions_restore_literal_order_and_inline_origins() {
    let a = r#"fn first(x: i64) -> i64 eff { io } { io.write_str("A"); ret x+1; }"#;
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
    assert_eq!(m.functions.len(), 6);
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
