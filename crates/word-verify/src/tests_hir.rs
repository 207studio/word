use word_ast::ast::*;
use word_hash::ProofCache;
use word_hir::{build_hir, ConstVal, HirCallTarget, HirExprKind, HirProgram, HirStmtKind, HirTy};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::{Verifier, VerifyReport};

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

fn mono(src: &str) -> Program {
    word_mono::monomorphize_program(&parse(src)).expect("mono")
}

fn run(verifier: &mut Verifier<'_>) -> VerifyReport {
    let mut cache = ProofCache::load("/tmp/word_hir_unused_cache");
    verifier.verify_program(&mut cache, false)
}

fn outcome(report: &VerifyReport) -> (Vec<String>, usize, usize, usize, usize) {
    let diags = report
        .diagnostics
        .iter()
        .map(|d| {
            format!(
                "{} {} {}:{} {}",
                d.code, d.function, d.line, d.col, d.message
            )
        })
        .collect();
    (
        diags,
        report.total_functions,
        report.proven_obligations,
        report.eliminated_bounds_checks,
        report.eliminated_div_checks,
    )
}

fn codes(program: &Program) -> Vec<&'static str> {
    run(&mut Verifier::new(program))
        .diagnostics
        .iter()
        .map(|d| d.code)
        .collect()
}

fn codes_with(program: &Program, hir: &HirProgram) -> Vec<&'static str> {
    run(&mut Verifier::new_with_hir(program, hir, "linux-x64"))
        .diagnostics
        .iter()
        .map(|d| d.code)
        .collect()
}

fn fn_index(hir: &HirProgram, name: &str) -> usize {
    hir.fns
        .iter()
        .position(|f| f.name == name)
        .expect("function")
}

fn retarget_returned_call(hir: &mut HirProgram, caller: &str, callee: &str) {
    let def = hir.fns[fn_index(hir, callee)].def_id;
    let at = fn_index(hir, caller);
    let HirStmtKind::Return(value) = &mut hir.fns[at].body[0].kind else {
        panic!("return")
    };
    let HirExprKind::Call {
        target: HirCallTarget::Direct(target, _),
        ..
    } = &mut value.kind
    else {
        panic!("call")
    };
    *target = def;
}

fn binding_ty(hir: &HirProgram, function: &str, local: &str) -> HirTy {
    let locals = &hir.fns[fn_index(hir, function)].locals;
    locals
        .iter()
        .find(|l| l.name == local)
        .expect("local")
        .ty
        .clone()
}

const SHAPES: [&str; 3] = [
    "fn clamp(x: i64) -> i64 req x >= 0 ens ret >= 0 && ret <= 10 { if x > 10 { ret 10; } ret x; }\n\
     fn main() -> i64 { ret clamp(12); }\n",
    "fn div(a: i64, b: i64) -> i64 { ret a / b; }\n\
     fn main(a: [i64; 4], i: i64) -> i64 { ret a[i]; }\n",
    "const N: i64 = 4;\n\
     enum E { A, B(u32) }\n\
     fn pick(e: E, a: [i64; N]) -> i64 { match e { E::A => { ret a[0]; } E::B(v) => { let w = v + 1; ret w as i64; } } }\n",
];

#[test]
fn verifier_stores_a_complete_hir_for_a_valid_program() {
    let program = parse("fn id(x: i64) -> i64 ens ret == x { ret x; }\nfn main() -> i64 { let y = id(3); ret y; }\n");
    let verifier = Verifier::new(&program);
    verifier.hir().validate_complete().expect("complete HIR");
    assert_eq!(verifier.hir().fns.len(), program.functions.len());
}

#[test]
fn a_shared_hir_verifies_exactly_like_an_owned_one() {
    for src in SHAPES {
        let program = mono(src);
        let hir = build_hir(&program);
        let owned = run(&mut Verifier::new(&program));
        let shared = run(&mut Verifier::new_with_hir(&program, &hir, "linux-x64"));
        assert_eq!(outcome(&owned), outcome(&shared), "{src}");
    }
}

#[test]
fn the_call_target_in_the_hir_decides_which_contract_is_proven() {
    let program = parse(
        "fn lax(x: i64) -> i64 { ret x; }\n\
         fn strict(x: i64) -> i64 req x > 10 { ret x; }\n\
         fn calls_lax() -> i64 { ret lax(1); }\n\
         fn calls_strict() -> i64 { ret strict(1); }\n",
    );
    let original = build_hir(&program);
    let base = run(&mut Verifier::new_with_hir(
        &program,
        &original,
        "linux-x64",
    ));
    let blamed: Vec<&str> = base
        .diagnostics
        .iter()
        .map(|d| d.function.as_str())
        .collect();
    assert_eq!(blamed, ["calls_strict"]);

    let mut swapped = original.clone();
    retarget_returned_call(&mut swapped, "calls_lax", "strict");
    retarget_returned_call(&mut swapped, "calls_strict", "lax");
    let edited = run(&mut Verifier::new_with_hir(&program, &swapped, "linux-x64"));
    let blamed: Vec<&str> = edited
        .diagnostics
        .iter()
        .map(|d| d.function.as_str())
        .collect();
    assert_eq!(blamed, ["calls_lax"]);
}

#[test]
fn retargeting_a_call_never_reuses_or_publishes_the_ast_proof() {
    let program = parse(
        "fn lax(x: i64) -> i64 { ret x; }
         fn strict(x: i64) -> i64 req x > 10 { ret x; }
         fn caller() -> i64 { ret strict(1); }",
    );
    let mut changed = build_hir(&program);
    retarget_returned_call(&mut changed, "caller", "lax");
    let mut cache = ProofCache::load("/tmp/word_hir_unused_cache");
    let edited =
        Verifier::new_with_hir(&program, &changed, "linux-x64").verify_program(&mut cache, true);
    assert!(edited.diagnostics.is_empty());
    let original = Verifier::new(&program).verify_program(&mut cache, true);
    assert!(original.diagnostics.iter().any(|d| d.function == "caller"));
    assert!(!cache.is_verified(&original.proof_hashes["caller"]));
    cache.mark_verified(original.proof_hashes["caller"].clone());
    let mut changed = build_hir(&program);
    retarget_returned_call(&mut changed, "caller", "lax");
    let edited =
        Verifier::new_with_hir(&program, &changed, "linux-x64").verify_program(&mut cache, true);
    assert_eq!(edited.cached_hits, 0);
}

#[test]
fn the_binding_type_in_the_hir_decides_the_overflow_obligation() {
    let program = parse("fn main(w: i64) -> i64 { let x = w; ret 0; }\n");
    let mut hir = build_hir(&program);
    assert!(codes_with(&program, &hir).is_empty());
    let HirStmtKind::Let { ty, .. } = &mut hir.fns[0].body[0].kind else {
        panic!("let")
    };
    assert_eq!(*ty, HirTy::I64);
    *ty = HirTy::U8;
    assert!(codes_with(&program, &hir).contains(&"E_INT_OVERFLOW"));
}

#[test]
fn a_user_function_still_shadows_a_builtin_name() {
    let program = parse(
        "fn min(a: i64, b: i64) -> i64 req a < b { ret a; }\n\
         fn main() -> i64 { ret min(5, 3); }\n",
    );
    assert_eq!(codes(&program), ["E_PRECOND_FAIL"]);
}

#[test]
fn let_match_binds_the_backend_type_of_the_first_non_literal_arm() {
    for src in [
        "fn main(c: i64, w: u32) -> bool { let x = match c { 0 => 1, _ => w }; let y = x + 1; ret y > 0; }\n",
        "struct P { a: u32 }\n\
         fn main(c: i64, p: P) -> bool { let x = match c { 0 => 1, _ => p.a }; let y = x * 2; ret y > 0; }\n",
        "fn main(c: i64, w: i8) -> bool { let x = match c { 0 => 100, _ => w }; let y = x + 100; ret y > 0; }\n",
        "fn main(c: i64, w: u32) -> bool { let x = match c { 0 => 1, 1 => 70000000000, _ => w }; ret x > 0; }\n",
    ] {
        assert_eq!(codes(&parse(src)), ["E_INT_OVERFLOW"], "{src}");
    }
    let byte = parse("fn main(c: i64, w: u8) -> bool { let x = match c { 0 => 1, _ => w }; let y = x + 1; ret y > 0; }\n");
    assert_eq!(codes(&byte), ["E_INT_OVERFLOW"]);
    assert_eq!(
        binding_ty(Verifier::new(&byte).hir(), "main", "x"),
        HirTy::U8
    );
}

#[test]
fn a_u8_constant_can_be_explicitly_widened() {
    let program = parse(
        "const C: u8 = 200;\n\
         fn main(c: i64) -> i64 { let x = C as i64; let z = match c { 0 => C as i64, _ => 1 }; let y = x + 100; let w = z + 100; ret y + w; }\n",
    );
    assert!(codes(&program).is_empty());
    let verifier = Verifier::new(&program);
    assert_eq!(binding_ty(verifier.hir(), "main", "x"), HirTy::I64);
    assert_eq!(binding_ty(verifier.hir(), "main", "z"), HirTy::I64);
}

#[test]
fn binding_the_result_of_a_unit_builtin_yields_no_number() {
    let unused = parse(
        "fn main() -> i64 eff { mem, raw_mem } { let p = mem.alloc(8); let x = mem.free(p, 8); ret 0; }\n",
    );
    assert!(codes(&unused).is_empty());
    let used = parse(
        "fn main(a: i64) -> i64 eff { mem, raw_mem } { let p = mem.alloc(8); let x = mem.store_i64(p, 0, a); mem.free(p, 8); ret x + 1; }\n",
    );
    assert!(codes(&used).contains(&"E_TYPE_MISMATCH"));
}

#[test]
fn a_constant_the_hir_values_differently_is_a_hard_error() {
    let program = parse("const N: i64 = 4;\nfn main(a: [i64; N]) -> i64 { ret a[0]; }\n");
    let mut hir = build_hir(&program);
    assert!(codes_with(&program, &hir).is_empty());
    hir.consts.values.insert("N".to_string(), ConstVal::Int(5));
    let found = codes_with(&program, &hir);
    assert!(found.contains(&"E_HIR_DISAGREE"), "{found:?}");
}

#[test]
fn same_named_constants_of_two_crates_keep_their_own_values() {
    let mut program = parse(
        "const N: i64 = 2;\n\
         const M: i64 = 5;\n\
         fn first(a: [i64; N]) -> i64 ens ret == 2 { let x = a[1]; ret N; }\n\
         fn second(a: [i64; N]) -> i64 ens ret == 5 { let x = a[4]; ret N; }\n",
    );
    program.consts[1].name = "N".to_string();
    program.consts[0].crate_name = "a".to_string();
    program.consts[1].crate_name = "b".to_string();
    program.functions[0].crate_name = "a".to_string();
    program.functions[1].crate_name = "b".to_string();
    for f in &mut program.functions {
        f.params[0].ty = Type::NamedArray(Box::new(Type::I64), "N".to_string());
    }
    let found = run(&mut Verifier::new(&program));
    assert!(found.diagnostics.is_empty(), "{:#?}", outcome(&found).0);
}

#[test]
fn every_instance_of_a_generic_drop_reads_its_own_hir_body() {
    let program = mono(
        "pub struct Cell<T> { ptr: i64 }\n\
         drop Cell<T>(self) eff { mem, raw_mem } { let v = mem.take::<T>(self.ptr, 0); mem.put::<T>(self.ptr, 0, v); mem.free(self.ptr, mem.size_of::<T>()); }\n\
         pub fn cell_new<T>(own v: T) -> Cell<T> eff { mem, raw_mem } { let p = mem.alloc(mem.size_of::<T>()); mem.put::<T>(p, 0, v); ret Cell { ptr: p }; }\n\
         pub struct Counter { n: i64 }\n\
         pub struct Gauge { n: u8 }\n\
         fn main() -> i64 eff { mem, raw_mem } { let a = cell_new::<Counter>(Counter { n: 1 }); let b = cell_new::<Gauge>(Gauge { n: 1 }); ret 0; }\n",
    );
    let mut verifier = Verifier::new(&program);
    let report = run(&mut verifier);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert_eq!(verifier.hir_fallbacks(), 0);
}

#[test]
fn the_corpus_is_verified_without_hir_fallbacks() {
    for (name, src) in [
        (
            "v2_1_showcase",
            include_str!("../../../examples/v2_1_showcase.word"),
        ),
        (
            "v3_phase2_showcase",
            include_str!("../../../examples/v3_phase2_showcase.word"),
        ),
        (
            "wordc_bootstrap",
            include_str!("../../../selfhost/wordc_bootstrap.word"),
        ),
    ] {
        let program = mono(src);
        let mut verifier = Verifier::new(&program);
        let report = run(&mut verifier);
        assert!(report.total_functions > 0, "{name}");
        assert_eq!(verifier.hir_fallbacks(), 0, "{name}");
    }
}

#[test]
fn broken_hir_cannot_read_or_populate_the_proof_cache() {
    let program = parse("opaque struct S { n: i64 } inv n > 0 fn f() { let s = S { n: 0 } }");
    let baseline = run(&mut Verifier::new(&program));
    assert!(baseline.diagnostics.iter().any(|d| d.code == "E_TYPE_INV"));
    let digest = &baseline.proof_hashes["f"];
    let mut cache = ProofCache::load("/tmp/word_hir_unused_cache");
    for corrupt in [
        (|h: &mut HirProgram| h.structs.clear()) as fn(&mut HirProgram),
        |h| h.structs[0].def = h.fns[0].def_id,
        |h| h.structs[0].crate_name = "other".into(),
        |h| h.structs[0].name = "Other".into(),
        |h| h.structs[0].invariants.clear(),
        |h| h.fns[0].def_id = word_hir::DefId(u32::MAX),
        |h| h.fns[0].body.clear(),
        |h| h.fns[0].locals.clear(),
        |h| h.program_enum_count = usize::MAX,
        |h| {
            let HirStmtKind::Let { ty, .. } = &mut h.fns[0].body[0].kind else {
                panic!("let")
            };
            *ty = HirTy::Struct(word_hir::DefId(u32::MAX), vec![]);
        },
    ] {
        let mut hir = build_hir(&program);
        corrupt(&mut hir);
        let report =
            Verifier::new_with_hir(&program, &hir, "linux-x64").verify_program(&mut cache, true);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_HIR_DISAGREE"),
            "{report:?}"
        );
        assert_eq!((report.total_functions, report.cached_hits), (0, 0));
        assert!(report.proof_hashes.is_empty());
        assert!(!cache.is_verified(digest));
        cache.mark_verified(digest.clone());
        let warm =
            Verifier::new_with_hir(&program, &hir, "linux-x64").verify_program(&mut cache, true);
        assert_eq!((warm.total_functions, warm.cached_hits), (0, 0));
        assert_eq!(warm.diagnostics[0].code, "E_HIR_DISAGREE");
        cache = ProofCache::load("/tmp/word_hir_unused_cache");
    }
}

#[test]
fn opaque_indexed_field_uses_the_resolved_hir_owner() {
    let mut p = parse("opaque struct Box { raw: i64 } struct Local { raw: i64 } fn f(xs: [Box; 1]) req xs[0].raw >= 0 {}");
    p.structs[0].crate_name = "a".into();
    p.structs[1].crate_name = "b".into();
    p.structs[1].name = "Box".into();
    p.functions[0].crate_name = "b".into();
    p.functions[0].params[0].ty = Type::Array(Box::new(Type::Struct("a::Box".into())), 1);
    assert!(codes(&p).contains(&"E_OPAQUE_FIELD_IN_CONTRACT"));
}

#[test]
fn overlapping_array_impls_use_their_own_crates_constants() {
    let mut p = parse(
        "const N: i64 = 2; const M: i64 = 5;
        iface Tag { fn tag(view self) -> i64; }
        impl Tag for [i64; M] { fn tag(view self) -> i64 { ret 1; } }
        impl Tag for [i64; 5] { fn tag(view self) -> i64 { ret 2; } }",
    );
    p.consts[0].crate_name = "a".into();
    p.consts[1].crate_name = "b".into();
    p.consts[1].name = "N".into();
    p.ifaces[0].crate_name = "b".into();
    for implementation in &mut p.iface_impls {
        implementation.crate_name = "b".into();
    }
    p.iface_impls[0].target_ty = Type::NamedArray(Box::new(Type::I64), "N".into());
    assert!(codes(&p).contains(&"E_IFACE_DUPLICATE_IMPL"));
}

#[test]
fn nested_spawn_argument_uses_its_own_hir_contract() {
    let program = parse(
        "fn lax(x:i64)->i64 {ret x}
         fn strict(x:i64)->i64 req x > 10 {ret x}
         fn work(x:i64)->i64 {ret x}
         fn f()->i64 eff {thread, mem} {let t = thread.spawn(work, lax(1)); ret thread.join(t)}",
    );
    let mut hir = build_hir(&program);
    assert!(codes_with(&program, &hir).is_empty());
    let strict = hir.fns[fn_index(&hir, "strict")].def_id;
    let at = fn_index(&hir, "f");
    let HirStmtKind::Let { value, .. } = &mut hir.fns[at].body[0].kind else {
        panic!()
    };
    let HirExprKind::Call { args, .. } = &mut value.kind else {
        panic!()
    };
    let HirExprKind::Call { target, .. } = &mut args[1].kind else {
        panic!()
    };
    *target = HirCallTarget::Direct(strict, Vec::new());
    assert_eq!(codes_with(&program, &hir), ["E_PRECOND_FAIL"]);
}

#[test]
fn omitted_field_uses_its_own_hir_contract() {
    let program = parse(
        "fn lax(x:i64)->i64 {ret x}
         fn strict(x:i64)->i64 req x > 10 {ret x}
         struct Pair {a:i64, b:i64 = lax(1)}
         fn f()->i64 {let pair = Pair {a:1}; ret pair.b}",
    );
    let mut hir = build_hir(&program);
    assert!(codes_with(&program, &hir).is_empty());
    let strict = hir.fns[fn_index(&hir, "strict")].def_id;
    let default = hir.structs[0].defaults[1].as_mut().unwrap();
    let HirExprKind::Call { target, .. } = &mut default.kind else {
        panic!()
    };
    *target = HirCallTarget::Direct(strict, Vec::new());
    assert_eq!(codes_with(&program, &hir), ["E_PRECOND_FAIL"]);
}

#[test]
fn cloned_sibling_calls_keep_distinct_contracts_after_shadow_renaming() {
    let mut program = parse(
        "fn lax(x:i64)->i64 {ret x}
         fn strict(x:i64)->i64 req x > 10 {ret x}
         fn test(x:i64)->bool {if true {let x = 1; ret lax(x) == lax(x)} ret false}",
    );
    let StmtKind::If { then_body, .. } = &mut program.functions[2].body[0].kind else {
        panic!()
    };
    let StmtKind::Return(sum) = &mut then_body[1].kind else {
        panic!()
    };
    let ExprKind::BinOp(_, left, right) = &mut sum.kind else {
        panic!()
    };
    *right = left.clone();
    let original = build_hir(&program);
    assert_eq!(codes_with(&program, &original), Vec::<&str>::new());
    let strict = original.fns[1].def_id;
    for i in 0..2 {
        let mut hir = original.clone();
        let HirStmtKind::If { then_body, .. } = &mut hir.fns[2].body[0].kind else {
            panic!()
        };
        let HirStmtKind::Return(sum) = &mut then_body[1].kind else {
            panic!()
        };
        let HirExprKind::BinOp(_, left, right) = &mut sum.kind else {
            panic!()
        };
        let HirExprKind::Call { target, .. } = &mut [left, right][i].kind else {
            panic!()
        };
        *target = HirCallTarget::Direct(strict, Vec::new());
        assert_eq!(codes_with(&program.clone(), &hir), ["E_PRECOND_FAIL"]);
    }
}

#[test]
fn replay_binds_a_cloned_loop_to_its_own_shadow_scope() {
    let mut program=parse("fn f(x:bool) { if x {let x = true; while x {break}} else {let x = false; while x {break}} }");
    let f = &mut program.functions[0];
    let StmtKind::If {
        then_body,
        else_body,
        ..
    } = &mut f.body[0].kind
    else {
        panic!()
    };
    else_body[1] = then_body[1].clone();
    let StmtKind::While { cond, .. } = &then_body[1].kind else {
        panic!()
    };
    let property = cond.clone();
    let mut names = Vec::new();
    for i in 0..2 {
        let mut properties = [property.clone()];
        let path = word_own::HirPath::default().child(0).child(i).child(1);
        assert!(crate::shadow::bind_loop_properties(
            f,
            &path,
            &mut properties
        ));
        let ExprKind::Var(name) = &properties[0].kind else {
            panic!()
        };
        names.push(name.clone());
    }
    assert_ne!(names[0], names[1]);
}
