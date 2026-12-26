use super::*;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

fn diags(program: &Program) -> Vec<Diagnostic> {
    let dir = std::env::temp_dir().join(format!("word_verify_v3_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(program)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn ok(src: &str) {
    let d = diags(&parse(src));
    assert!(d.is_empty(), "expected a proof for:\n{}\ngot {:#?}", src, d);
}

fn rejects(src: &str, code: &str) {
    let d = diags(&parse(src));
    assert!(
        d.iter().any(|x| x.code == code),
        "expected {} for:\n{}\ngot {:?}",
        code,
        src,
        d.iter()
            .map(|x| (x.code, x.message.clone()))
            .collect::<Vec<_>>()
    );
}

const RES: &str = "
resource Fd [Open]
struct Guard { h: Fd@Open }
drop Guard(self) { let h: Fd@Open = self.h; consume h }
";

const BUF: &str = "
struct Buf { ptr: i64 }
drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, 8) }
fn make() -> Buf { ret Buf { ptr: 0 } }
fn peek(view b: Buf) -> i64 { ret 0 }
";

fn buf(body: &str) -> String {
    format!(
        "{}{}",
        BUF,
        body.replace("eff { mem }", "eff { mem, raw_mem }")
    )
}

#[test]
fn integer_overflow_is_rejected_for_every_width() {
    for (ty, max) in [
        ("i8", "127"),
        ("i16", "32767"),
        ("i32", "2147483647"),
        ("u16", "65535"),
        ("u32", "4294967295"),
        ("u64", "9223372036854775807"),
        ("usize", "9223372036854775807"),
        ("i64", "9223372036854775807"),
    ] {
        rejects(
            &format!("fn f(x: {ty}) -> {ty} {{ ret x + 1 }}"),
            "E_INT_OVERFLOW",
        );
        rejects(
            &format!("fn f(x: {ty}) -> {ty} {{ ret x * 2 }}"),
            "E_INT_OVERFLOW",
        );
        let guard = if max.len() > 18 { "1000" } else { max };
        ok(&format!(
            "fn f(x: {ty}) -> {ty} req x < {guard} {{ ret x + 1 }}"
        ));
    }
}

#[test]
fn unsigned_subtraction_and_negation_underflow() {
    rejects(
        "fn f(a: u32, b: u32) -> u32 { ret a - b }",
        "E_INT_OVERFLOW",
    );
    ok("fn f(a: u32, b: u32) -> u32 req a >= b { ret a - b }");
    rejects("fn f(a: u64) -> u64 { ret -a }", "E_INT_OVERFLOW");
    rejects("fn f(a: i32) -> i32 { ret -a }", "E_INT_OVERFLOW");
    ok("fn f(a: i32) -> i32 req a > 0 { ret -a }");
}

#[test]
fn division_traps_depend_on_signedness() {
    rejects(
        "fn f(a: i8, b: i8) -> i8 req b != 0 { ret a / b }",
        "E_DIV_BY_ZERO",
    );
    ok("fn f(a: i8, b: i8) -> i8 req b > 0 { ret a / b }");
    ok("fn f(a: u64, b: u64) -> u64 req b != 0 { ret a % b }");
    rejects("fn f(a: u64, b: u64) -> u64 { ret a / b }", "E_DIV_BY_ZERO");
}

#[test]
fn shift_amount_is_bounded_by_width() {
    rejects("fn f(a: u32) -> u32 { ret a >> 32 }", "E_SHIFT_OVERFLOW");
    ok("fn f(a: u32) -> u32 { ret a >> 31 }");
}

#[test]
fn mixed_sign_arithmetic_needs_a_cast() {
    rejects(
        "fn f(a: u64, b: i64) -> u64 { ret a + b }",
        "E_TYPE_MISMATCH",
    );
    rejects(
        "fn f(a: u32, b: i32) -> bool { ret a < b }",
        "E_TYPE_MISMATCH",
    );
    ok("fn f(a: u32, b: i64) -> bool { ret a < b }");
    rejects("fn f(a: i64) -> u16 { ret a }", "E_INT_OVERFLOW");
    ok("fn f(a: u8) -> u16 { ret a }");
}

#[test]
fn explicit_shift_bounds_prove_casts_before_large_coefficient_elimination() {
    ok("fn narrow(s: i64, t: i64) -> i64 {
        let a = max(s, 0) as usize;
        let b = max(t, 0) as usize;
        let combined = a | b;
        let x = min(combined >> 32, 4294967295) as i64;
        let other = a | 27929;
        let y = min(other >> 32, 4294967295) as i64;
        let high = b >> 41;
        ret min(high >> 32, 4294967295) as i64;
    }");
    rejects(
        "fn narrow(n: usize) -> u8 { ret min(n >> 32, 256) as u8 }",
        "E_CAST_RANGE",
    );
}

#[test]
fn casts_must_preserve_the_value() {
    rejects("fn f(a: i64) -> u8 { ret a as u8 }", "E_CAST_RANGE");
    rejects("fn f(a: i32) -> u32 { ret a as u32 }", "E_CAST_RANGE");
    rejects("fn f(a: u64) -> i64 { ret a as i64 }", "E_CAST_RANGE");
    ok("fn f(a: i64) -> u8 req a >= 0 && a <= 255 { ret a as u8 }");
    ok("fn f(a: f64) -> u8 { ret a as u8 }");
    rejects("fn f(a: bool) -> f64 { ret a as f64 }", "E_TYPE_MISMATCH");
}

#[test]
fn unsigned_range_facts_are_available() {
    ok("fn f(a: u32) -> i64 ens ret >= 0 { ret a }");
    rejects(
        "fn f(a: i32) -> i64 ens ret >= 0 { ret a }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn call_results_loops_and_match_bindings_keep_width_bounds() {
    ok("fn g() -> u16 { ret 1 } fn f() -> u32 { let x: u32 = g(); ret x + x }");
    rejects(
        "fn g() -> u16 { ret 1 } fn f() -> u16 { let x = g(); ret x + x }",
        "E_INT_OVERFLOW",
    );
    ok("enum E { A(u16), B } fn f(e: E) -> i64 ens ret <= 65535 { match e { E::A(v) => { ret v } E::B => { ret 0 } } }");
    rejects("fn f(n: u8) -> u8 { let mut: u8 = 0; let i: u8 = 0; while i < n inv i <= n dec n - i { mut = mut + 1; i = i + 1 } ret mut }", "E_INT_OVERFLOW");
}

#[test]
fn wide_constants_are_exact() {
    ok("const BIG: u64 = 9223372036854775807 + 9223372036854775807; fn f() -> u64 ens ret > 9223372036854775807 { ret BIG }");
    rejects(
        "const C: i8 = 128; fn f() -> i8 { ret C }",
        "E_CONST_OVERFLOW",
    );
}

#[test]
fn generic_functions_are_rejected_not_panicked() {
    ok("fn id<T>(x: T) -> T { ret x }");
    rejects(
        "struct Box<T> { v: T } fn unbox<T>(b: Box<T>) -> T { ret b.v }",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn floats_stay_out_of_integer_arithmetic() {
    ok("fn f(a: f64, b: f64) -> f64 { ret a / b + 1.0 }");
    rejects("fn f(a: f64) -> i64 { ret a }", "E_TYPE_MISMATCH");
    rejects("fn f(a: i64) -> f64 { ret a }", "E_TYPE_MISMATCH");
    rejects(
        "fn f(a: f64, b: i64) -> f64 { ret a + b }",
        "E_TYPE_MISMATCH",
    );
    rejects("fn f(a: f64) -> f64 { ret a % 2.0 }", "E_TYPE_MISMATCH");
    rejects("fn f(a: f64) -> f64 { ret a & a }", "E_TYPE_MISMATCH");
    rejects("fn f(a: f64) -> f32 { ret a }", "E_TYPE_MISMATCH");
    ok("fn f(a: f32) -> f64 { ret a }");
}

#[test]
fn float_contracts_follow_ieee_ordering() {
    ok("fn g(x: f64) req x < 1.0 {} fn f(y: f64) req y < 1.0 { g(y) }");
    ok("fn g(x: f64) req x < 1.0 {} fn f(y: f64) req y < 0.5 { g(y) }");
    rejects(
        "fn f(x: f64) -> f64 ens ret == x { ret x }",
        "E_PROOF_UNKNOWN",
    );
    ok("fn g(x: f64) req x < 2.0 {} fn f(x: f64) { if x < 2.0 { g(x) } }");
    rejects(
        "fn g(x: f64) req x < 2.0 {} fn f(x: f64) { if x > 2.0 {} else { g(x) } }",
        "E_PROOF_UNKNOWN",
    );
    ok("fn f(x: f64) -> i64 req x < 2.0 ens x < 3.0 { ret 0 }");
}

#[test]
fn droppable_values_cannot_be_used_after_a_move() {
    rejects(
        &buf("fn f() -> i64 eff { mem } { let a = make(); let b = a; ret peek(a) }"),
        "E_USE_AFTER_MOVE",
    );
    rejects(&buf("fn take(b: Buf) eff { mem } {} fn f(c: bool) -> i64 eff { mem } { let a = make(); if c { take(a) } ret peek(a) }"), "E_USE_AFTER_MOVE");
    rejects(&buf("fn take(b: Buf) eff { mem } {} fn f(n: i64) eff { mem } req n >= 0 { let a = make(); let i: i64 = 0; while i < n inv i <= n dec n - i { take(a); i = i + 1 } }"), "E_USE_AFTER_MOVE");
    ok(&buf("fn take(b: Buf) eff { mem } {} fn f() eff { mem } { let a = make(); let x = peek(a); take(a) }"));
    ok(&buf("fn f() -> Buf { let a = make(); ret a }"));
}

#[test]
fn drop_effects_count_at_every_implicit_drop_point() {
    rejects(&buf("fn f() { let a = make() }"), "E_EFFECT_DENIED");
    rejects(&buf("fn f(b: Buf) {}"), "E_EFFECT_DENIED");
    rejects(&buf("fn f() { make() }"), "E_EFFECT_DENIED");
    rejects(&buf("fn f(inout b: Buf) { b = make() }"), "E_EFFECT_DENIED");
    rejects(&buf("struct W { b: Buf } fn f(w: W) {}"), "E_EFFECT_DENIED");
    rejects(
        &buf("fn g() { let a = make() } fn f() { g() }"),
        "E_EFFECT_DENIED",
    );
    ok(&buf("fn f() eff { mem } { let a = make() }"));
    ok(&buf("fn f(view b: Buf) -> i64 { ret 0 }"));
}

#[test]
fn drop_body_effects_are_its_budget() {
    rejects(
        "struct B { ptr: i64 } drop B(self) { mem.free(self.ptr, 8) }",
        "E_EFFECT_DENIED",
    );
}

#[test]
fn linear_fields_are_consumed_exactly_once_in_drop() {
    ok(RES);
    rejects(
        "resource Fd [Open] struct G { h: Fd@Open } drop G(self) { }",
        "E_RESOURCE_LEAK",
    );
    rejects("resource Fd [Open] struct G { h: Fd@Open } drop G(self) { let h = self.h; consume h; let k = self.h; consume k }", "E_USE_AFTER_CONSUME");
    rejects("resource Fd [Open] struct G { h: Fd@Open } drop G(self) { if true { ret } let h = self.h; consume h }", "E_RESOURCE_LEAK");
    rejects(
        "resource Fd [Open] struct G { h: Fd@Open }",
        "E_RESOURCE_LEAK",
    );
}

#[test]
fn resources_moved_into_structs_are_consumed() {
    ok(&format!(
        "{RES} fn f() {{ let h: Fd@Open = new Fd@Open; let g = Guard {{ h: h }} }}"
    ));
    rejects(
        &format!(
            "{RES} fn f() {{ let h: Fd@Open = new Fd@Open; let g = Guard {{ h: h }}; consume h }}"
        ),
        "E_DOUBLE_CONSUME",
    );
}

#[test]
fn partial_moves_are_rejected() {
    rejects(
        &buf("struct W { b: Buf } fn f(w: W) eff { mem } { let x = w.b }"),
        "E_PARTIAL_MOVE",
    );
    rejects(
        &format!("{RES} fn f(g: Guard) {{ let h = g.h; consume h }}"),
        "E_PARTIAL_MOVE",
    );
    ok(&buf(
        "struct W { b: Buf } fn f(w: W) -> i64 eff { mem } { ret peek(w.b) }",
    ));
}

#[test]
fn droppable_temporaries_cannot_be_borrowed() {
    rejects(
        &buf("fn f() -> i64 eff { mem } { ret peek(make()) }"),
        "E_DROP_TEMP",
    );
    ok(&buf(
        "fn f() -> i64 eff { mem } { let a = make(); ret peek(a) }",
    ));
}

#[test]
fn arrays_and_slices_of_droppables_are_unsupported() {
    rejects(&buf("fn f(view s: Slice<Buf>) {}"), "E_UNSUPPORTED_DROP");
    rejects(
        &buf("fn f() eff { mem } { let a = [make()] }"),
        "E_UNSUPPORTED_DROP",
    );
    rejects("drop Nope(self) {}", "E_UNSUPPORTED_DROP");
    let mut twice = parse(&buf(""));
    twice.drops.push(twice.drops[0].clone());
    assert!(diags(&twice).iter().any(|d| d.code == "E_UNSUPPORTED_DROP"));
    rejects(&buf("enum E { A(Buf) } drop E(self) eff { mem } {} fn f(e: E) eff { mem } { match e { E::A(b) => {} } }"), "E_UNSUPPORTED_DROP");
}

#[test]
fn self_cannot_escape_its_drop_body() {
    rejects(
        "struct B { x: i64 } fn take(b: B) {} drop B(self) eff { diverge } { take(self) }",
        "E_UNSUPPORTED_DROP",
    );
}

#[test]
fn recursive_drop_requires_diverge() {
    rejects(
        "struct B { x: i64 } drop B(self) { let other = B { x: 1 } }",
        "E_RECURSION_NON_TOTAL",
    );
}

#[test]
fn borrows_cannot_be_returned_or_stored() {
    rejects(&buf("fn f(view b: Buf) -> Buf { ret b }"), "E_STACK_ESCAPE");
    rejects(
        &buf("fn f(inout b: Buf) eff { mem } { let c = b }"),
        "E_STACK_ESCAPE",
    );
    rejects(
        "struct S { d: Slice<u8> } drop S(self) {} fn f(own s: S) -> Slice<u8> { ret s.d }",
        "E_STACK_ESCAPE",
    );
    rejects(
        "struct S { d: Slice<u8> } drop S(self) {} fn g(view s: S) -> Slice<u8> { ret slice.from_str(\"a\") } fn f(view s: S) { let d = g(s) }",
        "E_STACK_ESCAPE",
    );
    ok("struct S { d: Slice<u8> } drop S(self) {} fn f(view s: S) -> i64 { ret slice.len(s.d) }");
}

#[test]
fn inout_slices_cannot_be_replaced() {
    rejects(
        "fn f(inout s: Slice<u8>) { s = slice.from_str(\"abc\") }",
        "E_STACK_ESCAPE",
    );
}

#[test]
fn buffers_owned_by_a_droppable_are_released_with_it() {
    rejects(
        &buf("fn f() -> i64 eff { mem } { let p = mem.alloc(8); let s = slice.from_buf(p, 0, 8); let b = Buf { ptr: p }; ret s[0] }"),
        "E_USE_AFTER_FREE",
    );
    rejects(
        &buf("fn f() eff { mem } { let p = mem.alloc(8); let a = Buf { ptr: p }; let b = Buf { ptr: p } }"),
        "E_USE_AFTER_FREE",
    );
}

#[test]
fn inout_arguments_must_not_alias() {
    let two = "fn g(inout a: i64, inout b: i64) {} ";
    rejects(
        &format!("{two} fn f() {{ let x = 1; g(x, x) }}"),
        "E_ALIAS_CONFLICT",
    );
    ok(&format!("{two} fn f() {{ let x = 1; let y = 2; g(x, y) }}"));
    ok("fn g(a: i64, inout b: i64) {} fn f() { let x = 1; g(x, x) }");
    ok("struct P { a: i64, b: i64 } fn g(inout a: i64, inout b: i64) {} fn f(inout p: P) { g(p.a, p.b) }");
    rejects(
        "fn g(inout a: i64, view s: [i64; 2]) {} fn f() { let v = [1, 2]; g(v[0], v) }",
        "E_ALIAS_CONFLICT",
    );
    rejects(
        "fn g(inout a: i64) -> i64 { ret 0 } fn f() { let x = 1; if x > 0 && g(x) == 0 {} }",
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn inout_arguments_are_havoced_then_refined_by_ens() {
    let set = "fn set(inout a: i64) ens a == 7 { a = 7 } ";
    ok(&format!(
        "{set} fn f() -> i64 ens ret == 7 {{ let x = 1; set(x); ret x }}"
    ));
    rejects(
        &format!("{set} fn f() -> i64 ens ret == 1 {{ let x = 1; set(x); ret x }}"),
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn any(inout a: i64) {} fn f() -> i64 ens ret == 1 { let x = 1; any(x); ret x }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn bad(inout a: i64) ens a == 7 { a = 8 }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn inout_is_havoced_inside_loops() {
    rejects(
        "fn any(inout a: i64) {} fn f() -> i64 ens ret == 0 { let x = 0; let i = 0; while i < 3 inv i <= 3 dec 3 - i { any(x); i = i + 1 } ret x }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn inout_needs_an_exact_mutable_place() {
    let g = "fn g(inout a: i64) {} ";
    rejects(&format!("{g} fn f() {{ g(1) }}"), "E_TYPE_MISMATCH");
    rejects(&format!("{g} fn f(x: u8) {{ g(x) }}"), "E_TYPE_MISMATCH");
    rejects(
        &format!("{g} fn f(view x: i64) {{ g(x) }}"),
        "E_VIEW_MUTATE",
    );
    rejects(
        &format!("const C: i64 = 1; {g} fn f() {{ g(C) }}"),
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn reassigned_value_params_do_not_leak_into_ens() {
    rejects(
        "fn f(x: i64) -> i64 req x == 0 ens ret == x { x = 5; ret x }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn unit_functions_check_ens_on_fallthrough() {
    rejects("fn f(inout a: i64) ens a > 0 {}", "E_POSTCOND_FAIL");
}

#[test]
fn ens_never_binds_to_an_unrelated_caller_variable() {
    rejects(
        "fn h() -> f64 { ret 1.0 } fn g(a: f64) req a > 0.0 ens a > 0.0 {} fn f(a: f64) req a > 0.0 { g(h()) }",
        "E_PROOF_UNKNOWN",
    );
}

#[test]
fn extern_calls_need_the_ffi_effect() {
    let e = "extern \"C\" fn c_abs(x: i32) -> i32; ";
    rejects(
        &format!("{e} fn f() -> i32 {{ ret c_abs(1) }}"),
        "E_EFFECT_DENIED",
    );
    ok(&format!(
        "{e} fn f() -> i32 eff {{ ffi }} {{ ret c_abs(1) }}"
    ));
    rejects(
        &format!("{e} fn f(x: i64) -> i32 eff {{ ffi }} {{ ret c_abs(x) }}"),
        "E_INT_OVERFLOW",
    );
    rejects(
        &format!("{e} fn f() -> i32 eff {{ ffi }} ens ret >= 0 {{ ret c_abs(1) }}"),
        "E_POSTCOND_FAIL",
    );
    rejects(
        &format!("{e} fn g() eff {{ ffi }} {{ let x = c_abs(1) }} fn f() {{ g() }}"),
        "E_EFFECT_DENIED",
    );
}

#[test]
fn ffi_is_refused_by_a_crate_budget_without_it() {
    let program =
        parse("extern \"C\" fn c_abs(x: i32) -> i32; fn f() -> i32 eff { ffi } { ret c_abs(1) }");
    let dir = std::env::temp_dir().join(format!("word_verify_v3_budget_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let report = Verifier::new(&program)
        .with_cap_policy(CrateCapPolicy::for_crate("", BTreeSet::new()))
        .verify_program(&mut cache, false);
    assert!(report
        .diagnostics
        .iter()
        .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED"));
}

#[test]
fn extern_signatures_are_c_compatible() {
    rejects("struct P { a: i64 } extern \"C\" fn g(p: P);", "E_FFI_TYPE");
    rejects("extern \"C\" fn g(s: Slice<u8>);", "E_FFI_TYPE");
    rejects("extern \"C\" fn g(inout b: bool);", "E_FFI_TYPE");
    rejects(
        "struct P { a: i64 } extern \"C\" fn g() -> P;",
        "E_FFI_TYPE",
    );
    ok("struct P { a: i64 } extern \"C\" fn g(view p: P, inout q: P, view s: Slice<u8>, n: u32);");
}

#[test]
fn exports_cannot_have_unprovable_preconditions() {
    rejects("extern \"C\" fn g(x: i64) req x > 0 { }", "E_FFI_CONTRACT");
    rejects("extern \"C\" fn g(x: i64 { v > 0 }) { }", "E_FFI_CONTRACT");
    rejects(
        "extern \"C\" fn g(inout a: i64, inout b: i64) { }",
        "E_FFI_CONTRACT",
    );
    rejects(
        "enum E { A, B } extern \"C\" fn g(view e: E) { }",
        "E_FFI_TYPE",
    );
    ok("extern \"C\" fn g(x: i32) -> i32 ens ret >= 0 { if x > 0 { ret x } ret 0 }");
}

#[test]
fn foreign_generic_instances_are_verified_in_crate_cache_mode() {
    let mut program = parse("fn inst(x: i64) -> i64 { ret x + 1 }");
    program.functions[0].crate_name = "dep".to_string();
    let dir = std::env::temp_dir().join(format!("word_verify_v3_mono_{}", std::process::id()));
    let cache = CrateProofCache::new(&dir, "root");
    let skipped = Verifier::new(&program).verify_program_with_crate_cache(&cache, false);
    assert_eq!(skipped.total_functions, 0);
    program.functions[0].mono_origin = Some("inst".to_string());
    let checked = Verifier::new(&program).verify_program_with_crate_cache(&cache, false);
    assert_eq!(checked.total_functions, 1);
    assert!(checked
        .diagnostics
        .iter()
        .any(|d| d.code == "E_INT_OVERFLOW"));
}

#[test]
fn drop_bodies_are_counted_and_hashed() {
    let program = parse(&buf(""));
    let dir = std::env::temp_dir().join(format!("word_verify_v3_hash_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let report = Verifier::new(&program).verify_program(&mut cache, false);
    assert_eq!(report.total_functions, 3);
    assert!(report.proof_hashes.contains_key("drop$Buf"));
}

#[test]
fn typed_slice_stores_are_narrowed() {
    rejects("fn f(inout s: Slice<u16>, v: i64) eff { mem } { if slice.len(s) > 0 { slice.set(s, 0, v) } }", "E_INT_OVERFLOW");
    ok("fn f(inout s: Slice<u16>, v: u8) eff { mem } { if slice.len(s) > 0 { slice.set(s, 0, v) } }");
}

#[test]
fn array_literal_arguments_take_the_parameter_element_type() {
    ok("fn g(a: [u8; 2]) {} fn f() { g([1, 2]) }");
    rejects(
        "fn g(a: [u8; 2]) {} fn f() { g([1, 300]) }",
        "E_INT_OVERFLOW",
    );
    rejects(
        "fn g(a: [u8; 2]) {} fn f() { let v = [1, 2]; g(v) }",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn for_loops_over_unsigned_bounds() {
    ok("fn f(n: u32) -> i64 { let s = 0; for i in 0..n { let k: i64 = i } ret s }");
}

#[test]
fn float_struct_fields_get_new_versions_on_assignment() {
    let g = "struct P { x: f64 } fn g(x: f64) req x < 1.0 {} ";
    ok(&format!("{g} fn f(p: P) {{ if p.x < 1.0 {{ g(p.x) }} }}"));
    rejects(
        &format!("{g} fn f(p: P, y: f64) {{ if p.x < 1.0 {{ p.x = y; g(p.x) }} }}"),
        "E_PROOF_UNKNOWN",
    );
    rejects(
        &format!("{g} fn f(y: f64, z: f64) {{ let a = y; if y < 1.0 {{ a = z; g(a) }} }}"),
        "E_PROOF_UNKNOWN",
    );
}

#[test]
fn moves_across_branches_matches_and_returns() {
    ok(&buf("fn take(b: Buf) eff { mem } {} fn f(c: bool) eff { mem } { let a = make(); if c { take(a) } else { take(a) } }"));
    ok(&buf("fn take(b: Buf) eff { mem } {} fn f(n: i64) eff { mem } { let a = make(); while true dec 0 { take(a); ret } }"));
    rejects(&buf("enum E { A(Buf), B } fn f(e: E) eff { mem } { match e { E::A(b) => {} E::B => {} } match e { E::A(b) => {} E::B => {} } }"), "E_USE_AFTER_MOVE");
    ok(&buf(
        "enum E { A(Buf), B } fn f(e: E) eff { mem } { match e { E::A(b) => {} E::B => {} } }",
    ));
    rejects(&buf("enum E { A(Buf), B } fn f(view e: E) eff { mem } { match e { E::A(b) => {} E::B => {} } }"), "E_STACK_ESCAPE");
}

#[test]
fn audit_reports_drop_effects_against_budgets() {
    let program = parse(&buf("fn f(b: Buf) {}"));
    let budgets = BTreeMap::from([("root".to_string(), BTreeSet::new())]);
    let audit = audit_program_effects(&program, &budgets);
    assert!(audit
        .violations
        .iter()
        .any(|v| v.fn_name == "f" && v.effect == "mem"));
}

#[test]
fn u8_overflow_is_rejected_on_the_way_back() {
    rejects("fn f(x: u8) -> u8 { ret x + 1 }", "E_INT_OVERFLOW");
    ok("fn f(x: u8) -> u8 req x < 255 { ret x + 1 }");
}

#[test]
fn a_droppable_cannot_be_rebound_as_another_type() {
    rejects(
        &buf("struct Plain { ptr: i64 } fn f() { let x: Plain = make() }"),
        "E_TYPE_MISMATCH",
    );
    rejects(&buf("fn f() -> i64 { ret make() }"), "E_TYPE_MISMATCH");
}

#[test]
fn constructing_a_droppable_does_not_add_effects() {
    let program = parse(&buf("fn f(p: i64) -> Buf { ret Buf { ptr: p } }"));
    let budgets = BTreeMap::from([("root".to_string(), BTreeSet::new())]);
    let audit = audit_program_effects(&program, &budgets);
    assert!(!audit
        .violations
        .iter()
        .any(|v| v.fn_name == "f" || v.fn_name == "make"));
}

#[test]
fn payload_bindings_reusing_a_name_get_fresh_fields() {
    let src = "struct P { x: i64 } enum E { A(P), B } fn f(a: E, b: E) -> i64 { match a { E::A(v) => { if v.x != 0 { ret 0 } } E::B => {} } match b { E::A(v) => { ret 10 / v.x } E::B => { ret 0 } } }";
    rejects(src, "E_DIV_BY_ZERO");
}

#[test]
fn transitive_drop_effects_reach_callers_through_fields() {
    rejects(
        &buf("struct Outer { b: Buf } fn f(o: Outer) {}"),
        "E_EFFECT_DENIED",
    );
    ok(&buf(
        "struct Outer { b: Buf } fn f(o: Outer) eff { mem } {}",
    ));
}

const FLOATS: &str = "
const PI: f64 = 3.14
const H: f32 = 0.5
const TAU: f64 = PI * 2.0
const NEG: f32 = -(H + 1.0) / H - H
const WIDE: f64 = H
const NARROW: f32 = PI as f32
const THREE: i64 = 3
const FROM_INT: f64 = THREE as f64
";

fn floats(body: &str) -> String {
    format!("{}{}", FLOATS, body)
}

#[test]
fn float_consts_are_typed_opaque_values() {
    ok(&floats(
        "fn f(x: f64) -> f64 { let y = x * PI + TAU + FROM_INT ret -y / WIDE }",
    ));
    ok(&floats("fn f() -> f32 { ret H + NEG * NARROW * 2.0 }"));
    ok(&floats("fn f() -> f64 { ret H }"));
    ok(&floats("fn f(x: f64) -> bool { ret x < PI && PI != TAU }"));
    ok(&floats("fn f() -> i32 { ret PI as i32 }"));
    ok(&floats(
        "fn g(a: f64, b: f32) {} fn f() { g(PI, H) g(H, NARROW) }",
    ));
    ok(&floats(
        "fn g(x: f64) req x < PI {} fn f(y: f64) req y < PI { g(y) }",
    ));
    ok(&floats(
        "struct P { a: f64 = PI, b: f32 = H } fn f() -> f32 { let p = P {} ret p.b * H }",
    ));
    ok(&floats(
        "struct P { a: f64, b: f32 } fn f() -> f64 { let p = P { a: TAU, b: H } ret p.a + PI }",
    ));
    ok(&floats("fn f(PI: i64) -> i64 req PI < 10 { ret PI + 1 }"));
}

#[test]
fn float_consts_keep_their_declared_type_and_stay_out_of_lia() {
    rejects(&floats("fn f() -> f32 { ret PI }"), "E_TYPE_MISMATCH");
    rejects(
        &floats("fn g(a: f32) {} fn f() { g(PI) }"),
        "E_TYPE_MISMATCH",
    );
    rejects(
        &floats("struct P { a: f32 = PI } fn f() { let p = P {} }"),
        "E_TYPE_MISMATCH",
    );
    rejects(&floats("fn f() -> i64 { ret PI }"), "E_TYPE_MISMATCH");
    rejects(
        &floats("fn f(x: f32) -> f64 { ret x + PI }"),
        "E_TYPE_MISMATCH",
    );
    rejects(
        &floats("fn g(x: f64) req x < PI {} fn f(y: f64) { g(y) }"),
        "E_PROOF_UNKNOWN",
    );
    rejects(
        &floats("fn g(x: f64) req x < PI {} fn f(y: f64) req y < TAU { g(y) }"),
        "E_PROOF_UNKNOWN",
    );
    rejects(
        &floats("fn f() -> [i64; PI] { ret [0; 3] }"),
        "E_UNRESOLVED_CONST",
    );
}

#[test]
fn invalid_float_const_initialisers_are_rejected() {
    for src in [
        "const A: i64 = 1.5",
        "const A: f64 = 3",
        "const A: f32 = 1.0 + 2",
        "const A: f64 = 1.0 % 2.0",
        "const B: bool = 1.0 < 2.0",
        "const A: f64 = true as f64",
        "const A: f64 = 1.0 const B: f32 = A",
        "const A: f32 = 1.0 const B: f64 = 1.0 const C: f64 = A + B",
        "const A: f64 = 1.0 const B: i64 = A",
    ] {
        rejects(src, "E_TYPE_MISMATCH");
    }
    rejects("const A: f64 = B const B: f64 = A * 2.0", "E_CONST_CYCLE");
    rejects("const A: f64 = NOPE + 1.0", "E_UNRESOLVED_CONST");
    ok("const A: i8 = 1000.0 as i8 fn f() -> i8 { ret A }");
    ok("const A: i64 = 2.9 as i64 fn f() -> [i64; 2] { let x: [i64; A] = [0; 2] ret x }");
}
