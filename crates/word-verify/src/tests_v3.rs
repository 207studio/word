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
    rejects("fn f(a: f64) -> u8 { ret a as u8 }", "E_CAST_RANGE");
    ok("fn f(a: f64) -> u8 req a >= 0.0 && a <= 255.0 { ret a as u8 }");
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
    ok("fn g() -> u16 { ret 1 } fn f() -> u16 { let x = g(); ret x + x }");
    rejects(
        "fn g() -> u16 { ret 65535 } fn f() -> u16 { let x = g(); ret x + x }",
        "E_INT_OVERFLOW",
    );
    ok("enum E { A(u16), B } fn f(e: E) -> i64 ens ret <= 65535 { match e { E::A(v) => { ret v } E::B => { ret 0 } } }");
    let counted = "fn f(n: u8) -> u8 { let mut: u8 = 0; let i: u8 = 0; while i < n inv i <= n dec n - i { mut = mut + 1; i = i + 1 } ret mut }";
    ok(counted);
    rejects(
        &counted.replace("mut: u8 = 0", "mut: u8 = 1"),
        "E_INT_OVERFLOW",
    );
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
fn partial_moves_require_owned_structs_without_drop() {
    ok(&buf(
        "struct W { b: Buf } fn f(w: W) eff { mem } { let x = w.b }",
    ));
    ok(&buf("struct W { b: Buf } fn f(w: W) -> Buf { ret w.b }"));
    rejects(
        &buf("struct W { b: Buf, c: Buf } fn f(w: W) -> Buf { ret w.b }"),
        "E_EFFECT_DENIED",
    );
    rejects(
        &buf("struct W { b: Buf } fn f(w: W) eff { mem } { let x = w.b; let y = w.b }"),
        "E_USE_AFTER_MOVE",
    );
    rejects(
        &buf("struct W { b: Buf } drop W(self) eff { mem } {} fn f(w: W) eff { mem } { let x = w.b }"),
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
    ok(&buf("fn f() -> i64 eff { mem } { ret peek(make()) }"));
    rejects(
        &buf("fn id(view b: Buf) -> view Buf { ret b } fn f() -> view Buf eff { mem } { ret id(make()) }"),
        "E_STACK_ESCAPE",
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
    ok("struct S { d: Slice<u8> } drop S(self) {} fn g(view s: S) -> Slice<u8> { ret slice.from_str(\"a\") } fn f(view s: S) { let d = g(s) }");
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
fn replacing_an_owned_loop_value_invalidates_only_the_previous_storage() {
    let owner = buf("fn next(own b: Buf) -> Buf eff { mem } {
            b.ptr = mem.realloc(b.ptr, 8, 8);
            ret b;
        }
        fn run(own b: Buf) -> Buf eff { mem } {
            let alias = b.ptr;
            let i = 0;
            while i < 3 inv i >= 0 && i <= 3 dec 3 - i {
                b = next(b);
                i = i + 1;
            }
            ret b;
        }
        fn main() eff { mem } {
            let seed = Buf { ptr: mem.alloc(8) };
            let b = run(seed);
            let value = peek(b);
        }");
    ok(&owner);
    rejects(
        &owner
            .replace(
                "let b = run(seed);",
                "let ptr = seed.ptr; let b = run(seed);",
            )
            .replace("peek(b)", "mem.load_i64(ptr, 0)"),
        "E_USE_AFTER_FREE",
    );
    rejects(
        &owner.replace("i = i + 1;", "let bad = mem.load_i64(alias, 0); i = i + 1;"),
        "E_USE_AFTER_FREE",
    );
    rejects(
        &owner.replace("b = next(b);", "let other = next(b);"),
        "E_USE_AFTER_MOVE",
    );
    rejects(
        &owner.replace("b.ptr = mem.realloc(b.ptr, 8, 8);", "mem.free(b.ptr, 8);"),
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
    ok(&buf("enum E { A(Buf), B } fn f(view e: E) { match e { E::A(b) => { let n = peek(b) } E::B => {} } }"));
    rejects(&buf("enum E { A(Buf), B } fn f(view e: E) eff { mem } { match e { E::A(b) => { let moved = b } E::B => {} } }"), "E_STACK_ESCAPE");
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
    rejects(
        "const A: i8 = 1000.0 as i8 fn f() -> i8 { ret A }",
        "E_CAST_RANGE",
    );
    ok("const A: i8 = 100.0 as i8 fn f() -> i8 { ret A }");
    ok("const A: i64 = 2.9 as i64 fn f() -> [i64; 2] { let x: [i64; A] = [0; 2] ret x }");
}

#[test]
fn inferred_loop_bounds_include_zero_trip_and_stride() {
    ok("fn f(n: i64) -> i64 req n >= 0 ens ret == 0 { let left = n; while left > 0 { left = left - 1 } ret left }");
    ok("fn f(n: i64) -> i64 ens ret >= 0 { let i = 0; while i < n { i = i + 1 } ret i }");
    ok("fn f(n: i64) -> i64 req n >= 1 && n <= 100 ens ret >= n && ret <= n + 2 { let i = 1; while i < n { i = i + 3 } ret i }");
    ok("fn f(n: i64) -> i64 req n >= 1 && n < 100 ens ret == n + 1 { let i = 1; while i <= n { i = i + 1 } ret i }");
    ok("fn f(n: i64) -> i64 req n >= 0 ens ret >= -2 && ret < 0 { let i = n; while i >= 0 { i = i - 2 } ret i }");
    rejects(
        "fn f(n: i64) -> i64 ens ret == n { let i = 0; while i < n { i = i + 1 } ret i }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn for_exit_preserves_skipped_assignments() {
    ok("fn never() -> bool ens ret == false { let seen = false; for i in 0..0 { seen = true; } ret seen; }");
    for exit in ["", "break;"] {
        let source = format!(
            "fn any(n: i64) -> bool req n >= 0 ens n > 0 || ret == false {{
                let seen = false; for i in 0..n {{ seen = true; {exit} }} ret seen;
            }}"
        );
        ok(&source);
        rejects(&source.replace("n > 0 || ", ""), "E_POSTCOND_FAIL");
    }
}

#[test]
fn for_exit_preserves_guarded_quantifiers() {
    for extra in ["", "inv s.len > 0"] {
        ok(&format!(
            "fn fill(inout s: Slice<i64>) ens forall j in 0..s.len => s[j] == j eff {{ mem }} {{
                for i in 0..s.len {extra} inv forall j in 0..i => s[j] == j {{ s[i] = i; }}
            }}"
        ));
    }
    rejects(
        "fn f(n: i64) req n >= 0 ens n > 0 { for i in 0..n inv n > 0 {} }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "fn stop(inout s: Slice<i64>) ens forall j in 0..s.len => s[j] == j eff { mem } {
            for i in 0..s.len inv s.len > 0 inv forall j in 0..i => s[j] == j {
                if i == 0 { break; } s[i] = i;
            }
        }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn inferred_loop_progress_is_checked_on_every_backedge() {
    for body in [
        "i = i",
        "i = i - 1",
        "if b { i = i + 1 }",
        "let i = 1; i = i + 1",
    ] {
        rejects(
            &format!("fn f(b: bool) {{ let i = 0; while i < 9 {{ {body} }} }}"),
            "E_LOOP_NO_PROGRESS",
        );
    }
    rejects(
        "fn f(n: i64) req n >= 0 { let i = 0; while i <= n { i = i + 1 } }",
        "E_INT_OVERFLOW",
    );
    rejects(
        "fn f() { let i = 0; while i < 7 dec i { i = i + 1 } }",
        "E_LOOP_NO_PROGRESS",
    );
    rejects(
        "fn f() { let i = 0; while i < 7 inv i > 0 { i = i + 1 } }",
        "E_LOOP_INV_ENTRY",
    );
    rejects(
        "fn f() { let i = 0; while i < 7 inv i <= 7 { i = 8; break } }",
        "E_LOOP_INV_BREAK",
    );
}

#[test]
fn inferred_bracket_and_accumulator_invariants() {
    let bracket = |step: &str| {
        format!("fn f(view a: Slice<i64>, key: i64) -> i64 ens ret >= 0 && ret <= a.len {{ let lo = 0; let hi = a.len; while lo < hi {{ let mid = lo + (hi - lo) / 2; if a[mid] < key {{ lo = {step} }} else {{ hi = mid }} }} ret lo }}")
    };
    ok(&bracket("mid + 1"));
    rejects(&bracket("mid"), "E_LOOP_NO_PROGRESS");
    ok("fn f(a: [i32; 5]) -> i64 { let i = 0; let s = 0; while i < 5 { s = s + a[i]; i = i + 1 } ret s }");
    ok("fn f(n: i64) -> i64 req n >= 0 && n <= 100000 ens ret >= 0 { let i = 0; let s = 0; while i < n { s = s + i; i = i + 1 } ret s }");
}

#[test]
fn inferred_break_exit_does_not_assume_the_negated_guard() {
    ok("fn f(a: [i64; 5]) -> i64 ens ret >= -1 && ret < 5 { let i = 0; let x = -1; while i < 5 { if a[i] > 0 { x = i; break } i = i + 1 } ret x }");
    rejects("fn f(b: bool) -> i64 ens ret == 5 { let i = 0; while i < 5 { if b { break } i = i + 1 } ret i }","E_POSTCOND_FAIL");
}

#[test]
fn loop_condition_does_not_restore_a_pre_call_invariant_on_exit() {
    let clear = "fn clear(inout x: i64) -> bool ens x == 0 && ret == false { x = 0; ret false }";
    rejects(&format!("{clear} fn f() -> i64 ens ret == 5 {{ let x = 5; while clear(x) inv x == 5 dec 0 {{ break }} ret x }}"),"E_ALIAS_CONFLICT");
    let set =
        "struct C { val: i64 } fn clear(x: C) -> bool ens ret == false { x.val = 0; ret false }";
    ok(&format!("{set} fn f() -> i64 ens ret == 5 {{ let x = C {{ val: 5 }}; while clear(x) inv x.val == 5 dec 0 {{ break }} ret x.val }}"));
}

#[test]
fn inference_uses_independent_masks_constant_steps_and_parameter_ranges() {
    ok("fn slot(seed: i64) -> i64 ens ret >= 0 && ret < 8 { let p = seed & 7; let i = 0; while i < 31 { p = (p + 1) & 7; i = i + 1 } ret p }");
    ok("fn sum(n: i64, x: i64) -> i64 req n >= 0 && n <= 12 && x >= 1 && x <= 42 ens ret >= 0 && ret <= n * 42 { let i = 0; let s = 0; while i < n { s = s + x; i = i + 1 } ret s }");
    ok("fn stride(n: i64) -> i64 req n >= 0 && n < 100 ens ret >= n && ret < n + 4 { let k = 4; let i = 0; while i < n { i = i + k } ret i }");
    ok("fn count(n: i64) -> i64 req n >= 0 ens ret == n { let i = 0; while i != n { i = i + 1 } ret i }");
    rejects(
        "fn missed() { let i = 0; while i != 5 { i = i + 2 } }",
        "E_LOOP_DEC_NEG",
    );
    rejects(
        "fn mutable_step() { let k = 4; let i = 0; while i < 12 { i = i + k; k = 0 } }",
        "E_LOOP_NO_PROGRESS",
    );
    rejects("fn wrapped() -> i64 ens ret >= 0 { let s = 9223372036854775807; let i = 0; while i < 1 { s = wrapping_add(s, 1); i = i + 1 } ret s }", "E_POSTCOND_FAIL");
}

#[test]
fn nested_loop_replay_does_not_repeat_discovery_at_the_budget_boundary() {
    let prefix = (0..54)
        .map(|n| format!("let x{n} = 0; while x{n} < 4 {{ x{n} = x{n} + 1; }}"))
        .collect::<String>();
    ok(&format!("fn f() {{ {prefix} let i = 0; while i < 4 {{ let j = 0; while j < 2 {{ j = j + 1; }} i = i + 1; }} }}"));
}

#[test]
fn inferred_positive_lower_bound_survives_nested_trials() {
    ok("fn f(n: i64) req n >= 1 && n <= 100 { let i = 1; while i < n { let k = 1; while k < i { let a = 40 / k; k = k + 1 } i = i + 1 } }");
    rejects("fn f(n: i64) req n >= 1 && n <= 100 { let i = 1; while i < n { let k = 1; while k < i { k = k } i = i + 1 } }", "E_LOOP_NO_PROGRESS");
}

#[test]
fn inferred_mask_and_guarded_initial_value() {
    ok("fn f(seed: i64, n: i64) -> i64 req n > 0 && n <= 100 ens ret >= 0 && ret < n { let mask = n - 1; let p = seed & mask; let i = 0; while i < n { p = (p + 1) & mask; i = i + 1 } ret p }");
    ok("fn f(n: i64) -> i64 req n >= 0 ens n != 0 || ret == 42 { let h = 42; let i = 0; while i < n { h = wrapping_add(h, i); i = i + 1 } ret h }");
}

#[test]
fn loop_backedge_cannot_reuse_a_buffer_absorbed_by_an_implicit_drop() {
    rejects(&buf("fn f() eff { mem } { let p = mem.alloc(8); let i = 0; while i < 2 { let b = Buf { ptr: p }; i = i + 1 } }"),"E_USE_AFTER_FREE");
}

#[test]
fn range_endpoints_and_narrowing() {
    for (ty, lo, hi) in [
        ("i8", "-128", "127"),
        ("u8", "0", "255"),
        ("i16", "-32768", "32767"),
        ("u16", "0", "65535"),
        ("i32", "-2147483648", "2147483647"),
        ("u32", "0", "4294967295"),
        ("i64", "-9223372036854775808", "9223372036854775807"),
        ("u64", "0", "18446744073709551615"),
    ] {
        ok(&format!("fn id(x: {ty}{{{lo}..={hi}}}) -> {ty}{{{lo}..={hi}}} {{ ret x }} fn f(x: {ty}) -> {ty} {{ ret id(x) }}"));
    }
    ok("fn f(x: i64{0..256}) -> u8 { ret x }");
    rejects("fn f(x: i64{0..=256}) -> u8 { ret x }", "E_INT_OVERFLOW");
    ok("fn z() -> i64{0..=0} { ret 0 }");
    rejects(
        "fn f(x: u64{0..=18446744073709551615}) -> u64{0..18446744073709551615} { ret x }",
        "E_POSTCOND_FAIL",
    );
    ok("fn f(x: i64{0..=255}) -> u8 { ret x as u8 }");
    rejects(
        "fn f(x: i64{0..=256}) -> u8 { ret x as u8 }",
        "E_CAST_RANGE",
    );
    rejects(
        "const ZERO: i64 = 0; fn f(x: i64{0..ZERO}) {}",
        "E_RANGE_EMPTY",
    );
    rejects("fn f(x: i64{0..10}) req x >= 10 {}", "E_REQ_UNSAT");
    rejects("fn f(hi: i64, x: u8{0..hi}) {}", "E_RANGE_BOUND");
    ok("fn f(hi: i64, x: u8{0..hi}) req hi >= 0 && hi <= 255 {}");
}

#[test]
fn range_writes_and_free_predicates() {
    ok("fn f() -> i64 { let i: i64{v >= 0} = 1; i = -1; ret i }");
    rejects("fn f() { let i: i64{0..10} = 10 }", "E_RANGE_WRITE");
    rejects("fn f() { let i: i64{0..10} = 1; i = -1 }", "E_RANGE_WRITE");
    rejects(
        "type Small = i64{0..10} fn f(x: Small) { x = 10 }",
        "E_RANGE_WRITE",
    );
    ok("type Small = i64{0..10} fn f(x: Small{v > 0}) { x = 0 }");
    rejects(
        "type Small = i64{0..10} fn f(x: Small{v > 0}) { x = 10 }",
        "E_RANGE_WRITE",
    );
    rejects(
        "type Small = i64{0..10} fn f(x: Small{v > 0}) {} fn g() { f(0) }",
        "E_PRECOND_FAIL",
    );
    rejects(
        "fn f(inout n: i64{0..10}, b: bool) { if b { n = 10; ret } }",
        "E_RANGE_WRITE",
    );
    rejects(
        "fn f(b: bool) -> i64{0..10} { if b { ret 10 } ret 1 }",
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn range_frozen_and_hygienic() {
    ok("fn f(v: i64, x: i64{0..v}) -> i64{0..v} { v = 0; ret x } fn g() -> i64{0..4} { ret f(4, 3) }");
    rejects(
        "fn f(v: i64, x: i64{0..v}) {} fn g() { f(4, 4) }",
        "E_PRECOND_FAIL",
    );
    ok("fn f() -> i64{0..5} { let v = 5; let x: i64{0..v} = 3; v = 1; x = 4; ret x }");
    rejects(
        "fn f() { let n = 5; let x: i64{0..n} = 3; n = 8; x = 6 }",
        "E_RANGE_WRITE",
    );
    rejects("fn g(inout n: i64) -> i64 ens ret == 1 { n = 4; ret 1 } fn f() { let n = 3; let x: i64{0..n} = g(n) }","E_RANGE_WRITE");
    ok("fn f(inout n: i64, x: i64{0..n}) -> i64{0..n} { n = 0; ret x } fn g() -> i64{0..4} { let n = 4; ret f(n, 3) }");
    ok("fn read(view xs: Slice<i64>, i: i64{0..xs.len}) -> i64 { ret xs[i] }");
    rejects(
        "fn read(view xs: Slice<i64>, i: i64{0..xs.len}) -> i64 { xs = []; ret xs[i] }",
        "E_VIEW_MUTATE",
    );
    rejects(
        "fn read(xs: Slice<i64>, i: i64{0..xs.len}) -> i64 { xs = []; ret xs[i] }",
        "E_SLICE_BOUNDS",
    );
}

#[test]
fn range_writebacks() {
    rejects(
        r#"extern "C" fn edit(inout x: i64{0..5}); fn f() eff { ffi } { let i: i64{0..5} = 1; edit(i) }"#,
        "E_RANGE_WRITE",
    );
    ok("fn edit(inout n: i64, inout i: i64{0..n}) { n = 1 } fn f() -> i64{0..4} { let n = 4; let i: i64{0..4} = 3; edit(n, i); ret i }");
    rejects(
        "fn set(inout x: i64) { x = 9 } fn f() { let i: i64{0..5} = 1; set(i) }",
        "E_RANGE_WRITE",
    );
    ok("fn set(inout x: i64) ens x == 2 { x = 2 } fn f() { let i: i64{0..5} = 1; set(i) }");
    ok("fn set(inout x: i64{0..4}) { x = 3 } fn f() -> i64{0..5} { let i: i64{0..5} = 1; set(i); ret i }");
    rejects(
        "fn set(inout x: i64{0..9}) { x = 3 } fn f() { let i: i64{0..5} = 1; set(i) }",
        "E_RANGE_WRITE",
    );
    let src = "fn change(inout n: i64) -> i64 ens n == 0 && ret == 2 { n = 0; ret 2 } fn take(inout n: i64, i: i64{0..n}) {} fn f() { let n = 5; take(n, change(n)) }";
    rejects(src, "E_ALIAS_CONFLICT");
    rejects(
        &src.replace("take(n, change(n))", "let i = change(n); take(n, i)"),
        "E_PRECOND_FAIL",
    );
}

#[test]
fn range_branch_loop_and_match() {
    ok("fn f(b: bool, i: i64{0..10}) -> i64{0..10} eff { diverge } { while b { if i == 9 { break } i = i + 1 } ret i }");
    rejects(
        "fn f(b: bool, i: i64{0..10}) eff { diverge } { while b { i = i + 1 } }",
        "E_RANGE_WRITE",
    );
    ok("fn f(b: bool) -> i64{0..=5} { let i: i64{0..=5} = match b { true => 1, false => 2 }; if b { i = 0 } while i < 5 dec 5 - i { i = i + 1 } ret i }");
    rejects(
        "fn f(b: bool) { let i: i64{0..5} = match b { true => 1, false => 5 } }",
        "E_RANGE_WRITE",
    );
    rejects(
        "fn f(b: bool) { let i: i64{0..5} = match b { true => 1, false => 3 }; i = 5 }",
        "E_RANGE_WRITE",
    );
    rejects(
        "fn f() { let i: i64{0..5} = 0; while i < 5 dec 5 - i { i = i + 1 } }",
        "E_RANGE_WRITE",
    );
}

#[test]
fn range_interface_variance_and_c_entries() {
    ok("pub iface I { fn read(view self, x: i64{1..7}) -> i64{0..10}; } impl I for i64 { fn read(view self, y: i64{0..10}) -> i64{1..4} { ret 3 } }");
    rejects("pub iface I { fn read(view self, x: i64{0..10}); } impl I for i64 { fn read(view self, y: i64{1..7}) {} }","E_IFACE_LISKOV_REQ");
    rejects("pub iface I { fn read(view self) -> i64{0..7}; } impl I for i64 { fn read(view self) -> i64{0..9} { ret 3 } }","E_IFACE_LISKOV_ENS");
    rejects("pub iface I { fn set(view self, inout x: i64{0..7}); } impl I for i64 { fn set(view self, inout y: i64{0..9}) { y = 0 } }","E_IFACE_LISKOV_ENS");
    rejects("extern \"C\" fn f(x: i64{0..4}) {}", "E_FFI_CONTRACT");
}

#[test]
fn range_models_shadowing_and_sequenced_calls() {
    rejects(
        "type Positive = i64{v > 0} fn f(v: i64) { let v = 5; let i: Positive{0..v} = 0 }",
        "E_REFINEMENT_FAIL",
    );
    rejects(
        "type Positive = i64{v > 0} fn f(v: i64) { let v = 5; let i: Positive{0..v} = 1; i = 5 }",
        "E_RANGE_WRITE",
    );
    let model = "opaque struct Buf { cap: i64 } model room: i64 = cap ";
    ok(&format!("{model}fn get(view b: Buf, x: i64{{0..b.room}}) -> i64{{0..b.room}} {{ ret x }} fn f() -> i64{{0..3}} {{ let b = Buf {{ cap: 3 }}; ret get(b, 2) }}"));
    rejects(&format!("{model}fn get(view b: Buf, x: i64{{0..b.room}}) {{}} fn f() {{ let b = Buf {{ cap: 3 }}; get(b, 3) }}"), "E_PRECOND_FAIL");
    ok("fn f(v: i64, x: i64{0..v}) -> i64{0..v} { let v: i64{0..v} = x; ret v }");
    rejects(
        "fn f(v: i64) req v == 4 { let v: i64{0..v} = 3; v = 4 }",
        "E_RANGE_WRITE",
    );
    rejects(
        "fn f() { let n = 2; let i: i64{0..n} = match n { 2 => { n = 4; 1 }, _ => 0 } }",
        "E_RANGE_WRITE",
    );
    ok("fn next(inout n: i64) -> i64 req n == 0 ens n == 1 && ret == 0 { n = 1; ret 0 } fn g(x: i64{0..1}) {} fn f() -> i64{1..=1} { let n = 0; g(next(n)); ret n }");
    ok("fn change(inout n: i64) -> i64 ens n == 0 && ret == 2 { n = 0; ret 2 } fn take(n: i64, i: i64{0..n}) {} fn f() { let n = 5; let initial = n; take(initial, change(n)) }");
    rejects(
        "pub iface I { fn bad(view self, n: i64, x: i64{0..n}) req n <= 0; }",
        "E_REQ_UNSAT",
    );
    ok("pub iface I { fn read(view self, v: i64, x: i64{0..v}) -> i64{0..v}; } impl I for i64 { fn read(view self, n: i64, i: i64{0..n}) -> i64{0..n} { ret i } }");
}

#[test]
fn loop_rank_is_bounded_at_entry_and_strict_on_each_edge() {
    let stride = |rank: &str, step: &str| {
        format!("fn f(n: i64) req n >= 0 && n <= 100 {{ let i = 0; while i < n inv i >= 0 dec {rank} {{ {step} }} }}")
    };
    ok(&stride("n - i", "i += 2"));
    ok(&stride("n - i", "i += 2; continue"));
    rejects(&stride("-1 - i", "i += 2"), "E_LOOP_DEC_NEG");
    rejects(&stride("n - i", "i += 0"), "E_LOOP_NO_PROGRESS");
    rejects(&stride("n - i", "continue"), "E_LOOP_NO_PROGRESS");
    rejects(
        "fn f(b: bool) { let i = -1; while match b { true => { i = -2; continue; } false => i > 0 } dec i { i -= 1; } }",
        "E_LOOP_DEC_NEG",
    );
    let reverse = |step: &str| {
        format!(
            "fn reverse(inout a: [i64; 8]) {{
            let i = 0; let j = 7;
            while i < j inv 0 <= i && j < 8 dec j - i {{
                let t = a[i]; a[i] = a[j]; a[j] = t; {step}
            }}
        }}"
        )
    };
    ok(&reverse("i += 1; j -= 1;"));
    rejects(&reverse("i += 1; j += 1;"), "E_LOOP_NO_PROGRESS");
}

#[test]
fn continue_proves_every_back_edge_independently() {
    let run = |branch: &str| {
        format!("fn f(b: bool) {{ let i = 5; let x = 0; while i > 0 inv x == 0 && i <= 5 dec i {{ if b {{ {branch}; continue }} i = i - 1 }} }}")
    };
    ok(&run("i = i - 1"));
    rejects(&run("i = i"), "E_LOOP_NO_PROGRESS");
    ok(&run("i = i - 2"));
    rejects(&run("i = i + 1"), "E_LOOP_NO_PROGRESS");
    rejects(&run("x = 1; i = i - 1"), "E_LOOP_INV_PRESERVE");
    rejects("fn f(b: bool) { let i = 4; while i > 0 inv i <= 4 dec i { match b { true => { continue } false => { i = i - 1; continue } } } }", "E_LOOP_NO_PROGRESS");
    ok("fn f() { let i = 3; while i > 0 inv i <= 3 dec i { let j = 2; while j > 0 inv j <= 2 dec j { j = j - 1; continue } i = i - 1; continue } }");
}

#[test]
fn field_ranges_are_assumed_on_reads_and_checked_on_every_write() {
    let with = |body: &str| format!("struct S {{ x: i64{{0..5}} }} struct Wrap {{ s: S }} {body}");
    ok(&with("fn f(w: Wrap) -> i64{0..5} { ret w.s.x }"));
    ok(&with(
        "fn edit(inout x: i64) ens x == 3 { x = 3 } fn f(inout w: Wrap) { edit(w.s.x) }",
    ));
    rejects(&with("fn f() -> S { ret S { x: 5 } }"), "E_RANGE_WRITE");
    rejects(&with("fn f(inout w: Wrap) { w.s.x = -1 }"), "E_RANGE_WRITE");
    rejects(
        &with("fn edit(inout x: i64) { x = 8 } fn f(inout w: Wrap) { edit(w.s.x) }"),
        "E_RANGE_WRITE",
    );
    rejects(
        "struct S { x: i64{0..3} = 4 } fn f() -> S { ret S {} }",
        "E_RANGE_WRITE",
    );
    rejects(
        "struct S { x: i64{0..missing} } fn f(missing: i64, s: S) {}",
        "E_RANGE_BOUND",
    );
}

#[test]
fn indexed_field_stores_check_leaf_types_ranges_and_bounds() {
    let with = |body: &str| format!("struct S {{ x: i64{{0..5}} }} struct Wrap {{ s: S }} {body}");
    ok(&with(
        "fn f(inout a: [Wrap; 2]) -> i64{0..5} { a[0].s.x = 2; ret a[1].s.x }",
    ));
    ok(&with(
        "fn f(a: Slice<Wrap>) eff { mem } req a.len > 0 { a[0].s.x = 1 }",
    ));
    rejects(
        &with("fn edit(inout x: i64) { x = 5 } fn f(inout a: [Wrap; 2]) { edit(a[0].s.x) }"),
        "E_RANGE_WRITE",
    );
    ok(&with(
        "fn edit(inout x: i64) ens x == 2 { x = 2 } fn f(inout a: [Wrap; 2]) { edit(a[0].s.x) }",
    ));
    rejects(
        &with("fn zap(inout a: [Wrap; 2]) -> i64 ens ret == 2 { a[0].s.x = 1; ret 2 } fn f(inout a: [Wrap; 2]) { a[0].s.x = zap(a) }"),
        "E_ALIAS_CONFLICT",
    );
    rejects(
        &with("fn f(inout a: [Wrap; 2]) { a[2].s.x = 2 }"),
        "E_BOUNDS_UNPROVEN",
    );
    rejects(
        &with("fn f(inout a: [Wrap; 2]) { a[0].s.x = 6 }"),
        "E_RANGE_WRITE",
    );
    rejects(
        &with("fn f(inout a: [Wrap; 2]) { a[0].s.x = true }"),
        "E_TYPE_MISMATCH",
    );
    rejects(
        &with("fn f(view a: [Wrap; 2]) { a[0].s.x = 2 }"),
        "E_VIEW_MUTATE",
    );
    rejects(
        &with("fn f(a: Slice<Wrap>) eff { mem } { a[0].s.x = 2 }"),
        "E_SLICE_BOUNDS",
    );
}

#[test]
fn float_byte_is_pure_and_printing_requires_io() {
    ok("fn f(x: f32, i: i64) -> i64 ens ret >= -1 && ret <= 127 { ret fmt.float_byte(x, i) }");
    ok("fn f(x: f64) eff { io } { io.println(x); io.print(1.5); io.print(-0.0) }");
    rejects("fn f(x: f64) { io.print(x) }", "E_EFFECT_DENIED");
    rejects("fn f() { fmt.float_byte(1, 0) }", "E_TYPE_MISMATCH");
    rejects("fn f(x: f32) { fmt.float_byte(x, x) }", "E_TYPE_MISMATCH");
    rejects("fn f(x: f64) { fmt.float_byte(x) }", "E_ARITY_MISMATCH");
    rejects(
        "fn f(x: f32) eff { io } { io.println(x, x) }",
        "E_ARITY_MISMATCH",
    );
    rejects(
        "fn f(x: f32) eff { io } { io.print_i64(x) }",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn tuple_and_multi_payload_binding_types_are_checked() {
    ok("fn f() -> i64 { let p = (1, true); let (a, b) = p; if b { ret a } ret p.0 }");
    ok("enum E { Pair(i64, bool), None } fn f(e: E) -> i64 { match e { E::Pair(a, b) => { if b { ret a } ret 0 } E::None => { ret 0 } } }");
    let mut bad =
        parse("enum E { Pair(i64, bool) } fn f(e: E) { match e { E::Pair(a, b) => {} } }");
    bad.enums[0].variants[0].payload = Some(Type::I64);
    assert!(diags(&bad).iter().any(|d| d.code == "E_TYPE_MISMATCH"));
    rejects(
        "enum E { Pair(i64, bool) } fn f() -> E { ret E::Pair(1, 2) }",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn tuple_cleanup_effects_and_partial_moves_survive_specialization() {
    let source = buf("fn f() { let pair = (make(), make()) }");
    rejects(&source, "E_EFFECT_DENIED");
    let concrete = word_mono::monomorphize_program(&parse(&source)).unwrap();
    assert!(diags(&concrete).iter().any(|d| d.code == "E_EFFECT_DENIED"));
    let source = buf("enum M { Pair(Buf, Buf) } fn f(e: M) -> Buf eff { mem } { match e { M::Pair(a, b) => { ret a } } }");
    let concrete = word_mono::monomorphize_program(&parse(&source)).unwrap();
    let diagnostics = diags(&concrete);
    assert!(diagnostics.is_empty(), "{diagnostics:#?}");
    for (source, expected) in [
        (
            "fn f(own pair: (Buf, Buf)) -> Buf eff { mem } { ret pair.0 }",
            "E_PARTIAL_MOVE",
        ),
        (
            "fn f(own pair: (Buf, Buf)) eff { mem } { let (a, b) = pair; peek(pair.0) }",
            "E_USE_AFTER_MOVE",
        ),
        (
            "fn f(view pair: (Buf, Buf)) -> (Buf, Buf) { ret pair }",
            "E_STACK_ESCAPE",
        ),
    ] {
        let concrete = word_mono::monomorphize_program(&parse(&buf(source))).unwrap();
        let diagnostics = diags(&concrete);
        assert!(
            diagnostics.iter().any(|d| d.code == expected),
            "{source}: {diagnostics:#?}"
        );
    }
}

#[test]
fn continue_rejects_leaks_and_proves_progress_inside_value_arms() {
    rejects("resource Handle [Live] fn f(b: bool) eff { diverge } { while b { let h: Handle@Live = new Handle@Live; continue } }", "E_RESOURCE_LEAK");
    rejects("fn f(b: bool) { let i = 3; while i > 0 inv i <= 3 dec i { let n = match b { true => { continue } false => 1 }; i = i - n } }", "E_LOOP_NO_PROGRESS");
    rejects(&buf("fn f() eff { mem } { let p = mem.alloc(8); let i = 0; while i < 2 { let b = Buf { ptr: p }; i = i + 1; continue } }"), "E_USE_AFTER_FREE");
}

#[test]
fn nested_range_reads_survive_havoc_but_never_justify_unproved_writebacks() {
    ok("struct S { x: i64{0..5} } fn touch(inout s: S) { s.x = 1 } fn f(inout s: S) -> i64{0..5} { touch(s); ret s.x }");
    rejects("struct S { x: i64{0..5} } fn set(inout x: i64{0..9}) { x = 7 } fn f(inout s: S) { set(s.x) }", "E_RANGE_WRITE");
    rejects(
        "struct S { x: i64{0..5} } fn invalid(inout a: [S; 2]) { a[0].missing = 1 }",
        "E_UNKNOWN_FIELD",
    );
}

#[test]
fn phase_b_nested_writes_check_each_index_and_range() {
    let prefix = "struct Cell { n: i64{0..4} } struct Row { cells: [Cell; 3] }";
    ok(&format!(
        "{prefix} fn f(inout rows: [Row; 2]) {{ rows[1].cells[2].n = 3 }}"
    ));
    for target in ["rows[2].cells[1]", "rows[0].cells[3]"] {
        rejects(
            &format!("{prefix} fn f(inout rows: [Row; 2]) {{ {target}.n = 3 }}"),
            "E_BOUNDS_UNPROVEN",
        );
    }
    rejects(
        &format!("{prefix} fn f(inout rows: [Row; 2]) {{ rows[0].cells[1].n = 4 }}"),
        "E_RANGE_WRITE",
    );
    rejects(
        &format!("{prefix} fn f(view rows: [Row; 2]) {{ rows[0].cells[1].n = 3 }}"),
        "E_VIEW_MUTATE",
    );
}

#[test]
fn phase_b_wide_literals_and_const_table() {
    ok("const TABLE: [u64; 2] = [0, 18446744073709551615] fn f() -> i64 ens ret == -1 { ret bits_u64_to_i64(TABLE[1]) }");
    ok("fn f() -> u64 { ret 18446744073709551615 }");
    ok("fn f(x: i64) -> i64 ens ret == x { ret bits_u64_to_i64(bits_i64_to_u64(x)) }");
    rejects("const TABLE: [u8; 1] = [256] fn f() {}", "E_TYPE_MISMATCH");
    rejects(
        "fn f(x: i64) -> i64 { ret bits_u64_to_i64(x) }",
        "E_TYPE_MISMATCH",
    );
    let invalid = tokenize("fn f() -> i64 { ret 18446744073709551615 }").expect("tokenize");
    assert!(Parser::new(invalid).parse_program().is_err());
    rejects(
        "const LUT: [i64; 2] = [4, 9] fn f() { LUT[0] = 1 }",
        "E_VIEW_MUTATE",
    );
}

#[test]
fn phase_b_lexer_loans_and_parameter_projections() {
    let prefix =
        "struct Lexer { input: view Slice<u8>, pos: i64 } fn advance(inout l: Lexer) { l.pos = 1 }";
    ok(&format!("{prefix} fn f(view s: Slice<u8>) -> i64 {{ let l = Lexer {{ input: s, pos: 0 }}; advance(l); ret l.pos }}"));
    rejects(&format!("{prefix} fn f(view s: Slice<u8>) -> Lexer {{ let l = Lexer {{ input: s, pos: 0 }}; ret l }}"),"E_STACK_ESCAPE");
    rejects(
        &format!("{prefix} fn f(inout l: Lexer) {{ l.input = slice.from_str(\"x\") }}"),
        "E_VIEW_MUTATE",
    );
    ok("struct P { n: i64 } fn f(view p: P) -> view i64 { let view x = p.n; ret x }");
    rejects(
        "struct P { n: i64 } fn f() -> view i64 { let p = P { n: 0 }; let view x = p.n; ret x }",
        "E_STACK_ESCAPE",
    );
    rejects("struct P { n: i64 } fn proj(inout p: P) -> inout i64 { ret p.n } fn f() -> i64 ens ret == 0 { let p = P { n: 0 }; if true { let inout x = proj(p); x = 7; } ret p.n }","E_POSTCOND_FAIL");
    ok("fn f() { let a = 3; if true { let inout x = a; x = 8; } }");
}

#[test]
fn projected_match_payloads_follow_their_owner() {
    let driver = |body: &str| {
        buf(&format!(
            "enum Choice {{ Item(Buf), None }}
        struct Holder {{ value: Choice, n: i64 }}
        fn edit(inout b: Buf) {{ b.ptr = 1 }}
        fn take(b: Buf) eff {{ mem }} {{}}
        {body}"
        ))
    };
    ok(&driver(
        "fn read(view h: Holder) -> i64 {
        let a = match h.value { Choice::Item(b) => peek(b), Choice::None => 0 }
        match h.value { Choice::Item(b) => { ret b.ptr } Choice::None => { ret a } }
    }",
    ));
    ok(&driver(
        "fn read(h: Holder) -> i64 eff { mem } {
        match h.value { Choice::Item(b) => { take(b) } Choice::None => {} }
        ret h.n
    }",
    ));
    for (body, code) in [
        ("take(b)", "E_STACK_ESCAPE"),
        ("let x = b", "E_STACK_ESCAPE"),
        ("edit(b)", "E_VIEW_MUTATE"),
        ("b.ptr = 1", "E_VIEW_MUTATE"),
    ] {
        rejects(
            &driver(&format!(
                "fn bad(view h: Holder) eff {{ mem }} {{
            match h.value {{ Choice::Item(b) => {{ {body} }} Choice::None => {{}} }}
        }}"
            )),
            code,
        );
    }
    rejects(
        &driver(
            "fn bad(view h: Holder) -> Buf {
        ret match h.value { Choice::Item(b) => b, Choice::None => make() }
    }",
        ),
        "E_STACK_ESCAPE",
    );
    rejects(
        &driver(
            "fn bad(h: Holder) eff { mem } {
        match h.value { Choice::Item(b) => {} Choice::None => {} }
        match h.value { _ => {} }
    }",
        ),
        "E_USE_AFTER_MOVE",
    );
}

#[test]
fn returning_an_owned_field_releases_only_its_siblings() {
    let program = buf("struct Pair { first: Buf, second: Buf }
        fn select(own pair: Pair) -> Buf eff { mem } { ret pair.first; }
        fn use_pair() -> i64 eff { mem } {
            let pair = Pair { first: Buf { ptr: mem.alloc(8) }, second: Buf { ptr: mem.alloc(8) } };
            let old = pair.second.ptr;
            let kept = select(pair);
            ret peek(kept);
        }");
    ok(&program);
    rejects(
        &program.replace("peek(kept)", "mem.load_i64(old, 0)"),
        "E_USE_AFTER_FREE",
    );
    rejects(
        &program
            .replace("pair.second.ptr", "pair.first.ptr")
            .replace("ret peek(kept);", "mem.free(old, 8); ret 0;"),
        "E_USE_AFTER_FREE",
    );
}
