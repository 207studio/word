use word_ast::ast::Program;
use word_c_abi::c_header;
use word_ir::*;
use word_ir_interp::{interpret_entry, interpret_entry_with_hosts, HostRegistry, InterpVal};
use word_ir_lower::{lower_program, LowerOptions};
use word_ir_opt::optimize_module;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse")
}

fn lower(src: &str) -> Result<IrModule, String> {
    lower_program(&parse(src), LowerOptions::default())
}

fn run_with(src: &str, hosts: &HostRegistry) -> (IrModule, InterpVal, String) {
    let mut module = lower(src).expect("lower");
    verify_module(&module)
        .unwrap_or_else(|e| panic!("pre-opt verify: {:?}\n{}", e, format_module(&module)));
    let before = interpret_entry_with_hosts(&module, hosts)
        .unwrap_or_else(|e| panic!("interp: {}\n{}", e, format_module(&module)));
    optimize_module(&mut module);
    verify_module(&module)
        .unwrap_or_else(|e| panic!("post-opt verify: {:?}\n{}", e, format_module(&module)));
    let after = interpret_entry_with_hosts(&module, hosts)
        .unwrap_or_else(|e| panic!("interp opt: {}\n{}", e, format_module(&module)));
    assert_eq!(before.ret, after.ret, "{}", format_module(&module));
    assert_eq!(before.stdout, after.stdout, "{}", format_module(&module));
    let out = String::from_utf8(after.stdout).expect("utf8");
    (module, after.ret, out)
}

fn run(src: &str) -> (i64, Vec<i64>) {
    let (_, ret, out) = run_with(src, &HostRegistry::new());
    let InterpVal::Scalar(v) = ret else {
        panic!("non-scalar result {:?}", ret)
    };
    (v, out.lines().map(|l| l.parse().expect("number")).collect())
}

fn ret(src: &str) -> i64 {
    run(src).0
}

fn main_i64(body: &str) -> i64 {
    ret(&format!("fn main() -> i64 {{ {} }}", body))
}

fn lower_err(src: &str) -> String {
    match lower(src) {
        Ok(m) => panic!("expected lowering to fail:\n{}", format_module(&m)),
        Err(e) => e,
    }
}

const TRACED: &str = r#"
    struct T { id: i64 }
    drop T(self) eff { io } { io.println(self.id); }
    fn mk(id: i64) -> T { ret T { id: id }; }
"#;

fn traced(rest: &str) -> (i64, Vec<i64>) {
    run(&format!("{}\n{}", TRACED, rest))
}

#[test]
fn scope_exit_drops_are_lifo() {
    let (_, t) = traced(
        "fn main() -> i64 eff { io } { let a = mk(1); let b = mk(2); let c = mk(3); ret 0; }",
    );
    assert_eq!(t, [3, 2, 1]);
}

#[test]
fn nested_block_drops_before_outer_code() {
    let (_, t) = traced(
        "fn main() -> i64 eff { io } { let a = mk(1); if true { let b = mk(2); } io.println(9); ret 0; }",
    );
    assert_eq!(t, [2, 9, 1]);
}

#[test]
fn return_value_is_evaluated_before_drops() {
    let (r, t) = traced(
        r#"fn peek(view t: T) -> i64 eff { io } { io.println(100 + t.id); ret t.id; }
           fn main() -> i64 eff { io } { let a = mk(5); ret peek(a); }"#,
    );
    assert_eq!((r, t), (5, vec![105, 5]));
}

#[test]
fn field_of_dropped_value_is_read_first() {
    let (r, t) = traced("fn main() -> i64 eff { io } { let a = mk(7); ret a.id; }");
    assert_eq!((r, t), (7, vec![7]));
}

#[test]
fn moved_value_is_dropped_only_by_callee() {
    let (_, t) = traced(
        r#"fn take(x: T) eff { io } { io.println(50); }
           fn main() -> i64 eff { io } { let a = mk(1); take(a); io.println(60); ret 0; }"#,
    );
    assert_eq!(t, [50, 1, 60]);
}

#[test]
fn view_argument_is_not_dropped_by_callee() {
    let (_, t) = traced(
        r#"fn look(view x: T) eff { io } { io.println(50); }
           fn main() -> i64 eff { io } { let a = mk(1); look(a); io.println(60); ret 0; }"#,
    );
    assert_eq!(t, [50, 60, 1]);
}

#[test]
fn own_params_drop_after_locals_in_reverse_order() {
    let (_, t) = traced(
        r#"fn f(x: T, y: T) eff { io } { let z = mk(3); }
           fn main() -> i64 eff { io } { f(mk(1), mk(2)); ret 0; }"#,
    );
    assert_eq!(t, [3, 2, 1]);
}

#[test]
fn returned_values_are_never_dropped_by_the_producer() {
    let (_, t) = traced(
        r#"fn pass(x: T) -> T { ret x; }
           fn main() -> i64 eff { io } { let a = mk(1); let b = pass(a); io.println(9); ret 0; }"#,
    );
    assert_eq!(t, [9, 1]);
}

#[test]
fn conditional_move_uses_a_drop_flag() {
    let src = r#"
        fn take(x: T) eff { io } { io.println(50); }
        fn f(c: bool) eff { io } { let a = mk(1); if c { take(a); } io.println(9); }
        fn main() -> i64 eff { io } { f(true); f(false); ret 0; }
    "#;
    let (_, t) = traced(src);
    assert_eq!(t, [50, 1, 9, 9, 1]);
}

#[test]
fn overwrite_drops_old_value_after_evaluating_rhs() {
    let (_, t) = traced(
        r#"fn noisy(id: i64) -> T eff { io } { io.println(70); ret T { id: id }; }
           fn main() -> i64 eff { io } { let a = mk(1); a = noisy(2); io.println(9); ret 0; }"#,
    );
    assert_eq!(t, [70, 1, 9, 2]);
}

#[test]
fn overwrite_after_move_does_not_drop_twice() {
    let (_, t) = traced(
        r#"fn take(x: T) eff { io } { }
           fn main() -> i64 eff { io } { let a = mk(1); take(a); a = mk(2); io.println(9); ret 0; }"#,
    );
    assert_eq!(t, [1, 9, 2]);
}

#[test]
fn self_reassignment_through_a_call() {
    let (_, t) = traced(
        r#"fn pass(x: T) -> T { ret x; }
           fn main() -> i64 eff { io } { let a = mk(1); a = pass(a); io.println(9); ret 0; }"#,
    );
    assert_eq!(t, [9, 1]);
}

#[test]
fn loop_body_locals_drop_every_iteration_and_on_break() {
    let (_, t) = traced(
        r#"fn main() -> i64 eff { io } {
               let keep = mk(100);
               let i: i64 = 0;
               while i < 5 {
                   let a = mk(i);
                   if i == 2 { break; }
                   i = i + 1;
               }
               io.println(9);
               ret 0;
           }"#,
    );
    assert_eq!(t, [0, 1, 2, 9, 100]);
}

#[test]
fn early_return_drops_all_live_scopes_innermost_first() {
    let (r, t) = traced(
        r#"fn f() -> i64 eff { io } {
               let a = mk(1);
               let i: i64 = 0;
               while i < 3 { let b = mk(2); if true { let c = mk(3); ret 4; } i = i + 1; }
               ret 0;
           }
           fn main() -> i64 eff { io } { ret f(); }"#,
    );
    assert_eq!((r, t), (4, vec![3, 2, 1]));
}

#[test]
fn discarded_temporaries_drop_immediately() {
    let (_, t) = traced(
        "fn main() -> i64 eff { io } { let a = mk(1); mk(2); io.println(9); T { id: 3 }; io.println(8); ret 0; }",
    );
    assert_eq!(t, [2, 9, 3, 8, 1]);
}

#[test]
fn drop_body_runs_before_fields_drop_in_declaration_order() {
    let (_, t) = traced(
        r#"struct Pair { a: T, b: T, n: i64 }
           drop Pair(self) eff { io } { io.println(self.n); }
           fn main() -> i64 eff { io } { let p = Pair { a: mk(1), b: mk(2), n: 40 }; ret 0; }"#,
    );
    assert_eq!(t, [40, 1, 2]);
}

#[test]
fn glue_only_struct_drops_fields_and_assignment_drops_old_field() {
    let (_, t) = traced(
        r#"struct Wrap { inner: T, n: i64 }
           fn main() -> i64 eff { io } {
               let w = Wrap { inner: mk(1), n: 2 };
               w.inner = mk(3);
               io.println(9);
               ret 0;
           }"#,
    );
    assert_eq!(t, [1, 9, 3]);
}

#[test]
fn return_inside_drop_body_still_drops_fields() {
    let (_, t) = traced(
        r#"struct W { inner: T, n: i64 }
           drop W(self) eff { io } { if self.n > 0 { ret; } io.println(77); }
           fn main() -> i64 eff { io } { let w = W { inner: mk(1), n: 2 }; ret 0; }"#,
    );
    assert_eq!(t, [1]);
}

#[test]
fn enum_payload_drops_via_discriminant_switch() {
    let (_, t) = traced(
        r#"enum E { None, One(T), Num(i64) }
           fn main() -> i64 eff { io } {
               let a: E = E::One(mk(1));
               let b: E = E::Num(5);
               let c: E = E::None;
               ret 0;
           }"#,
    );
    assert_eq!(t, [1]);
}

#[test]
fn match_moves_droppable_enum_and_binding_owns_payload() {
    let (_, t) = traced(
        r#"enum E { One(T), Two(T), Nothing }
           fn take(x: T) eff { io } { io.println(50); }
           fn f(e: E) eff { io } {
               match e {
                   E::One(x) => { take(x); }
                   E::Two(y) => { io.println(60); }
                   E::Nothing => { io.println(70); }
               }
               io.println(9);
           }
           fn main() -> i64 eff { io } { f(E::One(mk(1))); f(E::Two(mk(2))); f(E::Nothing); ret 0; }"#,
    );
    assert_eq!(t, [50, 1, 9, 60, 2, 9, 70, 9]);
}

#[test]
fn unbound_payload_keeps_places_and_drops_temporaries() {
    let (_, t) = traced(
        r#"enum E { One(T), Two(T) }
           fn f(e: E) eff { io } {
               match e {
                   E::One => { io.println(40); }
                   _ => { io.println(41); }
               }
               io.println(9);
           }
           fn g() eff { io } {
               match E::Two(mk(3)) {
                   E::One => { io.println(40); }
                   _ => { io.println(42); }
               }
               io.println(9);
           }
           fn main() -> i64 eff { io } { f(E::One(mk(1))); f(E::Two(mk(2))); g(); ret 0; }"#,
    );
    assert_eq!(t, [40, 9, 1, 41, 9, 2, 42, 3, 9]);
}

#[test]
fn borrowed_match_does_not_drop() {
    let (_, t) = traced(
        r#"enum E { One(T), Nothing }
           fn f(view e: E) -> i64 { match e { E::One(x) => { ret x.id; } _ => { ret 0; } } }
           fn main() -> i64 eff { io } { let e: E = E::One(mk(3)); let n = f(e); io.println(n + 100); ret 0; }"#,
    );
    assert_eq!(t, [103, 3]);
}

#[test]
fn enum_with_drop_body_runs_it_at_arm_end() {
    let (_, t) = traced(
        r#"enum G { A(T), B(T) }
           drop G(self) eff { io } { io.println(30); }
           fn main() -> i64 eff { io } {
               let g: G = G::A(mk(1));
               match g { G::A(x) => { io.println(x.id + 10); } G::B(y) => { } }
               io.println(9);
               ret 0;
           }"#,
    );
    assert_eq!(t, [11, 30, 1, 9]);
}

#[test]
fn generic_struct_drop_is_instantiated_per_type() {
    let (r, t) = run(r#"
        struct Cell<A> { v: A, tag: i64 }
        drop Cell<A>(self) eff { io } { io.println(self.tag); }
        fn main() -> i64 eff { io } {
            let a = Cell<u32> { v: 7, tag: 1 };
            let b = Cell<f64> { v: 0.5, tag: 2 };
            ret 0;
        }
    "#);
    assert_eq!((r, t), (0, vec![2, 1]));
}

#[test]
fn generic_instances_compute_per_type() {
    let r = ret(r#"
        struct Pair<A, B> { a: A, b: B }
        fn first<A, B>(p: Pair<A, B>) -> A { ret p.a; }
        fn id<T>(x: T) -> T { ret x; }
        fn main() -> i64 {
            let p = Pair<u8, i32> { a: 200, b: -5 };
            let q = Pair<i64, u64> { a: 1000, b: 1 };
            let x: i64 = first::<u8, i32>(p);
            let y = first::<i64, u64>(q);
            let z = id::<f64>(2.5);
            ret x + y + (z as i64) + (p.b as i64);
        }
    "#);
    assert_eq!(r, 200 + 1000 + 2 - 5);
}

#[test]
fn scalar_inout_writes_the_real_place() {
    let r = ret(r#"
        struct P { x: i32, y: i32 }
        fn bump(inout n: i32) { n = n + 1; }
        fn main() -> i64 {
            let a: i32 = 10;
            let p = P { x: 1, y: 2 };
            let arr: [i32; 3] = [5, 6, 7];
            bump(a);
            bump(a);
            bump(p.y);
            bump(arr[2]);
            ret (a as i64) * 10000 + (p.x as i64) * 1000 + (p.y as i64) * 100 + (arr[2] as i64);
        }
    "#);
    assert_eq!(r, 121308);
}

#[test]
fn aggregate_copy_parameters_isolate_writes_and_inout_forwarding() {
    let r = ret(r#"
        struct Point { x: i64 }
        enum Value { None, Some(i64) }
        fn set(inout p: Point, inout v: Value) { p.x = 66; v = Value::None; }
        fn touch(a: [i64; 4], p: Point, v: Value) -> i64 {
            a[0] = 99;
            set(p, v);
            match v { Value::None => { ret a[0] + p.x; } _ => { ret 0; } }
        }
        fn main() -> i64 {
            let a: [i64; 4] = [11; 4];
            let p = Point { x: 31 };
            let v = Value::Some(7);
            if touch(a, p, v) != 165 { ret -1; }
            match v { Value::Some(n) => { ret a[0] + p.x + n; } _ => { ret -2; } }
        }
    "#);
    assert_eq!(r, 49);
}

#[test]
fn inout_of_aggregate_slice_and_forwarded_param() {
    let r = ret(r#"
        struct P { x: i64 }
        fn set(inout p: P) { p.x = 9; }
        fn inc(inout v: u8) { v = 3; }
        fn both(inout p: P, inout b: u8) { set(p); inc(b); }
        fn shrink(inout s: Slice<u8>) { s = slice.subslice(s, 1, 3); }
        fn main() -> i64 {
            let p = P { x: 1 };
            let b: u8 = 1;
            both(p, b);
            let s: Slice<u8> = "abcd";
            shrink(s);
            ret p.x * 1000 + b * 100 + slice.len(s) * 10 + slice.load_u8(s, 0);
        }
    "#);
    assert_eq!(r, 9 * 1000 + 300 + 20 + b'b' as i64);
}

#[test]
fn inout_droppable_assignment_drops_old_value() {
    let (_, t) = traced(
        r#"fn replace(inout x: T) eff { io } { x = mk(2); io.println(50); }
           fn main() -> i64 eff { io } { let a = mk(1); replace(a); io.println(9); ret 0; }"#,
    );
    assert_eq!(t, [1, 50, 9, 2]);
}

#[test]
fn every_integer_width_round_trips_through_memory() {
    let r = ret(r#"
        struct W { a: i8, b: i16, c: i32, d: u16, e: u32, f: u64, g: usize, h: u8 }
        fn main() -> i64 {
            let w = W { a: -1, b: -2, c: -3, d: 65535, e: 4294967295, f: 7, g: 8, h: 255 };
            let s: i64 = (w.a as i64) + (w.b as i64) + (w.c as i64);
            ret s + (w.d as i64) + (w.e as i64) + (w.f as i64) + (w.g as i64) + w.h;
        }
    "#);
    assert_eq!(r, -6 + 65535 + 4294967295 + 7 + 8 + 255);
}

#[test]
fn struct_layout_is_c_compatible() {
    let m = lower(
        "struct W { a: u8, b: u32, c: u16, d: f64, e: f32, f: i8 } fn main() -> i64 { ret 0; }",
    )
    .unwrap();
    let l = &m.layouts.structs["W"];
    let offs: Vec<i32> = l.fields.iter().map(|f| f.1).collect();
    assert_eq!(offs, [0, 4, 8, 16, 24, 28]);
    assert_eq!((l.size, l.align), (32, 8));
}

#[test]
fn narrow_arrays_use_natural_stride() {
    let r = ret(r#"
        fn sum(view s: Slice<i16>) -> i64 {
            let a: i16 = slice.get(s, 0);
            let b: i16 = slice.get(s, 9);
            ret (a as i64) + (b as i64);
        }
        fn main() -> i64 {
            let arr: [i16; 10] = [-4; 10];
            arr[9] = 100;
            ret sum(slice.from_array(arr, 0, 10));
        }
    "#);
    assert_eq!(r, 96);
}

#[test]
fn u64_compare_div_shift_and_saturation_are_unsigned() {
    let r = ret(r#"
        fn main() -> i64 {
            let a: u64 = 0;
            let big: u64 = wrapping_sub(a, 1);
            let two: u64 = 2;
            let half: u64 = big / two;
            let ok: i64 = 0;
            if big > two { ok = ok + 1; }
            if max(big, two) == big { ok = ok + 10; }
            if sat_sub(two, big) == 0 { ok = ok + 100; }
            if (big >> 63) == 1 { ok = ok + 1000; }
            if half % two == 1 { ok = ok + 10000; }
            ret ok;
        }
    "#);
    assert_eq!(r, 11111);
}

#[test]
fn wrapping_ops_renormalise_narrow_types() {
    let r = ret(r#"
        fn main() -> i64 {
            let a: u32 = 4294967295;
            let b: i8 = 127;
            let c: u16 = 0;
            let x = wrapping_add(a, 1);
            let y = wrapping_add(b, 1);
            let z = wrapping_sub(c, 1);
            ret (x as i64) * 1000000 + (z as i64) * 1000 + (y as i64);
        }
    "#);
    assert_eq!(r, 65535 * 1000 - 128);
}

#[test]
fn mixed_widths_widen_and_bytes_can_be_explicitly_widened() {
    let r = ret(r#"
        fn main() -> i64 {
            let a: u8 = 200;
            let b: u8 = 100;
            let c: u16 = 1000;
            let d: i32 = -5;
            let e: i16 = 3;
            let sum = (a as i64) + b;
            let wide = c + a;
            let s = d + e;
            ret sum * 1000000 + (wide as i64) * 100 + (s as i64);
        }
    "#);
    assert_eq!(r, 300 * 1000000 + 1200 * 100 - 2);
}

#[test]
fn incompatible_integer_mix_fails_closed() {
    let e = lower_err("fn main() -> i64 { let a: u64 = 1; let b: i64 = 2; let c = a + b; ret 0; }");
    assert!(e.contains("E_TYPE_MISMATCH"), "{e}");
}

#[test]
fn mixed_float_widths_fail_closed() {
    let e =
        lower_err("fn main() -> i64 { let a: f32 = 1.0; let b: f64 = 2.0; let c = a + b; ret 0; }");
    assert!(e.contains("E_TYPE_MISMATCH"), "{e}");
}

#[test]
fn float_arithmetic_and_nan_comparisons() {
    let r = main_i64(
        r#"let z: f64 = 0.0;
           let n: f64 = z / z;
           let h: f64 = 1.5;
           let q: f64 = (h + 2.25) * 2.0 - 0.5;
           let ok: i64 = 0;
           if q == 7.0 { ok = ok + 1; }
           if n != n { ok = ok + 10; }
           if !(n == n) { ok = ok + 100; }
           if !(n < 1.0) && !(n >= 1.0) { ok = ok + 1000; }
           if -q < z { ok = ok + 10000; }
           if (1.0 / z) > 1.0e300 { ok = ok + 100000; }
           ret ok;"#,
    );
    assert_eq!(r, 111111);
}

#[test]
fn f32_rounds_at_each_step() {
    let r = main_i64(
        r#"let a: f32 = 16777216.0;
           let b: f32 = a + 1.0;
           let wide: f64 = a;
           let ok: i64 = 0;
           if a == b { ok = ok + 1; }
           if wide + 1.0 != wide { ok = ok + 10; }
           if (0.1 as f32) as f64 != 0.1 { ok = ok + 100; }
           ret ok;"#,
    );
    assert_eq!(r, 111);
}

#[test]
fn casts_saturate_and_map_nan_to_zero() {
    let r = main_i64(
        r#"let z: f64 = 0.0;
           let nan: f64 = z / z;
           let big: f64 = 1.0e20;
           let neg: f64 = -1.0e20;
           let ok: i64 = 0;
           if (nan as i32) == 0 { ok = ok + 1; }
           if (big as u8) == 255 { ok = ok + 10; }
           if (neg as u32) == 0 { ok = ok + 100; }
           if (neg as i8) == -128 { ok = ok + 1000; }
           if (-3.9 as i64) == -3 { ok = ok + 10000; }
           if (true as i64) == 1 { ok = ok + 100000; }
           let m: u64 = wrapping_sub(0 as u64, 1);
           if (m as f64) > 1.8e19 { ok = ok + 1000000; }
           ret ok;"#,
    );
    assert_eq!(r, 1111111);
}

#[test]
fn integer_casts_re_extend() {
    let r = main_i64(
        "let a: i64 = -1; let b = a as u16; let c = b as i16; ret (b as i64) * 100 + (c as i64);",
    );
    assert_eq!(r, 6553499);
}

#[test]
fn typed_and_float_constants() {
    let r = ret(r#"
        const K: u64 = 10;
        const HALF: f32 = 0.25 + 0.25;
        const PI: f64 = 3.0 + 0.5;
        fn main() -> i64 {
            let a: u64 = K / 3;
            let b: f32 = HALF * 8.0;
            ret (a as i64) * 100 + (b as i64) * 10 + (PI as i64);
        }
    "#);
    assert_eq!(r, 343);
}

#[test]
fn optimizer_folds_floats_bit_exactly_and_keeps_signed_zero() {
    let mut m =
        lower("fn main() -> i64 { let a: f64 = 0.0; if 1.0 / (a * -1.0) < 0.0 { ret 1; } ret 0; }")
            .unwrap();
    optimize_module(&mut m);
    verify_module(&m).unwrap();
    assert_eq!(interpret_entry(&m).unwrap().ret, InterpVal::Scalar(1));
}

#[test]
fn optimizer_folds_casts() {
    let (m, ret, _) = run_with(
        "fn main() -> i64 { ret (300.7 as u8) as i64; }",
        &HostRegistry::new(),
    );
    assert_eq!(ret, InterpVal::Scalar(255));
    assert_eq!(
        m.functions[m.entry.unwrap().0 as usize].leaf_const_ret,
        Some(255)
    );
}

#[test]
fn builtin_externs_run_and_are_listed_sorted() {
    let (m, ret, _) = run_with(
        r#"extern "C" { fn sqrt(x: f64) -> f64; fn abs(x: i32) -> i32; fn pow(a: f64, b: f64) -> f64; fn labs(x: i64) -> i64; }
           fn main() -> i64 eff { ffi } {
               let a = sqrt(16.0);
               let b = abs(-3);
               let c = pow(2.0, 10.0);
               ret (a as i64) * 10000 + (b as i64) * 1000 + (c as i64);
           }"#,
        &HostRegistry::new(),
    );
    assert_eq!(ret, InterpVal::Scalar(44024));
    let names: Vec<&str> = m.externs.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(names, ["abs", "pow", "sqrt"]);
    assert!(format_module(&m).contains("extern_call @sqrt"));
}

#[test]
fn extern_calls_are_never_removed_or_merged() {
    let mut hosts = HostRegistry::new();
    hosts.register("tick", |ctx, args| {
        ctx.print(format!("{}\n", args[0]).as_bytes());
        Ok(args[0])
    });
    let (_, _, out) = run_with(
        r#"extern "C" fn tick(x: i64) -> i64;
           fn main() -> i64 eff { ffi } { tick(1); tick(1); let a = tick(2) * 0; ret a; }"#,
        &hosts,
    );
    assert_eq!(out, "1\n1\n2\n");
}

#[test]
fn extern_pointer_and_slice_arguments() {
    let mut hosts = HostRegistry::new();
    hosts.register("fill", |ctx, a| {
        ctx.write(a[0], &41i32.to_le_bytes())?;
        Ok(0)
    });
    hosts.register("total", |ctx, a| {
        Ok(ctx
            .read(a[0], a[1] as usize)?
            .iter()
            .map(|&b| b as i64)
            .sum())
    });
    hosts.register("flip", |ctx, a| {
        let b = ctx.read(a[0], 1)?[0];
        ctx.write(a[0], &[1 - b])?;
        Ok(0x100)
    });
    let (m, ret, _) = run_with(
        r#"extern "C" {
               fn fill(inout out: i32);
               fn total(view s: Slice<u8>) -> usize;
               fn flip(inout b: bool) -> bool;
           }
           fn main() -> i64 eff { ffi } {
               let n: i32 = 0;
               fill(n);
               let flag = false;
               let r = flip(flag);
               let ok: i64 = 0;
               if flag && !r { ok = 1; }
               ret (total("ab") as i64) * 1000 + (n as i64) * 10 + ok;
           }"#,
        &hosts,
    );
    assert_eq!(ret, InterpVal::Scalar(195 * 1000 + 411));
    let total = m.externs.iter().find(|e| e.name == "total").unwrap();
    assert_eq!(total.arg_tys, [IrType::Ptr, IrType::Usize]);
}

#[test]
fn unknown_extern_is_a_clear_interpreter_error() {
    let m =
        lower(r#"extern "C" fn nope(); fn main() -> i64 eff { ffi } { nope(); ret 0; }"#).unwrap();
    let e = interpret_entry(&m).unwrap_err();
    assert!(e.contains("nope"), "{e}");
}

#[test]
fn builtin_extern_with_wrong_prototype_is_rejected() {
    let m = lower(
        r#"extern "C" fn sqrt(x: i64) -> i64; fn main() -> i64 eff { ffi } { ret sqrt(4); }"#,
    )
    .unwrap();
    assert!(interpret_entry(&m).unwrap_err().contains("prototype"));
}

#[test]
fn ffi_by_value_aggregate_is_rejected() {
    let e = lower_err(
        r#"struct P { x: i64 }
           extern "C" fn f(p: P);
           fn main() -> i64 eff { ffi } { let p = P { x: 1 }; f(p); ret 0; }"#,
    );
    assert!(e.contains("E_FFI_TYPE"), "{e}");
    let e = lower_err(r#"pub extern "C" fn g(s: Slice<u8>) { } fn main() -> i64 { ret 0; }"#);
    assert!(e.contains("E_FFI_TYPE"), "{e}");
}

#[test]
fn exported_functions_are_roots_with_c_abi_params() {
    let m = lower(
        r#"extern "C" fn get(view a: i32, inout b: u16, view s: Slice<u8>, inout f: bool) -> i32 {
               b = b + 1;
               f = !f;
               ret a + 1;
           }
           fn main() -> i64 { ret 0; }"#,
    )
    .unwrap();
    verify_module(&m).unwrap();
    let f = &m.functions[m.fn_index["get"].0 as usize];
    assert!(f.is_extern_c);
    assert_eq!(f.export_name.as_deref(), Some("get"));
    assert!(matches!(
        f.params[0],
        IrParam::Scalar {
            ty: IrType::Ptr,
            ..
        }
    ));
    assert!(matches!(
        f.params[1],
        IrParam::Scalar {
            ty: IrType::Ptr,
            ..
        }
    ));
    assert!(matches!(f.params[2], IrParam::Slice { .. }));
    assert!(format_module(&m).contains("extern \"C\" fn @get"));
}

#[test]
fn internal_call_to_export_passes_view_scalars_by_address() {
    let r = ret(r#"
        extern "C" fn add(view a: i32, inout b: i32, inout f: bool) -> i32 { b = b + a; f = true; ret b; }
        fn main() -> i64 {
            let b: i32 = 1;
            let f = false;
            let r = add(40, b, f);
            if !f { ret 0; }
            ret (r as i64) * 100 + (b as i64);
        }
    "#);
    assert_eq!(r, 4141);
}

#[test]
fn moving_out_of_owners_and_borrows_fails_closed() {
    let prefix = "struct T { id: i64 } drop T(self) { } struct W { t: T } drop W(self) {}\n";
    let cases = [
        "fn take(t: T) { } fn main() -> i64 { let w = W { t: T { id: 1 } }; take(w.t); ret 0; }",
        "fn steal(view t: T) -> T { ret t; } fn main() -> i64 { ret 0; }",
        "fn main() -> i64 { let w = W { t: T { id: 1 } }; let t = w.t; ret 0; }",
    ];
    for case in cases {
        let src = format!("{}{}", prefix, case).replace(
            "fn main() -> i64 { ret 0; }",
            "fn main() -> i64 { let a = T { id: 1 }; let b = steal(a); ret 0; }",
        );
        let e = lower_err(&src);
        assert!(e.contains("E_PARTIAL_MOVE"), "{case}: {e}");
    }
}

#[test]
fn view_temporaries_drop_in_reverse_order_after_call() {
    let (_, trace) = traced(
        r#"fn look(view a: T, view b: T) -> i64 eff { io } {
            io.println(a.id +% b.id);
            ret 4;
        }
        fn main() -> i64 eff { io } {
            let result = look(mk(1), mk(2));
            io.println(result);
            ret 0;
        }"#,
    );
    assert_eq!(trace, [3, 2, 1, 4]);
}

#[test]
fn arrays_of_droppables_are_unsupported() {
    let e = lower_err(&format!(
        "{}fn main() -> i64 eff {{ io }} {{ let a: [T; 2] = [mk(1), mk(2)]; ret 0; }}",
        TRACED
    ));
    assert!(e.contains("E_UNSUPPORTED_DROP"), "{e}");
}

#[test]
fn unused_drop_glue_is_pruned() {
    let m = lower("struct T { id: i64 } drop T(self) { } fn main() -> i64 { ret 0; }").unwrap();
    assert_eq!(m.functions.len(), 1);
    assert!(!m.fn_index.contains_key("drop$T"));
}

#[test]
fn verifier_rejects_class_mixing_and_extern_mismatch() {
    let base = lower(
        r#"extern "C" fn sqrt(x: f64) -> f64;
           fn main() -> i64 eff { ffi } { let a = sqrt(4.0); ret (a + 1.0) as i64; }"#,
    )
    .unwrap();
    verify_module(&base).unwrap();

    let mut mixed = base.clone();
    for inst in mixed.functions[0]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.insts)
    {
        if let Inst::BinOp { op, .. } = inst {
            if *op == IrBinOp::FAdd {
                *op = IrBinOp::Add;
            }
        }
    }
    let errs = verify_module(&mixed).unwrap_err().join("\n");
    assert!(errs.contains("integer operator on a float"), "{errs}");

    let mut drifted = base.clone();
    drifted.externs[0].ret_ty = IrType::I32;
    let errs = verify_module(&drifted).unwrap_err().join("\n");
    assert!(errs.contains("signature differs"), "{errs}");

    let mut undeclared = base;
    undeclared.externs.clear();
    let errs = verify_module(&undeclared).unwrap_err().join("\n");
    assert!(errs.contains("is not declared"), "{errs}");
}

#[test]
fn canonical_cast_semantics() {
    assert_eq!(eval_cast(-1, IrType::I64, IrType::U32), 0xFFFF_FFFF);
    assert_eq!(eval_cast(200, IrType::I64, IrType::I8), -56);
    assert_eq!(
        eval_cast(f64::NAN.to_bits() as i64, IrType::F64, IrType::U64),
        0
    );
    assert_eq!(
        eval_cast(-1, IrType::U64, IrType::F64),
        (u64::MAX as f64).to_bits() as i64
    );
    assert_eq!(
        eval_cast(1.5f32.to_bits() as i64, IrType::F32, IrType::F64),
        1.5f64.to_bits() as i64
    );
}

const HEADER_SRC: &str = r#"
    pub struct Mix { a: u8, b: i32, c: f32, d: f64, e: usize, f: bool, g: [u16; 3] }
    pub struct Pair<A, B> { a: A, b: B }
    pub enum Ev { Num(u32), Flo(f32) }
    pub const LIMIT: u64 = 9;
    pub const NEG: i8 = -128;
    pub const RATIO: f32 = 1.5;
    pub const SCALE: f64 = 2.0;
    pub extern "C" fn w_all(a: i8, b: u16, c: u64, d: usize, e: f32, f: bool) -> f64 { ret 0.0; }
    extern "C" fn w_ptrs(view a: i32, inout int: u8, view s: Slice<u16>, inout t: Slice<u8>, view m: Mix, inout n: Mix) { }
    pub fn use_pair(view p: Pair<i64, u8>, inout k: i32) -> i16 { ret 0; }
    fn main() -> i64 { ret 0; }
"#;

#[test]
fn c_header_uses_c11_types_and_exported_prototypes() {
    let h = c_header::generate_c_header(&parse(HEADER_SRC), "t_h");
    for needle in [
        "double w_all(int8_t a, uint16_t b, uint64_t c, size_t d, float e, bool f);",
        "void w_ptrs(const int32_t* a, uint8_t* int_, const uint16_t* s, size_t s_len, word_slice_t* t, const Mix* m, Mix* n);",
        "int16_t use_pair(const Pair__i64__u8* p, int32_t* k);",
        "static const float RATIO = 1.5f;",
        "extern \"C\" {",
    ] {
        assert!(h.contains(needle), "missing {needle:?} in\n{h}");
    }
}

#[test]
fn c_header_compiles_as_c11() {
    use std::process::Command;
    if Command::new("cc").arg("--version").output().is_err() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("word_ir_hdr_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let header = c_header::generate_c_header(&parse(HEADER_SRC), "t_h");
    std::fs::write(dir.join("w.h"), &header).unwrap();
    std::fs::write(dir.join("w.c"), "#include \"w.h\"\n").unwrap();
    let out = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Werror", "-fsyntax-only"])
        .arg(dir.join("w.c"))
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stderr),
        header
    );
}

#[test]
fn inclusive_for_drops_every_iteration_including_the_last() {
    let (_, t) = traced(
        r#"fn main() -> i64 eff { io } {
               for i in 0..=2 { let a = mk(i); io.println(10 + i); }
               io.println(9);
               ret 0;
           }"#,
    );
    assert_eq!(t, [10, 0, 11, 1, 12, 2, 9]);
}

#[test]
fn for_loops_over_unsigned_and_narrow_bounds() {
    let r = ret(r#"
        fn a(n: usize) -> i64 { let s: i64 = 0; for i in 0..n { s = s + 1; } ret s; }
        fn b(n: u32) -> i64 { let s: i64 = 0; for i in 0..=n { if i == 2 { break; } s = s + 1; } ret s; }
        fn main() -> i64 { ret a(4) * 10 + b(9); }
    "#);
    assert_eq!(r, 42);
}

#[test]
fn continue_drops_only_exited_scopes_in_reverse_order() {
    let (_, trace) = traced(
        r#"fn main() -> i64 eff { io } {
            let keep = mk(100);
            let i = 0;
            while i < 3 {
                i = i + 1;
                let outer = mk(i);
                if i < 3 {
                    let inner = mk(10 + i);
                    continue;
                }
                io.println(50);
            }
            io.println(60);
            ret 0;
        }"#,
    );
    assert_eq!(trace, [11, 1, 12, 2, 50, 3, 60, 100]);
}

#[test]
fn tuple_unpack_transfers_each_field_once() {
    let (ret, trace) = traced(
        r#"fn pair() -> (T, i64, T) eff { io } {
            io.println(80);
            ret (mk(1), 40, mk(2));
        }
        fn take(x: T) -> i64 eff { io } { ret x.id; }
        fn main() -> i64 eff { io } {
            let p = pair();
            let (a, n, b) = p;
            let id = take(a);
            io.println(90);
            ret n + id + b.id;
        }"#,
    );
    assert_eq!(ret, 43);
    assert_eq!(trace, [80, 1, 90, 2]);
}

#[test]
fn multi_payload_match_borrows_then_moves() {
    let (ret, trace) = traced(
        r#"enum E { Many(T, T), None }
        fn peek(view e: E) -> i64 {
            match e { E::Many(a, b) => { ret a.id + b.id; } E::None => { ret 0; } }
        }
        fn first(e: E) -> T eff { io } {
            match e { E::Many(a, b) => { ret a; } E::None => { ret mk(0); } }
        }
        fn main() -> i64 eff { io } {
            let e = E::Many(mk(20), mk(22));
            io.println(peek(e));
            let t = first(e);
            io.println(99);
            ret t.id;
        }"#,
    );
    assert_eq!(ret, 20);
    assert_eq!(trace, [42, 22, 99, 20]);
}

#[test]
fn indexed_nested_fields_use_container_stride_and_leaf_width() {
    let v = ret(r#"struct Point { x: i32, y: i32 }
        struct Row { tag: u8, p: Point, z: i64 }
        fn edit(inout rows: Slice<Row>) {
            rows[0].p.y = 6;
            rows[0].tag = 2;
        }
        fn main() -> i64 {
            let rows: [Row; 3] = [Row { tag: 1, p: Point { x: 3, y: 4 }, z: 5 }; 3];
            rows[1].p.x = 7;
            rows[2].p = rows[1].p;
            let s = slice.from_array(rows, 1, 2);
            edit(s);
            ret (rows[0].p.x as i64) * 100000 + (rows[1].tag as i64) * 10000
                + (rows[1].p.x as i64) * 1000 + (rows[1].p.y as i64) * 100
                + rows[1].z * 10 + (rows[2].p.y as i64);
        }"#);
    assert_eq!(v, 327654);
}

#[test]
fn float_text_is_shared_by_print_and_byte_lookup() {
    let (_, ret, out) = run_with(
        r#"fn report(x: f64) eff { io } {
            let buf: [u8; 32] = [0; 32];
            let i = 0;
            while i < 32 {
                let c = fmt.float_byte(x, i);
                if c == -1 { break; }
                buf[i] = c as u8;
                i = i + 1;
            }
            io.println(slice.from_array(buf, 0, i));
        }
        fn main() -> i64 eff { io } {
            let x: f32 = 0.1;
            io.print(1.5);
            io.println(-2.25);
            io.println(x);
            io.println(0.0);
            io.println(-0.0);
            io.println(1.0 / 0.0);
            io.println(-1.0 / 0.0);
            io.println(0.0 / 0.0);
            io.println(0.0001);
            io.println(1.0e-5);
            io.println(1.7976931348623157e308);
            io.println(5.0e-324);
            report(-2.25);
            report(-0.0);
            ret fmt.float_byte(x, -1) + fmt.float_byte(x, 3) + fmt.float_byte(x, 2);
        }"#,
        &HostRegistry::new(),
    );
    assert_eq!(ret, InterpVal::Scalar(47));
    assert_eq!(out, "1.5-2.25\n0.1\n0.0\n-0.0\ninf\n-inf\nNaN\n0.0001\n1e-5\n1.7976931348623157e308\n5e-324\n-2.25\n-0.0\n");
}

#[test]
fn tuple_unpack_preserves_byte_width() {
    assert_eq!(main_i64("let t: (u8, i32, f32) = (250, 7, 1.5); let (x,y,z) = t; x = x +% 10; ret x + (y as i64) + (z as i64);"), 12);
}

#[test]
fn tuple_unpack_requires_all_fields_and_an_owned_source_for_moves() {
    let mut p = parse("fn main() -> i64 { let (a,b) = (1,2); ret a + b; }");
    p.functions[0].body.swap(1, 2);
    let e = lower_program(&p, LowerOptions::default()).unwrap_err();
    assert!(e.contains("E_PARTIAL_MOVE"), "{e}");
    for tail in [
        "fn main() -> i64 eff { io } { let t = (mk(1), mk(2)); let x = t.0; ret x.id; }",
        "enum E { V(T,T) } fn read(view e: E) -> T { match e { E::V(x,y) => { ret x; } } } fn main() -> i64 eff { io } { let e = E::V(mk(1),mk(2)); let x = read(e); ret x.id; }",
    ] {
        let e = lower_err(&format!("{TRACED}\n{tail}"));
        assert!(e.contains("E_PARTIAL_MOVE"), "{e}");
    }
}

#[test]
fn tuple_match_drop_glue_and_ignored_fields_run_once() {
    let (_, trace) = traced(
        r#"enum E { V(T, T) }
        drop E(self) eff { io } {
            match self { E::V(x,y) => { io.println(x.id + y.id); } }
        }
        fn main() -> i64 eff { io } {
            let (_, t) = (mk(1), mk(2));
            let e = E::V(mk(3), mk(4));
            io.println(t.id + 10);
            ret 0;
        }"#,
    );
    assert_eq!(trace, [12, 7, 3, 4, 2, 1]);
}

#[test]
fn finite_float_text_round_trips_through_exponent_boundaries() {
    let mut module = lower(
        "pub fn double(x: f64) eff { io } { io.print(x); }
         pub fn single(x: f32) eff { io } { io.print(x); }",
    )
    .unwrap();
    optimize_module(&mut module);
    verify_module(&module).unwrap();
    let show = |name, bits| {
        let output = word_ir_interp::interpret_fn(&module, name, &[bits])
            .unwrap()
            .stdout;
        assert!(output.len() <= 32 && output.is_ascii());
        String::from_utf8(output).unwrap()
    };
    for x in [
        f64::from_bits(1),
        f64::MIN_POSITIVE.next_down(),
        f64::MIN_POSITIVE,
        f64::MIN_POSITIVE.next_up(),
        -1.0e-308,
        1.0e-4_f64.next_down(),
        0.1,
        0.3,
        1.0_f64.next_down(),
        1.0_f64.next_up(),
        9_007_199_254_740_991.0,
        1.0e16,
        -1.0e100,
        f64::MAX.next_down(),
        f64::MIN,
    ] {
        let text = show("double", x.to_bits() as i64);
        assert_eq!(
            text.parse::<f64>().unwrap().to_bits(),
            x.to_bits(),
            "{x:?}: {text}"
        );
    }
    for x in [
        f32::from_bits(1),
        f32::MIN_POSITIVE.next_down(),
        f32::MIN_POSITIVE,
        f32::MIN_POSITIVE.next_up(),
        -1.0e-14,
        0.1,
        1.0_f32.next_up(),
        16_777_216.0,
        f32::MAX.next_down(),
        f32::MIN,
    ] {
        let text = show("single", i64::from(x.to_bits()));
        assert_eq!(
            text.parse::<f32>().unwrap().to_bits(),
            x.to_bits(),
            "{x:?}: {text}"
        );
    }
}

#[test]
fn inout_payload_replacement_drops_each_owner_once() {
    let (result, drops) = traced(
        "enum E { Pair(T, T), Empty }
         fn edit(inout e: E) eff { io } {
             match inout e {
                 E::Pair(a, b) => { a = mk(3); b.id = 4; }
                 E::Empty => {}
             }
         }
         fn main() -> i64 eff { io } {
             let e = E::Pair(mk(1), mk(2));
             edit(e);
             io.println(9);
             ret 0;
         }",
    );
    assert_eq!(result, 0);
    assert_eq!(drops, [1, 9, 3, 4]);
}

#[test]
fn field_drop_flags_follow_control_flow_and_nested_replacements() {
    let (_, t) = traced(
        r#"
        struct Pair { a: T, b: T }
        struct W { p: Pair, c: T }
        fn pair(a: i64, b: i64) -> Pair { ret Pair { a: mk(a), b: mk(b) } }
        fn take(x: T) eff { io } {}
        fn run(c: bool, early: bool) -> T eff { io } {
            let w = W { p: pair(1, 2), c: mk(3) };
            if c { take(w.p.a); }
            if early { ret w.p.b; }
            w.p.a = mk(4);
            let b = w.p.b;
            w.p = pair(5, 6);
            w = W { p: pair(7, 8), c: b };
            ret w.p.a;
        }
        fn main() -> i64 eff { io } {
            take(run(true, true));
            take(run(false, true));
            take(run(true, false));
            take(run(false, false));
            ret 0;
        }
    "#,
    );
    assert_eq!(
        t,
        [1, 3, 2, 1, 3, 2, 1, 4, 5, 6, 3, 8, 2, 7, 1, 4, 5, 6, 3, 8, 2, 7]
    );
}

#[test]
fn field_moves_in_loops_and_temporary_receivers_drop_each_value_once() {
    let (_, t) = traced(
        r#"
        struct Pair { a: T, b: T }
        fn pair() -> Pair { io.println(0); ret Pair { a: mk(1), b: mk(2) }; }
        fn take(own t: T) eff { io } {}
        fn main() -> i64 eff { io } {
            let p = pair();
            let i = 0;
            while i < 2 {
                let b = p.b;
                i = i + 1;
                p.b = mk(2 + i);
                if i == 1 { continue; }
            }
            take(pair().b);
            let a = pair().a;
            p.a = p.a;
            ret a.id;
        }
    "#,
    );
    assert_eq!(t, [0, 2, 3, 0, 1, 2, 0, 2, 1, 1, 4]);
}

#[test]
fn view_owned_and_inout_field_matches_have_distinct_drop_behavior() {
    let (r, t) = traced(
        r#"
        enum M { Some(T), Empty }
        struct W { m: M, other: T }
        fn read(view w: W) -> i64 {
            match w.m { M::Some(x) => { ret x.id; } M::Empty => { ret 0; } }
        }
        fn main() -> i64 eff { io } {
            let w = W { m: M::Some(mk(1)), other: mk(2) };
            let first = read(w);
            match inout w.m { M::Some(x) => { x = mk(3); } M::Empty => {} }
            let second = read(w);
            match w.m { M::Some(x) => { io.println(4); } M::Empty => {} }
            ret first + second;
        }
    "#,
    );
    assert_eq!((r, t), (4, vec![1, 4, 3, 2]));
}

#[test]
fn lowering_rejects_reuse_of_a_moved_field_or_parent() {
    for reuse in ["let second = w.a;", "let second = w;", "let id = w.a.id;"] {
        let error = lower_err(&format!(
            "{TRACED} struct W {{ a: T, b: T }}
            fn main() -> i64 eff {{ io }} {{
                let w = W {{ a: mk(1), b: mk(2) }};
                let first = w.a;
                {reuse}
                ret 0;
            }}"
        ));
        assert!(error.contains("E_USE_AFTER_MOVE"), "{error}");
    }
}
