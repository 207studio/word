use std::cell::Cell;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::Program;
use word_ir_interp::{
    interpret_entry_with_hosts, interpret_fn_with_hosts, HostRegistry, InterpVal,
};
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::ir::IrModule;
use crate::macho64::ApplePlatform;
use crate::wasm::CodegenWasm;
use crate::x64::CodegenX64;
use crate::{
    compile_to_baremetal_bytes, compile_to_elf_arm64_bytes, compile_to_elf_bytes,
    compile_to_elf_object_bytes, compile_to_macho_arm64_bytes, compile_to_pe64_bytes,
    compile_to_wasm_bytes,
};

struct Group {
    name: &'static str,
    src: &'static str,
    probes: &'static [(&'static str, i64)],
}

const TRACE_DECLS: &str = r#"
    extern "C" fn trace_rec(x: i64) eff { ffi };
    extern "C" fn trace_take() -> i64 eff { ffi };
"#;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
const TRACE_C: &str = r#"
static long long acc;
void trace_rec(long long x) { acc = acc * 100 + x; }
long long trace_take(void) { long long r = acc; acc = 0; return r; }
"#;

macro_rules! wrapping_probe {
    ($ty:literal, $high:literal, $low:literal, $product:literal) => {
        concat!(
            concat!("fn check_", $ty, "(hi: ", $ty, ", lo: ", $ty, ") -> i64 {"),
            concat!("let one: ", $ty, " = 1;"),
            concat!("let two: ", $ty, " = 2;"),
            "if ((hi +% one) as i64) != (lo as i64) { ret 1; }",
            "if ((lo -% one) as i64) != (hi as i64) { ret 2; }",
            concat!("if ((hi *% two) as i64) != ", $product, " { ret 3; }"),
            "if (wrapping_add(hi, one) as i64) != (lo as i64) { ret 4; }",
            "if (wrapping_sub(lo, one) as i64) != (hi as i64) { ret 5; }",
            concat!(
                "if (wrapping_mul(hi, two) as i64) != ",
                $product,
                " { ret 6; }"
            ),
            "ret 0; }\n",
            concat!("pub fn wrap_", $ty, "() -> i64 { ret check_", $ty, "("),
            concat!($high, ", ", $low, "); }\n"),
        )
    };
}

macro_rules! direct_wrapping_probe {
    ($ty:literal, $x:literal, $sum:literal, $difference:literal, $product:literal) => {
        concat!(
            "pub fn direct_",
            $ty,
            "() -> i64 {",
            "let x: ",
            $ty,
            " = ",
            $x,
            ";",
            "let y: ",
            $ty,
            " = 10;",
            "if x +% y != ",
            $sum,
            " { ret 1; }",
            "if y -% x != ",
            $difference,
            " { ret 2; }",
            "if x *% y != ",
            $product,
            " { ret 3; }",
            "ret 0; }\n",
        )
    };
}

const WRAPPING: Group = Group {
    name: "wrapping_widths",
    src: concat!(
        direct_wrapping_probe!("u8", 250, 4, 16, 196),
        direct_wrapping_probe!("i8", 122, -124, -112, -60),
        direct_wrapping_probe!("u16", 65530, 4, 16, 65476),
        direct_wrapping_probe!("i16", 32762, -32764, -32752, -60),
        direct_wrapping_probe!("u32", 4294967290, 4, 16, 4294967236),
        direct_wrapping_probe!("i32", 2147483642, -2147483644, -2147483632, -60),
        direct_wrapping_probe!("u64", "((-6) as u64)", 4, 16, "((-60) as u64)"),
        direct_wrapping_probe!(
            "i64",
            9223372036854775802,
            -9223372036854775804,
            -9223372036854775792,
            -60
        ),
        wrapping_probe!("u8", 255, 0, 254),
        wrapping_probe!("i8", 127, -128, -2),
        wrapping_probe!("u16", 65535, 0, 65534),
        wrapping_probe!("i16", 32767, -32768, -2),
        wrapping_probe!("u32", 4294967295, 0, 4294967294),
        wrapping_probe!("i32", 2147483647, -2147483648, -2),
    ),
    probes: &[
        ("direct_u8", 0),
        ("direct_i8", 0),
        ("direct_u16", 0),
        ("direct_i16", 0),
        ("direct_u32", 0),
        ("direct_i32", 0),
        ("direct_u64", 0),
        ("direct_i64", 0),
        ("wrap_u8", 0),
        ("wrap_i8", 0),
        ("wrap_u16", 0),
        ("wrap_i16", 0),
        ("wrap_u32", 0),
        ("wrap_i32", 0),
    ],
};

#[test]
fn wrapping_x64_executables() {
    let mut src = library_source(&WRAPPING);
    src.push_str("fn main() -> i64 {");
    for (name, _) in WRAPPING.probes {
        src.push_str(&format!("if {name}() != 0 {{ ret 1; }}"));
    }
    src.push_str("ret 0; }");
    let program = parse(&src);
    let elf = compile_to_elf_bytes(&program).unwrap();
    let pe = compile_to_pe64_bytes(&program).unwrap();
    assert_elf(&elf, ET_LOADABLE, 62, WRAPPING.name);
    assert_pe64(&pe, WRAPPING.name);
    #[cfg(all(
        target_arch = "x86_64",
        any(target_os = "linux", target_os = "windows")
    ))]
    {
        let dir = TempDir::new();
        let exe = dir.0.join("wrap.exe");
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::write(&exe, elf).unwrap();
            fs::set_permissions(&exe, fs::Permissions::from_mode(0o700)).unwrap();
        }
        #[cfg(target_os = "windows")]
        fs::write(&exe, pe).unwrap();
        assert!(Command::new(exe).status().unwrap().success());
    }
}

const GROUPS: &[Group] = &[
    WRAPPING,
    Group {
        name: "float_bytes",
        src: r#"
            fn decimal(x: f64, idx: i64) -> i64 { ret fmt.float_byte(x, idx); }
            pub fn decimal_digit() -> i64 {
                let x: f32 = -2.25;
                ret fmt.float_byte(x, 4) * 100 + decimal(1.5, 1);
            }
            pub fn decimal_edges() -> i64 {
                ret decimal(-0.0, 0) * 10000 + decimal(5.0e-324, 5) * 100
                    + decimal(1.7976931348623157e308, 21);
            }
            pub fn decimal_end() -> i64 {
                ret decimal(1.5, -1) + decimal(1.5, 3);
            }
        "#,
        probes: &[
            ("decimal_digit", 5346),
            ("decimal_edges", 455256),
            ("decimal_end", -2),
        ],
    },
    Group {
        name: "tuple_indexed_projection",
        src: r#"
            enum Event { Pair(i64, i64), None }
            struct Item { tag: u8, pair: (i64, i64) }
            fn read(e: Event) -> i64 {
                match e { Event::Pair(x, y) => { ret x + y; } Event::None => { ret 0; } }
            }
            pub fn project() -> i64 {
                let a: [Item; 2] = [Item { tag: 1, pair: (2, 3) }; 2];
                let s = slice.from_array(a, 1, 1);
                let i = 0;
                while i < 3 {
                    i = i + 1;
                    if i < 3 { continue; }
                    s[0].pair.1 = 40;
                }
                let (x,y) = a[1].pair;
                ret read(Event::Pair(x,y));
            }
        "#,
        probes: &[("project", 42)],
    },
    Group {
        name: "parallel_loop_arguments",
        src: r#"
            fn mix(x: i64, y: f64, depth: i64) -> i64 {
                if depth == 0 { ret x + (y as i64); }
                ret mix(x + 1, y + 1.0, depth - 1);
            }
            pub fn rotate_across_call() -> i64 {
                let a = 1; let b = 2; let c = 3; let d = 4;
                let e = 5; let f = 6; let g = 7; let h = 8;
                let j = 9; let k = 10; let l = 11;
                let y0 = 0.5; let y1 = 1.5; let y2 = 2.5;
                let y3 = 3.5; let y4 = 4.5; let y5 = 5.5;
                let y6 = 6.5; let y7 = 7.5; let y8 = 8.5;
                let i = 0;
                while i < 23 {
                    let x = a;
                    let y = y0;
                    a = b; b = c; c = d; d = e; e = f;
                    f = g; g = h; h = j; j = k; k = l;
                    l = mix(x, y, 2);
                    y0 = y1; y1 = y2; y2 = y3; y3 = y4;
                    y4 = y5; y5 = y6; y6 = y7; y7 = y8; y8 = y + 0.5;
                    i = i + 1;
                }
                let ints = a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h + 9*j + 10*k + 11*l;
                let floats = y0 + 2.0*y1 + 3.0*y2 + 4.0*y3 + 5.0*y4 + 6.0*y5 + 7.0*y6 + 8.0*y7 + 9.0*y8;
                ret ints * 10000 + ((floats * 2.0) as i64);
            }
        "#,
        probes: &[("rotate_across_call", 15_880_470)],
    },
    Group {
        name: "int_widths",
        src: r#"
            fn id_i8(x: i8) -> i8 { ret x; }
            fn id_i16(x: i16) -> i16 { ret x; }
            fn id_i32(x: i32) -> i32 { ret x; }
            fn id_u16(x: u16) -> u16 { ret x; }
            fn id_u32(x: u32) -> u32 { ret x; }
            fn id_u8(x: u8) -> u8 { ret x; }
            pub fn signed_min() -> i64 {
                let a: i8 = id_i8(-128);
                let b: i16 = id_i16(-32768);
                let c: i32 = id_i32(-2147483648);
                ret (a as i64) + (b as i64) * 1000 + (c as i64) * 100000000;
            }
            pub fn unsigned_max() -> i64 {
                let a: u8 = id_u8(255);
                let b: u16 = id_u16(65535);
                let c: u32 = id_u32(4294967295);
                ret (a as i64) + (b as i64) * 1000 + (c as i64) * 100000000;
            }
            pub fn narrow_arith() -> i64 {
                let a: i16 = id_i16(-300);
                let b: i16 = id_i16(7);
                let q: i16 = a / b;
                let r: i16 = a % b;
                let s: i16 = a >> 2;
                let c: u32 = id_u32(3000000000);
                let h: u32 = c >> 4;
                ret (q as i64) * 1000000000000 + (r as i64) * 1000000000 + (s as i64) * 1000000 + (h as i64);
            }
            pub fn widen_mixed() -> i64 {
                let a: i32 = id_i32(-5);
                let b: i64 = 100;
                let c: u32 = id_u32(4000000000);
                let d: i64 = a + b;
                let e: i64 = c + b;
                ret d * 10000000000 + e;
            }
        "#,
        probes: &[
            ("signed_min", -128 - 32768 * 1000 - 2147483648 * 100000000),
            ("unsigned_max", 255 + 65535 * 1000 + 4294967295 * 100000000),
            (
                "narrow_arith",
                -42 * 1000000000000 - 6 * 1000000000 - 75 * 1000000 + 187500000,
            ),
            ("widen_mixed", 95 * 10000000000 + 4000000100),
        ],
    },
    Group {
        name: "unsigned_near_2_63",
        src: r#"
            fn big(x: u64) -> u64 { ret x; }
            fn us(x: usize) -> usize { ret x; }
            pub fn udiv() -> i64 {
                let a: u64 = big(9223372036854775807);
                let b: u64 = a + big(11);
                let q: u64 = b / big(10);
                let r: u64 = b % big(10);
                ret (q as i64) * 5 + (r as i64);
            }
            pub fn ucmp() -> i64 {
                let a: u64 = big(9223372036854775807);
                let b: u64 = a + big(1);
                let n: i64 = 0;
                if b > a { n = n + 1; }
                if a < b { n = n + 10; }
                if b >= big(1) { n = n + 100; }
                if big(1) <= b { n = n + 1000; }
                if b == a { n = n + 10000; }
                if b != a { n = n + 100000; }
                ret n;
            }
            pub fn ushift() -> i64 {
                let a: u64 = big(9223372036854775807) + big(9223372036854775807);
                let s: u64 = a >> 60;
                let z: usize = us(9223372036854775807) + us(5);
                let h: usize = z / us(1000000000000);
                ret (s as i64) * 100000000 + (h as i64);
            }
        "#,
        probes: &[
            ("udiv", 922337203685477581 * 5 + 8),
            ("ucmp", 101111),
            ("ushift", 15 * 100000000 + 9223372),
        ],
    },
    Group {
        name: "casts_saturation_nan",
        src: r#"
            fn f(x: f64) -> f64 { ret x; }
            fn g(x: f32) -> f32 { ret x; }
            pub fn nan_to_int() -> i64 {
                let n: f64 = f(0.0) / f(0.0);
                ret (n as i64) + ((n as i32) as i64) + ((n as u64) as i64) + ((n as u8) as i64) + 7;
            }
            pub fn sat_signed() -> i64 {
                let hi: i8 = f(1000.0) as i8;
                let lo: i8 = f(-1000.0) as i8;
                let h32: i32 = f(1.0e20) as i32;
                let l16: i16 = g(-1.0e20) as i16;
                ret (hi as i64) * 1000000000000000 + (lo as i64) * 1000000000000 + (h32 as i64) * 100000 + (l16 as i64);
            }
            pub fn sat_unsigned() -> i64 {
                let neg: u32 = f(-5.5) as u32;
                let hi: u16 = f(1.0e9) as u16;
                let top: u64 = f(1.0e30) as u64;
                ret (neg as i64) * 1000000 + (hi as i64) * 100 + ((top >> 60) as i64);
            }
            pub fn sat_i64() -> i64 {
                let a: i64 = f(1.0e30) as i64;
                let b: i64 = f(-1.0e30) as i64;
                ret a + b;
            }
            pub fn trunc_toward_zero() -> i64 {
                ret (f(-3.9) as i64) * 100 + (f(3.9) as i64);
            }
            pub fn int_to_float_rounds() -> i64 {
                let big: i64 = 9007199254740993;
                let d: f64 = big as f64;
                let small: i64 = 16777217;
                let s: f32 = small as f32;
                let u: u64 = 9223372036854775807;
                let v: u64 = u + u;
                let w: f64 = v as f64;
                ret ((d as i64) - 9007199254740992) * 1000000000 + (s as i64) * 10 + ((w / f(1.0e18)) as i64);
            }
            pub fn bool_and_demote() -> i64 {
                let t: bool = f(1.0) > f(0.0);
                let x: f32 = f(0.1) as f32;
                let y: f64 = x as f64;
                ret (t as i64) * 1000000000000 + ((y * f(1.0e10)) as i64);
            }
        "#,
        probes: &[
            ("nan_to_int", 7),
            (
                "sat_signed",
                127 * 1000000000000000 - 128 * 1000000000000 + 2147483647 * 100000 - 32768,
            ),
            ("sat_unsigned", 65535 * 100 + 15),
            ("sat_i64", -1),
            ("trunc_toward_zero", -297),
            ("int_to_float_rounds", 16777216 * 10 + 18),
            ("bool_and_demote", 1000000000000 + 1000000014),
        ],
    },
    Group {
        name: "float_math",
        src: r#"
            fn d(x: f64) -> f64 { ret x; }
            fn s(x: f32) -> f32 { ret x; }
            pub fn arith64() -> i64 {
                let a: f64 = d(10.5);
                let b: f64 = d(4.0);
                let r: f64 = (a + b) * (a - b) / b - -a;
                ret (r * 1000.0) as i64;
            }
            pub fn arith32() -> i64 {
                let a: f32 = s(1.0);
                let b: f32 = s(3.0);
                let q: f32 = a / b;
                let w: f64 = q as f64;
                ret (w * 1000000000.0) as i64;
            }
            pub fn compare_nan() -> i64 {
                let n: f64 = d(0.0) / d(0.0);
                let m: f32 = s(0.0) / s(0.0);
                let c: i64 = 0;
                if n == n { c = c + 1; }
                if n != n { c = c + 10; }
                if n < d(1.0) { c = c + 100; }
                if n >= d(1.0) { c = c + 1000; }
                if m != m { c = c + 10000; }
                if m <= s(1.0) { c = c + 100000; }
                ret c;
            }
            pub fn div_zero() -> i64 {
                let p: f64 = d(1.0) / d(0.0);
                let n: f64 = d(-1.0) / d(0.0);
                let c: i64 = 0;
                if p > d(1.0e300) { c = c + 1; }
                if n < d(-1.0e300) { c = c + 2; }
                ret c;
            }
            pub fn accumulate() -> i64 {
                let acc: f64 = 0.0;
                for i in 0..10 {
                    acc = acc + (i as f64) * 0.5;
                }
                ret (acc * 100.0) as i64;
            }
        "#,
        probes: &[
            ("arith64", 34062),
            ("arith32", 333333343),
            ("compare_nan", 10010),
            ("div_zero", 3),
            ("accumulate", 2250),
        ],
    },
    Group {
        name: "inout",
        src: r#"
            struct P { x: i64, y: i64 }
            struct Q { p: P, f: f64, n: u8 }
            fn inc(inout v: i64) { v = v + 1; }
            fn swap(inout a: i64, inout b: i64) { let t = a; a = b; b = t; }
            fn shift(inout p: P, d: i64) { p.x = p.x + d; p.y = p.y - d; }
            fn replace(inout p: P) { p = P { x: p.y, y: p.x }; }
            fn narrow(inout n: u8, inout f: f64) { n = 200; f = f * 2.0; }
            fn chain(inout v: i64) { inc(v); inc(v); }
            pub fn scalar() -> i64 {
                let n: i64 = 5;
                inc(n);
                chain(n);
                let a: i64 = 3;
                let b: i64 = 9;
                swap(a, b);
                ret n * 10000 + a * 100 + b;
            }
            pub fn structs() -> i64 {
                let q = Q { p: P { x: 1, y: 2 }, f: 1.25, n: 1 };
                shift(q.p, 10);
                replace(q.p);
                inc(q.p.x);
                narrow(q.n, q.f);
                ret q.p.x * 1000000 + q.p.y * 10000 + (q.n as i64) * 10 + ((q.f * 2.0) as i64);
            }
            pub fn elements() -> i64 {
                let a: [i64; 4] = [1, 2, 3, 4];
                let i: i64 = 2;
                inc(a[i]);
                inc(a[0]);
                chain(a[3]);
                ret a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3];
            }
        "#,
        probes: &[
            ("scalar", 8 * 10000 + 9 * 100 + 3),
            ("structs", -7 * 1000000 + 11 * 10000 + 2000 + 5),
            ("elements", 2246),
        ],
    },
    Group {
        name: "generics",
        src: r#"
            struct Pair<A, B> { a: A, b: B }
            struct Wrap<T> { v: T }
            enum Opt<T> { Some(T), None }
            struct Tag { id: i64 }
            drop Tag(self) { let x = self.id; }
            fn id<T>(x: T) -> T { ret x; }
            fn first<A, B>(view p: Pair<A, B>) -> A { ret p.a; }
            fn unwrap_or<T>(o: Opt<T>, d: T) -> T {
                let r = match o {
                    Opt::Some(v) => v,
                    Opt::None => d,
                };
                ret r;
            }
            pub fn pairs() -> i64 {
                let p: Pair<i64, u8> = Pair { a: 40, b: 2 };
                let q = Pair::<f64, i32> { a: 2.5, b: -3 };
                ret first(p) * 1000 + (p.b as i64) * 100 + ((first(q) * 2.0) as i64) + (q.b as i64);
            }
            pub fn nested() -> i64 {
                let w: Wrap<Wrap<Pair<i32, u16>>> = Wrap { v: Wrap { v: Pair { a: -7, b: 9 } } };
                ret (w.v.v.a as i64) * 100 + (id(w.v.v.b) as i64);
            }
            pub fn enums() -> i64 {
                let a: Opt<i64> = Opt::Some(id::<i64>(11));
                let b: Opt<i64> = Opt::None;
                let c: Opt<f32> = Opt::Some(1.5);
                let x: f32 = unwrap_or(c, 0.0);
                ret unwrap_or(a, 1) * 10000 + unwrap_or(b, 22) * 100 + (x * 4.0) as i64;
            }
            pub fn droppable_generic() -> i64 {
                let w: Wrap<Tag> = Wrap { v: Tag { id: 77 } };
                let o: Opt<Tag> = Opt::Some(Tag { id: 5 });
                let n: i64 = w.v.id;
                let m = match o {
                    Opt::Some(t) => t.id,
                    Opt::None => 0,
                };
                ret n * 100 + m;
            }
        "#,
        probes: &[
            ("pairs", 40 * 1000 + 200 + 5 - 3),
            ("nested", -691),
            ("enums", 11 * 10000 + 22 * 100 + 6),
            ("droppable_generic", 7705),
        ],
    },
    Group {
        name: "drop_order",
        src: r#"
            struct Tag { id: i64 }
            drop Tag(self) eff { ffi } { trace_rec(self.id); }
            struct Two { a: Tag, b: Tag, n: i64 }
            drop Two(self) eff { ffi } { trace_rec(self.n); }
            enum Slot { Full(Tag), Empty }
            fn scope() eff { ffi } {
                let a = Tag { id: 1 };
                let b = Tag { id: 2 };
                trace_rec(9);
            }
            fn early(c: bool) -> i64 eff { ffi } {
                let a = Tag { id: 3 };
                if c {
                    let b = Tag { id: 4 };
                    ret 0;
                }
                trace_rec(8);
                ret 0;
            }
            fn looped() eff { ffi } {
                for i in 0..5 {
                    let a = Tag { id: i + 10 };
                    if i == 3 { break; }
                }
            }
            fn eat(t: Tag) eff { ffi } { trace_rec(50); }
            fn cond(c: bool) eff { ffi } {
                let a = Tag { id: 6 };
                let z = Tag { id: 7 };
                if c { eat(a); }
                trace_rec(51);
            }
            fn overwrite() eff { ffi } {
                let a = Tag { id: 21 };
                a = Tag { id: 22 };
                trace_rec(52);
            }
            fn fields() eff { ffi } {
                let t = Two { a: Tag { id: 31 }, b: Tag { id: 32 }, n: 33 };
                t.a = Tag { id: 34 };
                trace_rec(53);
            }
            fn owned(x: Tag, y: Tag) eff { ffi } { trace_rec(54); }
            fn payload(full: bool) eff { ffi } {
                let s: Slot = Slot::Empty;
                if full { s = Slot::Full(Tag { id: 41 }); }
                trace_rec(55);
            }
            fn matched() eff { ffi } {
                let s: Slot = Slot::Full(Tag { id: 42 });
                match s {
                    Slot::Full(t) => { trace_rec(56); }
                    Slot::Empty => { trace_rec(57); }
                }
                trace_rec(58);
            }
            fn make(id: i64) -> Tag { ret Tag { id: id }; }
            fn returned() -> i64 eff { ffi } {
                let t = make(61);
                let u = Tag { id: 62 };
                ret t.id;
            }
            pub fn d_scope() -> i64 eff { ffi } { scope(); ret trace_take(); }
            pub fn d_early_taken() -> i64 eff { ffi } { let r = early(true); ret trace_take(); }
            pub fn d_early_fall() -> i64 eff { ffi } { let r = early(false); ret trace_take(); }
            pub fn d_loop() -> i64 eff { ffi } { looped(); ret trace_take(); }
            pub fn d_moved() -> i64 eff { ffi } { cond(true); ret trace_take(); }
            pub fn d_kept() -> i64 eff { ffi } { cond(false); ret trace_take(); }
            pub fn d_overwrite() -> i64 eff { ffi } { overwrite(); ret trace_take(); }
            pub fn d_fields() -> i64 eff { ffi } { fields(); ret trace_take(); }
            pub fn d_params() -> i64 eff { ffi } { owned(Tag { id: 71 }, Tag { id: 72 }); ret trace_take(); }
            pub fn d_payload_full() -> i64 eff { ffi } { payload(true); ret trace_take(); }
            pub fn d_payload_empty() -> i64 eff { ffi } { payload(false); ret trace_take(); }
            pub fn d_match() -> i64 eff { ffi } { matched(); ret trace_take(); }
            pub fn d_return() -> i64 eff { ffi } { let v = returned(); ret trace_take() * 1000 + v; }
        "#,
        probes: &[
            ("d_scope", 90201),
            ("d_early_taken", 403),
            ("d_early_fall", 803),
            ("d_loop", 10111213),
            ("d_moved", 50065107),
            ("d_kept", 510706),
            ("d_overwrite", 215222),
            ("d_fields", 3153333432),
            ("d_params", 547271),
            ("d_payload_full", 5541),
            ("d_payload_empty", 55),
            ("d_match", 564258),
            ("d_return", 6261 * 1000 + 61),
        ],
    },
    Group {
        name: "mem_raw",
        src: r#"
            struct Pair { a: i64, b: u8 }
            pub fn widths() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(128);
                mem.put::<i8>(p, 0, -5);
                mem.put::<u16>(p, 2, 65535);
                mem.put::<u32>(p, 4, 4000000000);
                mem.put::<i64>(p, 8, 1000000000000);
                let a = mem.copy::<i8>(p, 0);
                let b = mem.take::<u16>(p, 2);
                let c = mem.copy::<u32>(p, 4);
                let d = mem.copy::<i64>(p, 8);
                mem.free(p, 128);
                ret (a as i64) + (b as i64) + (c as i64) + d;
            }
            pub fn sizes() -> i64 {
                ret mem.size_of::<i64>() + mem.size_of::<u8>() * 100 + mem.size_of::<i32>() * 10000;
            }
            pub fn aggregate() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(128);
                mem.put::<Pair>(p, 32, Pair { a: 7, b: 3 });
                let q = mem.copy::<Pair>(p, 32);
                let live = mem.place::<Pair>(p, 32).a;
                mem.free(p, 128);
                ret q.a * 100 + (q.b as i64) * 10 + live;
            }
            pub fn overlap() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(16);
                let i: i64 = 0;
                while i < 5 {
                    mem.put::<u8>(p, i, (i + 1) as u8);
                    i = i + 1;
                }
                mem.move_bytes(p, 1, p, 0, 4);
                let s = mem.slice::<u8>(p, 0, 5);
                let n: i64 = 0;
                let j: i64 = 0;
                while j < 5 {
                    n = n * 10 + (s[j] as i64);
                    j = j + 1;
                }
                mem.free(p, 16);
                ret n;
            }
            pub fn resize() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(16);
                mem.store_i64(p, 0, 42);
                mem.store_i64(p, 8, 99);
                let q = mem.realloc(p, 16, 131081);
                let before = mem.load_i64(q, 8) + mem.load_i64(q, 131073);
                let r = mem.realloc(q, 131081, 8);
                let s = mem.realloc(r, 8, 16);
                let after = mem.load_i64(s, 0) + mem.load_i64(s, 8);
                mem.free(s, 16);
                ret before + after;
            }
            pub fn grow() -> i64 eff { mem, raw_mem } {
                let i: i64 = 0;
                let sum: i64 = 0;
                while i < 20 {
                    let p = mem.alloc(300000);
                    mem.put::<i64>(p, 299992, i);
                    sum = sum + mem.copy::<i64>(p, 299992);
                    mem.free(p, 300000);
                    i = i + 1;
                }
                ret sum;
            }
        "#,
        probes: &[
            ("widths", 1004000065530),
            ("sizes", 40108),
            ("aggregate", 737),
            ("overlap", 11234),
            ("resize", 141),
            ("grow", 190),
        ],
    },
    Group {
        name: "atomics",
        src: r#"
            pub fn sequence() -> i64 eff { mem, sync, raw_mem } {
                let p = mem.alloc(16);
                atomic.store(p, 8, 10);
                let a = atomic.fetch_add(p, 8, 5);
                let b = atomic.cas(p, 8, 15, 100);
                let c = atomic.cas(p, 8, 15, 7);
                let d = atomic.load(p, 8);
                mem.free(p, 16);
                ret a * 1000000000 + b * 1000000 + c * 1000 + d;
            }
            pub fn wraps() -> i64 eff { mem, sync, raw_mem } {
                let p = mem.alloc(8);
                atomic.store(p, 0, 9223372036854775807);
                let old = atomic.fetch_add(p, 0, 1);
                let now = atomic.load(p, 0);
                mem.free(p, 8);
                if now < 0 && old > 0 { ret 1; }
                ret 0;
            }
            pub fn mismatched_wait() -> i64 eff { mem, sync, raw_mem, diverge } {
                let p = mem.alloc(16);
                atomic.store(p, 8, 4294967297);
                sync.wait(p, 8, 2);
                sync.wake_one(p, 8);
                let after = atomic.load(p, 8);
                mem.free(p, 16);
                ret after;
            }
        "#,
        probes: &[
            ("sequence", 10015100100),
            ("wraps", 1),
            ("mismatched_wait", 4294967297),
        ],
    },
    Group {
        name: "projections",
        src: r#"
            struct Slot { v: i64, w: i64 }
            struct Two { a: Slot, b: Slot }
            fn slot_at(p: i64, i: i64) -> inout Slot eff { mem, raw_mem } {
                ret mem.place::<Slot>(p, i * mem.size_of::<Slot>());
            }
            fn second(view t: Two) -> view Slot { ret t.b; }
            fn bump(inout c: Slot, d: i64) { c.v = c.v + d; }
            fn read(view c: Slot) -> i64 { ret c.v * 10 + c.w; }
            pub fn through_memory() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(64);
                mem.put::<Slot>(p, 0, Slot { v: 1, w: 2 });
                mem.put::<Slot>(p, mem.size_of::<Slot>(), Slot { v: 3, w: 4 });
                bump(slot_at(p, 1), 5);
                let r = read(slot_at(p, 1)) * 10000 + slot_at(p, 1).v * 1000 + read(slot_at(p, 0));
                mem.free(p, 64);
                ret r;
            }
            pub fn of_param() -> i64 {
                let t = Two { a: Slot { v: 1, w: 2 }, b: Slot { v: 8, w: 9 } };
                ret read(second(t)) * 100 + second(t).w;
            }
        "#,
        probes: &[("through_memory", 848012), ("of_param", 8909)],
    },
    Group {
        name: "threads",
        src: r#"
            struct Job { a: i64, b: i64 }
            fn square(x: i64) -> i64 { ret x * x; }
            fn digits(own j: Job) -> i64 { ret j.a * 1000 + j.b; }
            fn hammer(own p: i64) -> i64 eff { sync, raw_mem } {
                let i: i64 = 0;
                while i < 20000 {
                    let old = atomic.fetch_add(p, 0, 1);
                    i = i + 1;
                }
                ret 1;
            }
            pub fn results() -> i64 eff { thread, mem } {
                let a = thread.spawn(square, 12);
                let b = thread.spawn(digits, Job { a: 4, b: 2 });
                let x = thread.join(a);
                let y = thread.join(b);
                ret x * 100000 + y;
            }
            pub fn contended() -> i64 eff { thread, mem, sync, raw_mem } {
                let p = mem.alloc(8);
                atomic.store(p, 0, 0);
                let a = thread.spawn(hammer, p);
                let b = thread.spawn(hammer, p);
                let c = thread.spawn(hammer, p);
                let d = thread.spawn(hammer, p);
                let done = thread.join(a) + thread.join(b) + thread.join(c) + thread.join(d);
                let n = atomic.load(p, 0);
                mem.free(p, 8);
                ret done * 1000000 + n;
            }
        "#,
        probes: &[("results", 14404002), ("contended", 4080000)],
    },
    Group {
        name: "clock",
        src: r#"
            pub fn monotonic() -> i64 eff { clock } {
                let a = clock.now_ns();
                let b = clock.now_ns();
                if b >= a && a >= 0 { ret 1; }
                ret 0;
            }
        "#,
        probes: &[("monotonic", 1)],
    },
];

static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "word_conf_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).expect("temp dir");
        TempDir(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {}\n{}", e, src))
}

fn uses_ffi(g: &Group) -> bool {
    g.src.contains("trace_")
}

fn wasm_allowed(g: &Group) -> bool {
    !g.src.contains("thread.") && !g.src.contains("clock.")
}

fn library_source(g: &Group) -> String {
    if uses_ffi(g) {
        format!("{}{}", TRACE_DECLS, g.src)
    } else {
        g.src.to_string()
    }
}

fn program_source(g: &Group) -> String {
    let mut src = library_source(g);
    let eff = if uses_ffi(g) { "eff { ffi }" } else { "" };
    src.push_str(&format!("\nfn main() -> i64 {} {{\n", eff));
    for (i, (name, _)) in g.probes.iter().enumerate() {
        src.push_str(&format!("let r{}: i64 = {}();\n", i, name));
    }
    src.push_str("ret 0;\n}\n");
    src
}

fn hosts() -> HostRegistry {
    let acc = Rc::new(Cell::new(0i64));
    let sink = acc.clone();
    let mut hosts = HostRegistry::new();
    hosts.register("trace_rec", move |_, a| {
        sink.set(sink.get().wrapping_mul(100).wrapping_add(a[0]));
        Ok(0)
    });
    hosts.register("trace_take", move |_, _| Ok(acc.replace(0)));
    hosts
}

fn expected(g: &Group) -> Vec<String> {
    g.probes
        .iter()
        .map(|(n, v)| format!("{}={}", n, v))
        .collect()
}

fn lower(src: &str) -> IrModule {
    compile_to_ir(
        &parse(src),
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap_or_else(|e| panic!("compile_to_ir: {}\n{}", e, src))
}

fn run_interp(g: &Group) -> Vec<String> {
    let module = lower(&library_source(g));
    let hosts = hosts();
    g.probes
        .iter()
        .map(|(name, _)| {
            let out = interpret_fn_with_hosts(&module, name, &[], &hosts)
                .unwrap_or_else(|e| panic!("interpret {}::{}: {}", g.name, name, e));
            match out.ret {
                InterpVal::Scalar(v) => format!("{}={}", name, v),
                other => panic!("{}::{} returned {:?}", g.name, name, other),
            }
        })
        .collect()
}

fn check_output(g: &Group, backend: &str, out: std::process::Output) -> Vec<String> {
    assert!(
        out.status.success(),
        "{} {}: {:?}\n{}",
        g.name,
        backend,
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::to_string)
        .collect()
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn link(dir: &TempDir, obj: &[u8], c_src: &str) -> PathBuf {
    let (o, c, exe) = (dir.0.join("w.o"), dir.0.join("d.c"), dir.0.join("d"));
    fs::write(&o, obj).expect("write object");
    fs::write(&c, c_src).expect("write driver");
    let cc = Command::new("cc")
        .arg(&c)
        .arg(&o)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("cc");
    assert!(
        cc.status.success(),
        "link: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    exe
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn run_native(g: &Group) -> Vec<String> {
    let obj = compile_to_macho_arm64_bytes(&parse(&library_source(g)), ApplePlatform::MacOS)
        .unwrap_or_else(|e| panic!("{} macho: {}", g.name, e));
    let mut c = String::from("#include <stdio.h>\n");
    if uses_ffi(g) {
        c.push_str(TRACE_C);
    }
    for (name, _) in g.probes {
        c.push_str(&format!("long long {}(void);\n", name));
    }
    c.push_str("int main(void) {\n");
    for (name, _) in g.probes {
        c.push_str(&format!("printf(\"{0}=%lld\\n\", {0}());\n", name));
    }
    c.push_str("return 0;\n}\n");
    let dir = TempDir::new();
    let exe = link(&dir, &obj, &c);
    check_output(g, "macho", Command::new(exe).output().expect("run native"))
}

fn node(wasm: &[u8], script: &str) -> std::process::Output {
    let dir = TempDir::new();
    let path = dir.0.join("m.wasm");
    fs::write(&path, wasm).expect("write wasm");
    Command::new("node")
        .args(["-e", script])
        .arg(&path)
        .output()
        .expect("node is required for wasm conformance")
}

fn run_wasm(g: &Group) -> Vec<String> {
    let wasm = compile_to_wasm_bytes(&parse(&library_source(g)))
        .unwrap_or_else(|e| panic!("{} wasm: {}", g.name, e));
    let names: Vec<&str> = g.probes.iter().map(|p| p.0).collect();
    let script = format!(
        "const fs=require('fs');let acc=0n;\
         const env={{trace_rec:x=>{{acc=BigInt.asIntN(64,acc*100n+x);}},\
         trace_take:()=>{{const r=acc;acc=0n;return r;}}}};\
         WebAssembly.instantiate(fs.readFileSync(process.argv[1]),{{env}}).then(r=>{{\
         for(const n of '{}'.split(','))console.log(n+'='+r.instance.exports[n]());}});",
        names.join(",")
    );
    check_output(g, "wasm", node(&wasm, &script))
}

#[test]
fn interpreter_native_and_wasm_agree_on_every_probe() {
    let mut failures = Vec::new();
    for g in GROUPS {
        let want = expected(g);
        let mut results = vec![("interpreter", run_interp(g))];
        if wasm_allowed(g) {
            results.push(("wasm", run_wasm(g)));
        }
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        results.push(("macho-arm64", run_native(g)));
        for (backend, got) in results {
            if got != want {
                let diff: Vec<String> = want
                    .iter()
                    .zip(got.iter())
                    .filter(|(w, g)| w != g)
                    .map(|(w, g)| format!("want {} got {}", w, g))
                    .collect();
                failures.push(format!(
                    "{} [{}] ({} of {} lines): {:?}",
                    g.name,
                    backend,
                    got.len(),
                    want.len(),
                    diff
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn u16_at(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from(u32_at(b, at)) | (u64::from(u32_at(b, at + 4)) << 32)
}

const ET_REL: &[u16] = &[1];
const ET_LOADABLE: &[u16] = &[2, 3];

fn assert_elf(bytes: &[u8], kinds: &[u16], machine: u16, what: &str) {
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01", "{}", what);
    assert!(kinds.contains(&u16_at(bytes, 16)), "{}: e_type", what);
    assert_eq!(u16_at(bytes, 18), machine, "{}", what);
}

fn assert_pe64(bytes: &[u8], what: &str) {
    assert_eq!(&bytes[..2], b"MZ", "{}", what);
    let pe = u32_at(bytes, 60) as usize;
    assert_eq!(&bytes[pe..pe + 4], b"PE\0\0", "{}", what);
    assert_eq!(u16_at(bytes, pe + 4), 0x8664, "{}", what);
    assert_eq!(u16_at(bytes, pe + 24), 0x20B, "{}", what);
}

#[test]
fn every_group_compiles_on_static_and_object_targets() {
    for g in GROUPS {
        let src = program_source(g);
        let prog = parse(&src);
        let module = lower(&src);
        let out = interpret_entry_with_hosts(&module, &hosts())
            .unwrap_or_else(|e| panic!("{} main: {}", g.name, e));
        assert_eq!(out.ret, InterpVal::Scalar(0), "{}", g.name);

        let pe = compile_to_pe64_bytes(&prog).unwrap_or_else(|e| panic!("{} pe64: {}", g.name, e));
        assert_pe64(&pe, g.name);
        let object = compile_to_elf_object_bytes(&prog)
            .unwrap_or_else(|e| panic!("{} x64 object: {}", g.name, e));
        assert_elf(&object, ET_REL, 62, g.name);
        let mac = compile_to_macho_arm64_bytes(&prog, ApplePlatform::MacOS)
            .unwrap_or_else(|e| panic!("{} macho: {}", g.name, e));
        assert_eq!(u32_at(&mac, 0), 0xFEED_FACF, "{}", g.name);

        let x64 = compile_to_elf_bytes(&prog);
        let arm = compile_to_elf_arm64_bytes(&prog);
        if uses_ffi(g) {
            for (what, result) in [("x64", x64), ("elf-arm64", arm)] {
                let err = result.expect_err(what);
                assert!(
                    err.contains("unresolved extern") && err.contains("trace_rec"),
                    "{} {}: {}",
                    g.name,
                    what,
                    err
                );
            }
        } else {
            assert_elf(
                &x64.unwrap_or_else(|e| panic!("{} x64: {}", g.name, e)),
                ET_LOADABLE,
                62,
                g.name,
            );
            assert_elf(
                &arm.unwrap_or_else(|e| panic!("{} elf-arm64: {}", g.name, e)),
                ET_LOADABLE,
                183,
                g.name,
            );
        }
    }
}

const FFI_SRC: &str = r#"
    extern "C" {
        fn labs(x: i64) -> i64;
        fn abs(x: i32) -> i32;
        fn sqrt(x: f64) -> f64;
    }
    fn main() -> i64 eff { ffi } {
        let a: i64 = labs(-30);
        let b: i32 = abs(-4);
        let c: f64 = sqrt(64.0);
        ret a + (b as i64) + (c as i64);
    }
"#;

fn ffi_hosts_result() -> InterpVal {
    interpret_entry_with_hosts(&lower(FFI_SRC), &HostRegistry::new())
        .expect("interpret ffi")
        .ret
}

#[test]
fn ffi_interpreter_and_wasm_imports() {
    assert_eq!(ffi_hosts_result(), InterpVal::Scalar(42));
    let wasm = compile_to_wasm_bytes(&parse(FFI_SRC)).expect("wasm ffi");
    let out = node(
        &wasm,
        "const fs=require('fs');\
         const env={labs:x=>x<0n?-x:x,abs:x=>Math.abs(x),sqrt:Math.sqrt};\
         WebAssembly.instantiate(fs.readFileSync(process.argv[1]),{env})\
         .then(r=>console.log(String(r.instance.exports.main())));",
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "42");
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn ffi_macho_links_and_runs_against_libsystem() {
    let obj = compile_to_macho_arm64_bytes(&parse(FFI_SRC), ApplePlatform::MacOS).expect("macho");
    let dir = TempDir::new();
    let exe = link(&dir, &obj, "");
    let out = Command::new(exe).output().expect("run");
    assert_eq!(out.status.code(), Some(42));
}

fn pe_has_import(pe: &[u8], symbol: &str) -> bool {
    let mut needle = symbol.as_bytes().to_vec();
    needle.push(0);
    pe.windows(needle.len()).any(|w| w == needle.as_slice())
}

#[test]
fn ffi_pe64_lists_the_imports() {
    let pe = compile_to_pe64_bytes(&parse(FFI_SRC)).expect("pe64 ffi");
    assert_pe64(&pe, "ffi");
    for symbol in ["labs", "abs", "sqrt"] {
        assert!(pe_has_import(&pe, symbol), "missing import {}", symbol);
    }
    assert!(!pe_has_import(&pe, "cos"));
}

fn elf_relocs(obj: &[u8]) -> Vec<(String, u32)> {
    let shoff = u64_at(obj, 40) as usize;
    let header = |i: usize| shoff + i * 64;
    let offset = |h: usize| u64_at(obj, h + 24) as usize;
    let size = |h: usize| u64_at(obj, h + 32) as usize;
    let mut out = Vec::new();
    for i in 0..u16_at(obj, 60) as usize {
        let rela = header(i);
        if u32_at(obj, rela + 4) != 4 {
            continue;
        }
        let symtab = header(u32_at(obj, rela + 40) as usize);
        let strtab = header(u32_at(obj, symtab + 40) as usize);
        for r in (offset(rela)..offset(rela) + size(rela)).step_by(24) {
            let info = u64_at(obj, r + 8);
            let sym = offset(symtab) + (info >> 32) as usize * 24;
            let name = offset(strtab) + u32_at(obj, sym) as usize;
            let len = obj[name..].iter().position(|&c| c == 0).expect("nul");
            out.push((
                String::from_utf8_lossy(&obj[name..name + len]).into_owned(),
                info as u32,
            ));
        }
    }
    out
}

#[test]
fn ffi_x64_object_uses_plt32_relocations() {
    let obj = compile_to_elf_object_bytes(&parse(FFI_SRC)).expect("x64 object");
    assert_elf(&obj, ET_REL, 62, "ffi");
    let relocs = elf_relocs(&obj);
    for symbol in ["labs", "abs", "sqrt"] {
        assert!(
            relocs.iter().any(|(n, t)| n == symbol && *t == 4),
            "no R_X86_64_PLT32 for {}: {:?}",
            symbol,
            relocs
        );
    }
}

#[test]
fn ffi_static_targets_fail_closed() {
    let prog = parse(FFI_SRC);
    let results = [
        ("x64", compile_to_elf_bytes(&prog)),
        ("baremetal", compile_to_baremetal_bytes(&prog, 0x10_0000)),
        ("elf-arm64", compile_to_elf_arm64_bytes(&prog)),
    ];
    for (what, result) in results {
        let err = result.expect_err(what);
        assert!(
            err.contains("unresolved extern") && err.contains("labs"),
            "{}: {}",
            what,
            err
        );
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Target {
    X64,
    X64Object,
    ElfArm64,
    MacOs,
    Ios,
    Windows,
    Wasm,
    Baremetal,
}

const TARGETS: [Target; 8] = [
    Target::X64,
    Target::X64Object,
    Target::ElfArm64,
    Target::MacOs,
    Target::Ios,
    Target::Windows,
    Target::Wasm,
    Target::Baremetal,
];

fn compile_for(target: Target, prog: &Program) -> Result<Vec<u8>, String> {
    match target {
        Target::X64 => compile_to_elf_bytes(prog),
        Target::X64Object => compile_to_elf_object_bytes(prog),
        Target::ElfArm64 => compile_to_elf_arm64_bytes(prog),
        Target::MacOs => compile_to_macho_arm64_bytes(prog, ApplePlatform::MacOS),
        Target::Ios => compile_to_macho_arm64_bytes(prog, ApplePlatform::IOS),
        Target::Windows => compile_to_pe64_bytes(prog),
        Target::Wasm => compile_to_wasm_bytes(prog),
        Target::Baremetal => compile_to_baremetal_bytes(prog, 0x10_0000),
    }
}

#[test]
fn wasm_rejects_a_read_only_pal_page_before_lowering() {
    let program =
        parse(r#"pub extern "C" fn word_pal_v1_step(view page: [i64; 8192]) -> i64 { ret 0; }"#);
    let error = compile_to_wasm_bytes(&program).unwrap_err();
    assert!(error.contains("E_FFI_TYPE") && error.contains("inout page"));
}

#[test]
fn every_intrinsic_is_accepted_or_rejected_per_target() {
    use Target::*;
    const NONE: &[Target] = &[];
    const HOSTED: &[Target] = &[Wasm, Baremetal];
    const INITIAL_STACK: &[Target] = &[X64Object, Wasm, Baremetal];
    const ENV: &[Target] = &[X64Object, Wasm, Baremetal];
    const EXEC: &[Target] = &[Ios, Windows, Wasm, Baremetal];
    const SYSCALL: &[Target] = &[MacOs, Ios, Windows, Wasm, Baremetal];
    let cases: &[(&str, &str, &[Target])] = &[
        ("io.println", r#"io.println("x");"#, HOSTED),
        ("io.print_i64", "io.print_i64(1);", HOSTED),
        ("io.print(float)", "io.print(1.5); io.println(-2.25);", &[Baremetal]),
        ("fmt.float_byte", "let b = fmt.float_byte(-0.0, 0);", NONE),
        ("clock.now_ns", "let t = clock.now_ns();", HOSTED),
        ("time.sleep_ms", "time.sleep_ms(1);", HOSTED),
        ("io.stdin/read", "let buf: [u8; 4] = [0; 4]; io.read(io.stdin(), slice.from_array(buf, 0, 4));", HOSTED),
        ("io.read_line", "let buf: [u8; 4] = [0; 4]; io.read_line(slice.from_array(buf, 0, 4));", HOSTED),
        ("mem.try_alloc", "let q = mem.try_alloc(16);", &[Baremetal]),
        ("mem.alloc/free", "let p = mem.alloc(8); mem.free(p, 8);", &[Baremetal]),
        ("mem.realloc", "let q = mem.realloc(4096, 8, 24);", &[Baremetal]),
        ("mem.put/copy/take", "mem.put::<i64>(4096, 0, 1); let a = mem.copy::<i64>(4096, 0); let b = mem.take::<i64>(4096, 8);", NONE),
        ("mem.place", "let a = mem.place::<Pair>(4096, 0).a;", NONE),
        ("mem.slice", "let s = mem.slice::<u8>(4096, 0, 4); let a = s[0];", NONE),
        ("mem.move_bytes", "mem.move_bytes(4096, 0, 4104, 0, 8);", NONE),
        ("mem.size_of", "let n = mem.size_of::<Pair>();", NONE),
        ("rt.trap", "rt.trap();", NONE),
        ("atomic.load", "let a = atomic.load(4096, 0);", NONE),
        ("atomic.store", "atomic.store(4096, 0, 1);", NONE),
        ("atomic.cas", "let a = atomic.cas(4096, 0, 1, 2);", NONE),
        ("atomic.fetch_add", "let a = atomic.fetch_add(4096, 0, 1);", NONE),
        ("sync.wait", "sync.wait(4096, 0, 2);", &[Baremetal]),
        ("sync.wake_one", "sync.wake_one(4096, 0);", &[Baremetal]),
        ("fs.open", r#"fs.open("/tmp/a", 0, 0);"#, HOSTED),
        ("fs.read", r#"fs.read(0, "ab");"#, HOSTED),
        ("fs.write", r#"fs.write(1, "ab");"#, HOSTED),
        ("fs.close", "fs.close(3);", HOSTED),
        ("fs.seek", "fs.seek(3, 0, 0);", HOSTED),
        ("fs.stat", r#"let a: [i64; 3] = [0; 3]; fs.stat(".", slice.from_array(a, 0, 3));"#, HOSTED),
        ("fs.read_dir", r#"let a: [u8; 4] = [0; 4]; fs.read_dir(".", slice.from_array(a, 0, 4));"#, HOSTED),
        ("fs.remove_file", r#"fs.remove_file("test.txt");"#, HOSTED),
        ("net.tcp_listen", "net.tcp_listen(8080);", HOSTED),
        ("net.tcp_accept", "net.tcp_accept(3);", HOSTED),
        ("net.tcp_connect", "net.tcp_connect(2130706433, 8080);", HOSTED),
        ("net.send", r#"net.send(3, "hi");"#, HOSTED),
        ("net.recv", r#"net.recv(3, "hi");"#, HOSTED),
        ("net.close", "net.close(3);", HOSTED),
        ("net.set_read_timeout", "net.set_read_timeout(3, 100);", HOSTED),
        ("net.set_write_timeout", "net.set_write_timeout(3, 100);", HOSTED),
        ("net.poll_readable", "net.poll_readable(3, 0);", HOSTED),
        ("thread.spawn/join", "let t = thread.spawn(work, 1); let r = thread.join(t);", HOSTED),
        ("os.argc", "let n = os.argc();", INITIAL_STACK),
        ("os.cwd", "let a: [u8; 4] = [0; 4]; os.cwd(slice.from_array(a, 0, 4));", HOSTED),
        ("os.argv", "let a = os.argv(0);", INITIAL_STACK),
        ("os.env", r#"let v = os.env("A");"#, ENV),
        ("os.env_len", r#"let n = os.env_len("A");"#, ENV),
        ("os.exit", "os.exit(1);", HOSTED),
        ("os.exec_sh", r#"let n = os.exec_sh("true");"#, EXEC),
        ("os.syscall6", "let n = os.syscall6(39, 0, 0, 0, 0, 0, 0);", SYSCALL),
    ];
    let mut failures = Vec::new();
    for (name, body, rejected) in cases {
        let prog = parse(&format!(
            "struct Pair {{ a: i64, b: i64 }}\n\
             fn work(x: i64) -> i64 {{ ret x; }}\n\
             fn main() -> i64 {{ {} ret 0; }}",
            body
        ));
        for target in TARGETS {
            match compile_for(target, &prog) {
                Ok(_) if rejected.contains(&target) => {
                    failures.push(format!("{} {:?}: accepted", name, target))
                }
                Ok(_) => {}
                Err(e) => {
                    let about_target = e.contains("E_TARGET_UNSUPPORTED")
                        || e.contains("not supported")
                        || e.contains("forbidden");
                    if !rejected.contains(&target) || !about_target {
                        failures.push(format!("{} {:?}: {}", name, target, e));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

const IO_SRC: &str = r#"
    fn main() -> i64 eff { io } {
        io.println("alpha");
        io.print(1.5);
        let f: f32 = -2.25;
        io.println(f);
        io.println(-0.0);
        io.println(1.7976931348623157e308);
        io.println(-1.0 / 0.0);
        io.println(0.0 / 0.0);
        io.println(-42);
        io.print_i64(9223372036854775807);
        ret 3;
    }
"#;

const OS_SRC: &str = r#"
    fn main() -> i64 eff { os, io } {
        if os.env_len("WORD_CONF_VAR") != 5 { ret 1; }
        if os.env_len("WORD_CONF_MISSING") != -1 { ret 2; }
        let v = os.env("WORD_CONF_VAR");
        io.println(v);
        if os.argc() != 1 { ret 3; }
        os.exit(os.env_len("WORD_CONF_VAR") + 37);
        ret 9;
    }
"#;

const TRAP_SRC: &str = r#"
    fn main() -> i64 eff { io } {
        io.println("before");
        rt.trap();
        ret 0;
    }
"#;

fn os_hosts() -> HostRegistry {
    let mut hosts = HostRegistry::new();
    hosts.set_env(b"WORD_CONF_VAR", b"hello");
    hosts
}

#[test]
fn wasm_float_output_import_is_optional_and_returns_the_host_status() {
    let wasm = compile_to_wasm_bytes(&parse(
        r#"
        fn main() -> i64 eff { io } {
            let x: f32 = -2.25;
            let a = io.print(1.5);
            let b = io.println(x);
            let c = io.println(-0.0);
            ret a * 100 + b * 10 + c;
        }
    "#,
    ))
    .unwrap();
    let out = node(
        &wasm,
        r#"
        const mod = new WebAssembly.Module(require("fs").readFileSync(process.argv[1]));
        const imports = WebAssembly.Module.imports(mod);
        if (imports.length !== 1 || imports[0].module !== "env" || imports[0].name !== "word_write")
            throw Error(JSON.stringify(imports));
        const chunks = [];
        const instance = new WebAssembly.Instance(mod, { env: {
            word_write(ptr, len) {
                const bytes = new Uint8Array(instance.exports.memory.buffer, ptr, len);
                chunks.push(Buffer.from(bytes).toString());
                return chunks.length === 3 ? -7 : len;
            }
        }});
        const status = instance.exports.main();
        if (status !== 353n) throw Error(String(status));
        process.stdout.write(chunks.join("|"));
    "#,
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"1.5|-2.25\n|-0.0\n");

    let pure =
        compile_to_wasm_bytes(&parse("fn main() -> i64 { ret fmt.float_byte(1.5, 2); }")).unwrap();
    let out = node(
        &pure,
        r#"
        const mod = new WebAssembly.Module(require("fs").readFileSync(process.argv[1]));
        if (WebAssembly.Module.imports(mod).length !== 0) throw Error("unexpected imports");
        if (new WebAssembly.Instance(mod).exports.main() !== 53n) throw Error("wrong byte");
    "#,
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn io_output_interpreter() {
    let out = interpret_entry_with_hosts(&lower(IO_SRC), &HostRegistry::new()).expect("interp io");
    assert_eq!(out.ret, InterpVal::Scalar(3));
    assert_eq!(
        out.stdout,
        b"alpha\n1.5-2.25\n-0.0\n1.7976931348623157e308\n-inf\nNaN\n-42\n9223372036854775807"
    );
}

#[test]
fn os_env_and_exit_interpreter() {
    let out = interpret_entry_with_hosts(&lower(OS_SRC), &os_hosts()).expect("interp os");
    assert_eq!(out.ret, InterpVal::Scalar(42));
    assert_eq!(out.stdout, b"hello\n");
}

#[test]
fn trap_is_abnormal_in_interpreter_and_wasm() {
    let err = interpret_entry_with_hosts(&lower(TRAP_SRC), &HostRegistry::new())
        .expect_err("interp trap");
    assert!(err.contains("trap"), "{}", err);
    let wasm =
        compile_to_wasm_bytes(&parse("fn main() -> i64 { rt.trap(); ret 0; }")).expect("wasm trap");
    let out = node(
        &wasm,
        "const fs=require('fs');\
         WebAssembly.instantiate(fs.readFileSync(process.argv[1]))\
         .then(r=>{try{r.instance.exports.main();process.exit(1)}\
         catch(e){console.log(e instanceof WebAssembly.RuntimeError)}});",
    );
    assert!(out.status.success(), "{:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "true");
}

#[test]
fn interpreter_fails_closed_on_host_io() {
    for body in [
        r#"fs.open("/tmp/a", 0, 0);"#,
        "net.tcp_listen(8080);",
        r#"let n = os.exec_sh("true");"#,
        "let n = os.syscall6(39, 0, 0, 0, 0, 0, 0);",
    ] {
        let src = format!("fn main() -> i64 {{ {} ret 0; }}", body);
        let got = interpret_entry_with_hosts(&lower(&src), &HostRegistry::new());
        assert!(got.is_err(), "{}: {:?}", body, got);
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod native {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    fn build(dir: &TempDir, src: &str) -> PathBuf {
        let obj = compile_to_macho_arm64_bytes(&parse(src), ApplePlatform::MacOS)
            .unwrap_or_else(|e| panic!("macho: {}\n{}", e, src));
        link(dir, &obj, "")
    }

    fn run(src: &str) -> std::process::Output {
        let dir = TempDir::new();
        Command::new(build(&dir, src)).output().expect("run")
    }

    #[test]
    fn mapped_resize_preserves_prefix_and_zeroes_newly_visible_bytes() {
        let out = run(r#"
            fn main() -> i64 eff { mem, raw_mem } {
                let p = mem.alloc(65536);
                mem.store_i64(p, 65528, 42);
                let q = mem.realloc(p, 65536, 524288);
                if mem.load_i64(q, 65528) != 42 || mem.load_i64(q, 524280) != 0 { ret 1; }
                mem.store_i64(q, 524280, 99);
                let r = mem.realloc(q, 524288, 65537);
                let s = mem.realloc(r, 65537, 524288);
                if mem.load_i64(s, 65528) != 42 || mem.load_i64(s, 524280) != 0 { ret 2; }
                let t = mem.realloc(s, 524288, 524289);
                if mem.load_i64(t, 65528) != 42 || mem.load_u8(t, 524288) != 0 { ret 3; }
                let u = mem.realloc(t, 524289, 4194304);
                if mem.load_i64(u, 65528) != 42 || mem.load_i64(u, 4194296) != 0 { ret 4; }
                let v = mem.realloc(u, 4194304, 4194312);
                if mem.load_i64(v, 65528) != 42 || mem.load_i64(v, 4194304) != 0 { ret 5; }
                mem.free(v, 4194312);
                ret 0;
            }
        "#);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
    }

    #[test]
    fn io_output_matches_interpreter() {
        let interp =
            interpret_entry_with_hosts(&lower(IO_SRC), &HostRegistry::new()).expect("interp io");
        let out = run(IO_SRC);
        assert_eq!(interp.ret, InterpVal::Scalar(3));
        assert_eq!(out.status.code(), Some(3));
        assert_eq!(out.stdout, interp.stdout);
    }

    #[test]
    fn os_env_exit_argv_and_exec() {
        let dir = TempDir::new();
        let out = Command::new(build(&dir, OS_SRC))
            .env("WORD_CONF_VAR", "hello")
            .env_remove("WORD_CONF_MISSING")
            .output()
            .expect("run os");
        assert_eq!(out.status.code(), Some(42));
        assert_eq!(out.stdout, b"hello\n");

        let dir = TempDir::new();
        let exe = build(
            &dir,
            r#"
            fn main() -> i64 eff { os, io } {
                let a: Slice<u8> = os.argv(2);
                io.println(a);
                ret os.argc();
            }
        "#,
        );
        let out = Command::new(exe)
            .args(["x", "second"])
            .output()
            .expect("run argv");
        assert_eq!(out.status.code(), Some(3));
        assert_eq!(out.stdout, b"second\n");

        let out = run(r#"fn main() -> i64 eff { os } { ret os.exec_sh("exit 7"); }"#);
        assert_eq!(out.status.code(), Some(7));
    }

    #[test]
    fn trap_kills_the_process() {
        let out = run(TRAP_SRC);
        assert_eq!(out.status.code(), None, "{:?}", out.status);
    }

    #[test]
    fn fs_round_trip_mode_and_negative_errno() {
        let dir = TempDir::new();
        let file = dir.0.join("out.txt");
        let out = run(&format!(
            r#"
            fn main() -> i64 eff {{ fs }} {{
                let missing: i64 = match fs.open("{dir}/absent", 0, 0) {{
                    FileResult::Ok(f) => {{ let c = fs.close(f); 0 }},
                    FileResult::Err(e) => e
                }};
                if missing != -2 {{ ret 1; }}
                let wrote: i64 = match fs.open("{file}", 1537, 384) {{
                    FileResult::Ok(f) => {{
                        let n = fs.write(f, "HELLO_WORD");
                        let c = fs.close(f);
                        n + c
                    }},
                    FileResult::Err(e) => e
                }};
                if wrote != 10 {{ ret 2; }}
                let buf: [u8; 32] = [0; 32];
                let dest = slice.from_array(buf, 0, 32);
                let got: i64 = match fs.open("{file}", 0, 0) {{
                    FileResult::Ok(f) => {{
                        let n = fs.read(f, dest);
                        let c = fs.close(f);
                        n + c
                    }},
                    FileResult::Err(e) => e
                }};
                if got != 10 || buf[0] != 72 || buf[9] != 68 {{ ret 3; }}
                if fs.close(9999) != -9 {{ ret 4; }}
                ret 42;
            }}
        "#,
            dir = dir.0.display(),
            file = file.display()
        ));
        assert_eq!(out.status.code(), Some(42), "{:?}", out.status);
        assert_eq!(fs::read(&file).expect("written file"), b"HELLO_WORD");
        let mode = fs::metadata(&file).expect("metadata").permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
    }

    #[test]
    fn net_loopback_and_refused_connection() {
        let free_port = || {
            std::net::TcpListener::bind("127.0.0.1:0")
                .and_then(|l| l.local_addr())
                .expect("ephemeral port")
                .port()
        };
        let (port, closed) = (free_port(), free_port());
        let out = run(&format!(
            r#"
            fn main() -> i64 eff {{ net, mem }} {{
                let refused: i64 = match net.tcp_connect(2130706433, {closed}) {{
                    TcpStreamResult::Ok(f) => {{ let c = net.close(f); 0 }},
                    TcpStreamResult::Err(e) => e
                }};
                if refused != -61 {{ ret 6; }}
                let buf: [u8; 16] = [0; 16];
                let dest = slice.from_array(buf, 0, 16);
                let rc: i64 = match net.tcp_listen({port}) {{
                    TcpListenerResult::Ok(l) => {{
                        let r1: i64 = match net.tcp_connect(2130706433, {port}) {{
                            TcpStreamResult::Ok(c) => {{
                                let r2: i64 = match net.tcp_accept(l) {{
                                    TcpStreamResult::Ok(s) => {{
                                        let sent = net.send(c, "PING");
                                        let recvd = net.recv(s, dest);
                                        let closed_s = net.close(s);
                                        sent * 10 + recvd
                                    }},
                                    TcpStreamResult::Err(_) => 3
                                }};
                                let closed_c = net.close(c);
                                r2
                            }},
                            TcpStreamResult::Err(_) => 2
                        }};
                        let closed_l = net.close(l);
                        r1
                    }},
                    TcpListenerResult::Err(_) => 1
                }};
                if rc != 44 {{ ret 4; }}
                if buf[0] != 80 || buf[3] != 71 {{ ret 5; }}
                ret 55;
            }}
        "#,
            port = port,
            closed = closed
        ));
        assert_eq!(out.status.code(), Some(55), "{:?}", out.status);
    }
}

fn checked_plan(
    target: &str,
    kind: &str,
    emit: impl Fn() -> Vec<u8>,
) -> word_ir::live::RuntimePlan {
    let (bytes, plan) = word_ir::live::capture(true, &emit);
    assert_eq!(bytes, emit());
    let plan = plan.unwrap();
    crate::size::report(&plan, target, kind, &bytes, None).unwrap();
    plan
}

#[test]
fn arm_and_wasm_minimal_and_println_ledgers() {
    let minimal = include_str!("../../../bench/word3/reach/minimal.word");
    let println = include_str!("../../../bench/word3/reach/println.word");
    for source in [minimal, println] {
        let module = lower(source);
        for target in ["linux-arm64", "android-arm64"] {
            let plan = checked_plan(target, "executable", || {
                crate::aarch64::compile_ir_to_elf_arm64_bytes(&module).unwrap()
            });
            assert_eq!(plan.planned.len(), usize::from(source == println));
            assert!(!plan.planned.contains("$rt_print_i64"));
        }
        for (target, platform) in [
            ("macos-arm64", ApplePlatform::MacOS),
            ("ios-arm64", ApplePlatform::IOS),
        ] {
            let plan = checked_plan(target, "object", || {
                crate::macho64::compile_ir_to_macho_arm64_bytes(&module, platform).unwrap()
            });
            assert_eq!(plan.planned.len(), 2 * usize::from(source == println));
            assert!(!plan.planned.contains("$rt_print_i64"));
        }
    }
    let unsupported = compile_to_wasm_bytes(&parse(println)).unwrap_err();
    assert!(unsupported.contains("E_TARGET_UNSUPPORTED"));
    let plan = checked_plan("wasm32", "wasm_module", || {
        compile_to_wasm_bytes(&parse(minimal)).unwrap()
    });
    assert!(plan.planned.is_empty());
    assert!(!plan.exports.contains("memory"));
}

#[test]
fn arm_debug_and_thread_address_ledgers() {
    let source = "fn work(own n: i64) -> i64 { ret n + 1; }
        fn main() -> i64 { let t = thread.spawn(work, 41); io.println(\"abc\"); ret thread.join(t); }";
    let program = parse(source);
    let module = lower(source);
    let mut sources = word_ast::SourceMap::new();
    sources.add_file("test", "threads.word");
    let debug = word_ir::debug::DebugInfo::new(&program, &sources);
    let elf = checked_plan("linux-arm64", "executable", || {
        crate::aarch64::compile_ir_to_elf_arm64_bytes(&module).unwrap()
    });
    assert!(elf.planned.contains("$rt_thread_spawn"));
    assert!(elf.planned.contains("$rt_thread_join"));
    let plan = checked_plan("macos-arm64", "object", || {
        crate::compile_ir_with_debug(&module, "macos-arm64", &debug)
            .unwrap()
            .into_bytes()
    });
    assert!(plan.imports.contains("pthread_create"));
    assert!(plan.imports.contains("write"));
}

#[test]
fn wasm_abi_ledger_tracks_shifted_calls_and_heap() {
    let module = lower(
        r#"
        extern "C" fn labs(x: i64) -> i64;
        pub extern "C" fn root(x: i64) -> i64 eff { ffi, mem } {
            let p = mem.alloc(8);
            mem.free(p, 8);
            ret labs(x);
        }
    "#,
    );
    let plan = checked_plan("wasm32", "wasm_module", || {
        CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap()
    });
    assert!(plan.imports.contains("labs"));
    assert!(plan.exports.contains("memory"));
    assert!(plan.exports.contains("root"));
    assert_eq!(plan.planned.len(), 2);
    assert!(plan.spans.iter().any(|s| s.owner == "$heap_top"));
    for global in plan.spans.iter().filter(|s| s.section == "global") {
        assert!(plan
            .spans
            .iter()
            .flat_map(|s| &s.relocations)
            .any(|e| e.target == global.owner));
    }
}

#[test]
fn binary_constant_arrays_reach_every_data_section() {
    let module = lower(
        "const LUT: [u64; 2] = [9223372036854775808, 18446744073709551615];
         fn main() -> i64 { ret bits_u64_to_i64(LUT[1]); }",
    );
    let data = [1u64 << 63, u64::MAX].map(u64::to_le_bytes).concat();
    assert!(module.used_intrinsics.is_empty());
    for binary in [
        CodegenX64::compile_ir_to_elf_bytes(&module).unwrap(),
        crate::aarch64::compile_ir_to_elf_arm64_bytes(&module).unwrap(),
        crate::macho64::compile_ir_to_macho_arm64_bytes(&module, ApplePlatform::MacOS).unwrap(),
        crate::pe64::compile_ir_to_pe64_bytes(&module).unwrap(),
        CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap(),
    ] {
        assert_eq!(binary.windows(data.len()).filter(|w| *w == data).count(), 1);
    }
}

#[test]
fn call_tables_dispatch_across_abis_and_trap_before_narrowing() {
    use word_ir::{Inst, IrParam};
    let program = parse(
        r#"
        struct Pair { x: i64, y: i64 }
        pub fn left(view p: Pair) -> Pair { ret Pair { x: p.x, y: p.y }; }
        pub fn right(view p: Pair) -> Pair { ret Pair { x: p.y, y: p.x }; }
        pub fn whole(s: Slice<u8>) -> Slice<u8> { ret s; }
        pub fn tail(s: Slice<u8>) -> Slice<u8> { ret slice.sub(s, 1, s.len); }
        pub fn inc(inout x: i64) { x = x + 1; }
        pub fn step(inout x: i64) { x = x + 2; }
        pub fn sum_a(x: f64, a:i64,b:i64,c:i64,d:i64,e:i64,f:i64,g:i64,h:i64,k:i64) -> f64 { ret x + (k as f64); }
        pub fn sum_b(x: f64, a:i64,b:i64,c:i64,d:i64,e:i64,f:i64,g:i64,h:i64,k:i64) -> f64 { ret x + (k as f64) + 1.0; }
        pub fn dispatch(index: i64) -> i64 {
            let p = Pair { x: 21, y: 31 };
            let q = left(p);
            let s = whole(slice.from_str("abcd"));
            let n = 10;
            inc(n);
            inc(n);
            let f = sum_a(1.0,1,2,3,4,5,6,7,8,4);
            ret q.x + s.len + n + (f as i64);
        }
        fn main() -> i64 { ret dispatch(1); }
    "#,
    );
    let mut module = word_ir_lower::lower_program(
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap();
    let pairs = [
        ("left", "right"),
        ("whole", "tail"),
        ("inc", "step"),
        ("sum_a", "sum_b"),
    ]
    .map(|(a, b)| [module.fn_index[a], module.fn_index[b]]);
    let caller = &mut module.functions[module.fn_index["dispatch"].0 as usize];
    let IrParam::Scalar { val: index, .. } = caller.params[0] else {
        unreachable!()
    };
    for inst in caller.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::Call {
            dst,
            dst_len,
            callee,
            args,
            sret,
        } = inst
        {
            let targets = pairs.iter().find(|p| p[0] == *callee).unwrap();
            *inst = Inst::CallTable {
                dst: *dst,
                dst_len: *dst_len,
                index,
                callees: targets.to_vec(),
                args: std::mem::take(args),
                sret: *sret,
            };
        }
    }
    word_ir::verify_module(&module).unwrap();
    let interpret = |i| interpret_fn_with_hosts(&module, "dispatch", &[i], &hosts());
    for (i, want) in [(0, 42), (1, 54)] {
        assert_eq!(interpret(i).unwrap().ret, InterpVal::Scalar(want));
    }
    for i in [-1, 2, 1 << 32] {
        assert!(interpret(i).unwrap_err().contains("trap"));
    }
    let plan = checked_plan("linux-x64", "executable", || {
        CodegenX64::compile_ir_to_elf_bytes(&module).unwrap()
    });
    let tables = plan
        .spans
        .iter()
        .filter(|s| s.kind == word_ir::live::SpanKind::CallTable)
        .collect::<Vec<_>>();
    assert_eq!(tables.len(), pairs.len());
    let mut damaged = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    damaged[tables[0].start] ^= 1;
    assert!(crate::size::report(&plan, "linux-x64", "executable", &damaged, None).is_err());
    checked_plan("linux-x64", "object", || {
        CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap()
    });
    checked_plan("windows-x64", "executable", || {
        crate::pe64::compile_ir_to_pe64_bytes(&module).unwrap()
    });
    checked_plan("linux-arm64", "executable", || {
        crate::aarch64::compile_ir_to_elf_arm64_bytes(&module).unwrap()
    });
    checked_plan("macos-arm64", "object", || {
        crate::macho64::compile_ir_to_macho_arm64_bytes(&module, ApplePlatform::MacOS).unwrap()
    });
    let plan = checked_plan("wasm32", "wasm_module", || {
        CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap()
    });
    let tables = plan
        .spans
        .iter()
        .filter(|s| s.section == "element")
        .collect::<Vec<_>>();
    assert_eq!(tables.len(), pairs.len());
    let mut damaged = CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap();
    damaged[tables[0].relocations[0].offset] ^= 1;
    assert!(crate::size::report(&plan, "wasm32", "wasm_module", &damaged, None).is_err());
    let mut sources = word_ast::SourceMap::new();
    sources.add_file("test", "tables.word");
    let debug = word_ir::debug::DebugInfo::new(&program, &sources);
    for (target, kind) in [("macos-arm64", "object"), ("linux-x64", "executable")] {
        checked_plan(target, kind, || {
            crate::compile_ir_with_debug(&module, target, &debug)
                .unwrap()
                .into_bytes()
        });
    }
    let wasm = CodegenWasm::compile_ir_to_wasm_bytes(&module).unwrap();
    let out = node(
        &wasm,
        r#"
        const {dispatch} = new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(process.argv[1]))).exports;
        if (dispatch(0n) !== 42n || dispatch(1n) !== 54n) throw Error("wrong target");
        for (const i of [-1n, 2n, 4294967296n]) {
            try { dispatch(i); throw Error("no trap"); }
            catch (e) { if (!(e instanceof WebAssembly.RuntimeError)) throw e; }
        }
    "#,
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use std::os::unix::process::ExitStatusExt;
        module.entry = None;
        word_ir::live::compact(&mut module, &Default::default()).unwrap();
        let obj =
            crate::macho64::compile_ir_to_macho_arm64_bytes(&module, ApplePlatform::MacOS).unwrap();
        let dir = TempDir::new();
        let exe = link(
            &dir,
            &obj,
            r#"
            #include <stdlib.h>
            long long dispatch(long long);
            int main(int argc, char **argv) { return (int)dispatch(atoll(argv[1])); }
        "#,
        );
        let run = |i: i64| {
            Command::new(&exe)
                .arg(i.to_string())
                .output()
                .unwrap()
                .status
        };
        assert_eq!(run(0).code(), Some(42));
        assert_eq!(run(1).code(), Some(54));
        for i in [-1, 2, 1 << 32] {
            assert_eq!(run(i).signal(), Some(5));
        }
    }
}
