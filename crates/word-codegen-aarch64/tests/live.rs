use word_ast::ast::Program;
use word_codegen_aarch64::compile_ir_to_elf_arm64_bytes;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
use word_codegen_aarch64::macho64;
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn compile_to_elf_arm64_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    compile_ir_to_elf_arm64_bytes(&module)
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn lower_object(program: &Program) -> word_ir::IrModule {
    compile_to_ir(
        program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .expect("lower")
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .expect("parse")
}

#[test]
fn elf_fails_closed_on_externs_naming_symbols() {
    let prog = parse(
        r#"
        extern "C" fn labs(x: i64) -> i64;
        extern "C" fn sqrt(x: f64) -> f64;
        fn main() -> i64 eff { ffi } {
            let a: i64 = labs(3);
            let b: f64 = sqrt(2.0);
            ret a + (b as i64);
        }
    "#,
    );
    let err = compile_to_elf_arm64_bytes(&prog).expect_err("externs cannot resolve");
    assert!(err.contains("labs") && err.contains("sqrt"), "{err}");
}

#[test]
fn main_returning_float_or_aggregate_fails_closed() {
    for src in [
        "fn main() -> f64 { ret 1.5; }",
        "struct P { a: i64 = 0, b: i64 = 0 } fn main() -> P { ret P {}; }",
    ] {
        let err = compile_to_elf_arm64_bytes(&parse(src)).expect_err(src);
        assert!(err.contains("'main' cannot return"), "{err}");
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn link_and_run(prog: &Program, c_src: &str) -> String {
    let run = run_driver(prog, c_src, |_| {});
    assert!(
        run.status.success(),
        "exit {:?}: {}",
        run.status,
        String::from_utf8_lossy(&run.stdout)
    );
    String::from_utf8(run.stdout).unwrap()
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn run_driver(
    prog: &Program,
    c_src: &str,
    inspect: impl FnOnce(&std::path::Path),
) -> std::process::Output {
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    static ID: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "word_a64_live_{}_{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let (o, c, exe) = (dir.join("w.o"), dir.join("d.c"), dir.join("d"));
    let obj = macho64::compile_ir_to_macho_arm64_bytes(
        &lower_object(prog),
        macho64::ApplePlatform::MacOS,
    )
    .expect("macho codegen");
    std::fs::write(&o, obj).unwrap();
    std::fs::write(&c, c_src).unwrap();
    std::fs::write(
        dir.join("w.h"),
        word_c_abi::c_header::generate_c_header(prog, "w_h"),
    )
    .unwrap();
    let cc = Command::new("cc")
        .args(["-O2", "-Wall", "-Werror", "-Wno-unused-function"])
        .arg(&c)
        .arg(&o)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("cc");
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    inspect(&o);
    let run = Command::new(&exe).output().expect("run");
    let _ = std::fs::remove_dir_all(&dir);
    run
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn native_stack_probes_touch_each_page_and_fault_before_scan() {
    use std::os::unix::process::ExitStatusExt;
    let mut source = String::from(
        r#"
        extern "C" fn scan() -> i64;
        pub extern "C" fn giant(early: bool) -> i64 eff { ffi } {
            if early { ret scan(); }
            let buf: [i64; 150994944] = [0; 150994944];
            ret buf[0];
        }
    "#,
    );
    for n in [2048, 8192, 32768] {
        source.push_str(&format!(
            r#"
            pub extern "C" fn probe{n}(x: i64, i: i64) -> i64 {{
                let buf: [i64; {n}] = [0; {n}];
                buf[0] = x;
                buf[i] = {n};
                ret buf[0] + buf[i];
            }}
        "#
        ));
    }
    let driver = r#"
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <sys/ucontext.h>
#include "w.h"
static char alternate[65536];
static uintptr_t bottom;
int64_t scan(void) { _exit(42); }
static void guard(int sig, siginfo_t *info, void *ctx) {
    uintptr_t addr = (uintptr_t)info->si_addr;
    ucontext_t *uc = ctx;
    if (addr != uc->uc_mcontext->__ss.__sp ||
        *(uint32_t *)uc->uc_mcontext->__ss.__pc != 0xf90003ff ||
        addr >= bottom || bottom - addr > 4096) _exit(43);
    write(1, "guard", 5);
}
int main(void) {
    if (probe2048(11, 2047) != 2059 || probe8192(17, 8191) != 8209 ||
        probe32768(23, 32767) != 32791) return 1;
    write(1, "medium ", 7);
    pthread_t t = pthread_self();
    bottom = (uintptr_t)pthread_get_stackaddr_np(t) - pthread_get_stacksize_np(t);
    stack_t stack = {.ss_sp = alternate, .ss_size = sizeof(alternate)};
    struct sigaction sa = {.sa_sigaction = guard, .sa_flags = SA_ONSTACK | SA_SIGINFO | SA_RESETHAND};
    if (sigaltstack(&stack, 0) || sigaction(SIGBUS, &sa, 0) || sigaction(SIGSEGV, &sa, 0)) return 2;
    giant(1);
    return 3;
}
"#;
    let run = run_driver(&parse(&source), driver, |object| {
        let dump = std::process::Command::new("otool")
            .arg("-tv")
            .arg(object)
            .output()
            .unwrap();
        assert!(dump.status.success());
        let asm = String::from_utf8(dump.stdout).unwrap();
        let ops: Vec<_> = asm
            .lines()
            .map(|l| l.split_whitespace().skip(1).collect::<String>())
            .collect();
        let loops = ops
            .windows(4)
            .filter(|w| {
                w[0].starts_with("subsp,sp,#0x1,lsl#12")
                    && w[1] == "strxzr,[sp]"
                    && w[2] == "subsx15,x15,#0x1"
                    && w[3].starts_with("b.ne")
            })
            .count();
        assert_eq!(loops, 4, "{asm}");
    });
    assert_eq!(run.stdout, b"medium guard", "{run:?}");
    assert!(matches!(run.status.signal(), Some(10 | 11)), "{run:?}");
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn sync_wait_and_wake_interoperate_with_libsystem_on_the_low_word() {
    let prog = parse(
        r#"
        pub extern "C" fn wait_word(p: i64, expected: i64) eff { mem, sync, raw_mem, diverge } {
            sync.wait(p, 8, expected);
        }
        pub extern "C" fn wake_word(p: i64) eff { mem, sync, raw_mem } {
            sync.wake_one(p, 8);
        }
        "#,
    );
    let driver = r#"
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
#include "w.h"
extern int __ulock_wait(uint32_t, void *, uint64_t, uint32_t);
extern int __ulock_wake(uint32_t, void *, uint64_t);
static int64_t cells[] = {0, 0x180000001LL};
static _Atomic int release, done;
static void *generated_wait(void *p) {
    while (!release) wait_word((intptr_t)p, 0x280000001LL);
    done = 1;
    return NULL;
}
static void *native_wait(void *p) {
    int result;
    do {
        result = __ulock_wait(1, p, 0x80000001, 0);
    } while (result < 0 && (errno == EINTR || errno == EFAULT));
    done = result >= 0 ? 1 : -1;
    return NULL;
}
int main(void) {
    alarm(10);
    wake_word((intptr_t)cells);
    wait_word((intptr_t)cells, 1);
    pthread_t t;
    if (pthread_create(&t, NULL, generated_wait, cells)) return 1;
    while (__ulock_wake(1, &cells[1], 0) < 0) {
        if (errno != ENOENT && errno != EINTR) return 2;
    }
    release = 1;
    while (!done) wake_word((intptr_t)cells);
    if (pthread_join(t, NULL) || done != 1) return 3;
    done = 0;
    if (pthread_create(&t, NULL, native_wait, &cells[1])) return 4;
    while (!done) wake_word((intptr_t)cells);
    if (pthread_join(t, NULL) || done != 1) return 5;
    return cells[1] != 0x180000001LL;
}
"#;
    assert!(link_and_run(&prog, driver).is_empty());
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
const HELPERS: &str = r#"
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <math.h>
#include <string.h>
#include "w.h"
int8_t h_i8(int8_t x) { return (int8_t)(x - 100); }
int16_t h_i16(int16_t x) { return (int16_t)(x - 100); }
int32_t h_i32(int32_t x) { return (int32_t)(x - 100); }
uint8_t h_u8(uint8_t x) { return (uint8_t)(x + 200); }
uint16_t h_u16(uint16_t x) { return (uint16_t)(x + 200); }
uint32_t h_u32(uint32_t x) { return x + 200u; }
uint64_t h_u64(uint64_t x) { return x / 3; }
bool h_not(bool b) { return !b; }
float h_f32(float a, float b) { return a * 10.0f + b; }
int64_t h_many(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g,
               int64_t h, int8_t s0, bool s1, int16_t s2, int32_t s3, uint8_t s4, int64_t s5,
               uint16_t s6, uint32_t s7) {
    int64_t r = a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h;
    int64_t v[8] = {s0, s1, s2, s3, s4, s5, s6, s7};
    for (int i = 0; i < 8; i++) r = r * 31 + v[i];
    return r;
}
double h_fmany(float a, double b, float c, double d, float e, double f, float g, double h,
               float s0, double s1, float s2, float s3, double s4, int32_t n) {
    double v[14] = {a, b, c, d, e, f, g, h, s0, s1, s2, s3, s4, n};
    double r = 0;
    for (int i = 0; i < 14; i++) r = r * 3 + v[i];
    return r;
}
void h_bump(int32_t *p) { *p += 5; }
int64_t h_peek(const uint16_t *p) { return *p; }
int64_t h_sum(const uint8_t *p, size_t n) {
    int64_t r = 0;
    for (size_t i = 0; i < n; i++) r = r * 10 + p[i];
    return r;
}
int64_t h_tail(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g,
               const uint8_t *p, size_t n) {
    return a + b + c + d + e + f + g + h_sum(p, n) * 100;
}
static int64_t total;
void h_record(int64_t x) { total = total * 100 + x; }
int64_t h_total(void) { return total; }
"#;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn extern_calls_follow_the_apple_c_abi() {
    let prog = parse(
        r#"
        extern "C" {
            fn abs(x: i32) -> i32;
            fn labs(x: i64) -> i64;
            fn sqrt(x: f64) -> f64;
            fn sin(x: f64) -> f64;
            fn pow(x: f64, y: f64) -> f64;
            fn h_i8(x: i8) -> i8;
            fn h_i16(x: i16) -> i16;
            fn h_i32(x: i32) -> i32;
            fn h_u8(x: u8) -> u8;
            fn h_u16(x: u16) -> u16;
            fn h_u32(x: u32) -> u32;
            fn h_u64(x: u64) -> u64;
            fn h_not(b: bool) -> bool;
            fn h_f32(a: f32, b: f32) -> f32;
            fn h_many(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64,
                      s0: i8, s1: bool, s2: i16, s3: i32, s4: u8, s5: i64, s6: u16, s7: u32) -> i64;
            fn h_fmany(a: f32, b: f64, c: f32, d: f64, e: f32, f: f64, g: f32, h: f64,
                       s0: f32, s1: f64, s2: f32, s3: f32, s4: f64, n: i32) -> f64;
            fn h_bump(inout p: i32);
            fn h_peek(view p: u16) -> i64;
            fn h_sum(view s: Slice<u8>) -> i64;
            fn h_tail(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, view s: Slice<u8>) -> i64;
            fn h_record(x: i64);
            fn h_total() -> i64;
        }

        pub fn t_libc(a: i32, b: i64, x: f64, y: f64) -> f64 eff { ffi } {
            let p: i32 = abs(a);
            let q: i64 = labs(b);
            let r: f64 = sqrt(x) + sin(y) + pow(x, y);
            ret r + (p as f64) * 1000.0 + (q as f64) * 1000000.0;
        }
        pub fn t_i8(x: i8) -> i64 eff { ffi } { let r: i8 = h_i8(x); ret r as i64; }
        pub fn t_i16(x: i16) -> i64 eff { ffi } { let r: i16 = h_i16(x); ret r as i64; }
        pub fn t_i32(x: i32) -> i64 eff { ffi } { let r: i32 = h_i32(x); ret r as i64; }
        pub fn t_u8(x: u8) -> i64 eff { ffi } { let r: u8 = h_u8(x); ret r as i64; }
        pub fn t_u16(x: u16) -> i64 eff { ffi } { let r: u16 = h_u16(x); ret r as i64; }
        pub fn t_u32(x: u32) -> i64 eff { ffi } { let r: u32 = h_u32(x); ret r as i64; }
        pub fn t_u64(x: u64) -> u64 eff { ffi } { ret h_u64(x); }
        pub fn t_not(b: bool) -> bool eff { ffi } { ret h_not(b); }
        pub fn t_f32(a: f32, b: f32) -> f32 eff { ffi } { ret h_f32(a, b); }
        pub fn t_many(n: i64, small: i8, flag: bool, big: u32) -> i64 eff { ffi } {
            let s2: i16 = 0 - 3;
            let s3: i32 = 0 - 4;
            let s4: u8 = 250;
            let s6: u16 = 65000;
            ret h_many(n, 2, 3, 4, 5, 6, 7, 8, small, flag, s2, s3, s4, n, s6, big);
        }
        pub fn t_fmany(x: f32, y: f64, n: i32) -> f64 eff { ffi } {
            ret h_fmany(x, y, x, y, x, y, x, y, x, y, x, x, y, n);
        }
        pub fn t_refs(start: i32) -> i64 eff { ffi } {
            let v: i32 = start;
            h_bump(v);
            h_bump(v);
            let w: u16 = 40000;
            let seen: i64 = h_peek(w);
            ret (v as i64) * 100000 + seen;
        }
        pub fn t_slices(k: u8) -> i64 eff { ffi } {
            let arr: [u8; 4] = [1, 2, 3, k];
            let s: Slice<u8> = slice.from_array(arr, 0, 4);
            h_record(7);
            h_record(9);
            let a: i64 = h_sum(s);
            let b: i64 = h_tail(1, 2, 3, 4, 5, 6, 7, s);
            ret a * 1000000000 + b * 10000 + h_total();
        }
    "#,
    );
    let driver = format!(
        "{HELPERS}{}",
        r#"
#define EQ(a, b) do { if ((a) != (b)) { printf("line %d: %.17g != %.17g\n", __LINE__, (double)(a), (double)(b)); return 1; } } while (0)
int main(void) {
    volatile int32_t a = -17; volatile int64_t b = -23; volatile double x = 2.25, y = 1.5;
    EQ(t_libc(a, b, x, y), sqrt(x) + sin(y) + pow(x, y) + 17 * 1000.0 + 23 * 1000000.0);
    EQ(t_i8(-100), (int64_t)(int8_t)(-200));
    EQ(t_i16(-32700), (int64_t)(int16_t)(-32800));
    EQ(t_i32(INT32_MIN + 5), (int64_t)(int32_t)((uint32_t)INT32_MIN + 5u - 100u));
    EQ(t_u8(200), 144);
    EQ(t_u16(65400), 64);
    EQ(t_u32(4294967200u), 104);
    EQ(t_u64(UINT64_MAX), UINT64_MAX / 3);
    EQ(t_not(true), false);
    EQ(t_not(false), true);
    EQ(t_f32(1.5f, 0.25f), 15.25f);
    EQ(t_many(11, -5, true, 4000000000u), h_many(11, 2, 3, 4, 5, 6, 7, 8, -5, true, -3, -4, 250, 11, 65000, 4000000000u));
    EQ(t_fmany(1.25f, -3.5, -9), h_fmany(1.25f, -3.5, 1.25f, -3.5, 1.25f, -3.5, 1.25f, -3.5, 1.25f, -3.5, 1.25f, 1.25f, -3.5, -9));
    EQ(t_refs(-20), -10 * 100000 + 40000);
    EQ(t_slices(4), 1234LL * 1000000000 + (28 + 123400) * 10000LL + 709);
    return 0;
}
"#
    );
    link_and_run(&prog, &driver);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn c_calls_exported_extern_c_functions() {
    let prog = parse(
        r#"
        pub struct Pair { a: i64 = 0, b: i64 = 0 }

        pub extern "C" fn w_narrow(a: i8, b: u8, c: i16, d: u16, e: i32, f: u32, g: bool) -> i64 {
            let r: i64 = (a as i64) + (b as i64) * 1000 + (c as i64) * 1000000;
            let s: i64 = (d as i64) + (e as i64) + (f as i64);
            let t: i64 = 0; if g { t = 1; }
            ret r + s * 7 + t * 1000000000000;
        }
        pub extern "C" fn w_stack(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64,
                                  s0: i8, s1: bool, s2: i16, s3: i32, s4: u8, s5: i64, s6: u16, s7: u32) -> i64 {
            let r: i64 = a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8;
            let t: i64 = 0; if s1 { t = 1; }
            ret r * 1000000 + (s0 as i64) + t * 10 + (s2 as i64) * 100 + (s3 as i64) * 1000
                + (s4 as i64) * 3 + s5 * 5 + (s6 as i64) * 7 + (s7 as i64) * 11;
        }
        pub extern "C" fn w_float(a: f32, b: f64, c: f32, d: f64, e: f32, f: f64, g: f32, h: f64,
                                  i: f32, j: f64, k: f32) -> f64 {
            ret (a as f64) + b * 2.0 + (c as f64) * 4.0 + d * 8.0 + (e as f64) * 16.0 + f * 32.0
                + (g as f64) * 64.0 + h * 128.0 + (i as f64) * 256.0 + j * 512.0 + (k as f64) * 1024.0;
        }
        pub extern "C" fn w_half(x: f32) -> f32 { ret x / 2.0; }
        pub extern "C" fn w_nan(x: f64) -> bool { ret x != x; }
        pub extern "C" fn w_refs(view a: i32, inout b: i16) { b = b; }
        pub extern "C" fn w_swap(inout p: Pair) { let t: i64 = p.a; p.a = p.b; p.b = t; }
        pub extern "C" fn w_sum(view s: Slice<u8>) -> i64 {
            let total: i64 = 0;
            let i: i64 = 0;
            while i < s.len { total = total * 10 + slice.load_u8(s, i); i = i + 1; }
            ret total;
        }
        pub extern "C" fn w_tail(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, view s: Slice<u8>) -> i64 {
            ret a + b + c + d + e + f + g + w_sum(s) * 100;
        }
        pub fn p_mix(x: f64, n: i8, y: f32) -> f64 { ret x + (n as f64) + (y as f64); }
    "#,
    );
    let driver = r#"
#include <stdio.h>
#include "w.h"
#define EQ(a, b) do { if ((a) != (b)) { printf("line %d: %.17g != %.17g\n", __LINE__, (double)(a), (double)(b)); return 1; } } while (0)
int main(void) {
    EQ(w_narrow(-3, 250, -300, 60000, -70000, 4000000000u, true),
       -3 + 250 * 1000 + -300 * 1000000LL + (60000 - 70000 + 4000000000LL) * 7 + 1000000000000LL);
    EQ(w_stack(1, 2, 3, 4, 5, 6, 7, 8, -5, true, -3, -4, 250, 11, 65000, 4000000000u),
       204LL * 1000000 - 5 + 10 - 300 - 4000 + 750 + 55 + 455000 + 44000000000LL);
    EQ(w_float(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11),
       1 + 4 + 12 + 32 + 80 + 192 + 448 + 1024 + 2304 + 5120 + 11264);
    EQ(w_half(3.5f), 1.75f);
    EQ(w_nan(__builtin_nan("")), true);
    EQ(w_nan(1.0), false);
    int32_t a = 9; int16_t b = -9; w_refs(&a, &b); EQ(b, -9);
    Pair p = {1, 2}; w_swap(&p); EQ(p.a, 2); EQ(p.b, 1);
    uint8_t bytes[4] = {1, 2, 3, 4};
    EQ(w_sum(bytes, 4), 1234);
    EQ(w_tail(1, 2, 3, 4, 5, 6, 7, bytes, 4), 28 + 123400);
    EQ(p_mix(0.5, -2, 0.25f), -1.25);
    return 0;
}
"#;
    link_and_run(&prog, driver);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn source_programs_match_the_interpreter() {
    let src = r#"
        extern "C" { fn h_record(x: i64); fn h_total() -> i64; }

        struct All { a: i8 = 0, b: u8 = 0, c: i16 = 0, d: u16 = 0, e: i32 = 0, f: u32 = 0,
                     g: i64 = 0, h: u64 = 0, i: usize = 0, j: f32 = 0.0, k: f64 = 0.0, l: bool = false }
        struct Res { id: i64 = 0 }
        drop Res(self) eff { ffi } { h_record(self.id); }
        struct Pair<A, B> { x: A, y: B }
        enum Num { F(f32) = 1, S(i8) = 2, D(f64) = 3, N = 4 }

        fn weigh(v: All) -> f64 {
            let flag: i64 = 0;
            if v.l { flag = 1; }
            let r: f64 = (v.a as f64) + (v.b as f64) + (v.c as f64) + (v.d as f64) + (v.e as f64);
            r = r + (v.f as f64) + (v.g as f64) + (v.h as f64) + (v.i as f64);
            ret r + (v.j as f64) + v.k + (flag as f64);
        }
        fn mutate(inout v: All) {
            v.a = 0 - 8; v.c = 0 - 16; v.e = 0 - 32; v.j = v.j * 3.0; v.k = -v.k; v.l = !v.l;
        }
        fn make(n: i8) -> All {
            let v = All { a: n, b: 200, c: 300, d: 60000, e: 100000, f: 4000000000, g: 5, h: 6, i: 7, j: 1.5, k: 2.25, l: true };
            ret v;
        }
        pub fn t_aggregates(n: i8) -> f64 {
            let v = make(n);
            let before: f64 = weigh(v);
            mutate(v);
            ret before * 1000.0 + weigh(v);
        }

        pub fn t_arrays(x: i8, i: i64) -> f64 {
            let a: [i8; 3] = [x, 0 - 2, 127];
            let b: [i16; 3] = [0 - 300, 2, 32000];
            let c: [u16; 3] = [1, 65000, 3];
            let d: [i32; 3] = [0 - 70000, 2, 3];
            let e: [u32; 3] = [4000000000, 2, 3];
            let f: [u64; 3] = [1, 2, 3];
            let g: [f32; 3] = [0.5, 1.25, -2.0];
            let h: [f64; 3] = [1.0e10, 2.5, -3.5];
            let k: [bool; 3] = [true, false, true];
            let j: i64 = i;
            let r: f64 = 0.0;
            while j < 3 {
                r = r * 2.0 + (a[j] as f64) + (b[j] as f64) + (c[j] as f64) + (d[j] as f64);
                r = r + (e[j] as f64) + (f[j] as f64) + (g[j] as f64) + h[j];
                if k[j] { r = r + 0.125; }
                j = j + 1;
            }
            ret r;
        }

        fn bump_i8(inout x: i8) { x = wrapping_add(x, 100); }
        fn bump_u16(inout x: u16) { x = wrapping_sub(x, 1); }
        fn bump_f32(inout x: f32) { x = x + 0.5; }
        fn flip(inout x: bool) { x = !x; }
        pub fn t_inout(a: i8, b: u16, c: f32) -> f64 {
            let p: i8 = a;
            let q: u16 = b;
            let r: f32 = c;
            let s: bool = false;
            bump_i8(p); bump_i8(p); bump_u16(q); bump_f32(r); flip(s);
            let t: f64 = 0.0;
            if s { t = 1000000.0; }
            ret (p as f64) * 100000000.0 + (q as f64) * 10.0 + (r as f64) + t;
        }

        fn wide(a: i64, b: f64, c: i8, d: f32, e: u16, f: f64, g: i32, h: f32, i: i64, j: f64,
                k: u8, l: f32, m: i16, n: f64, o: u32, p: f64, q: bool, r: f32, s: i8, t: i16, u: f64) -> f64 {
            let v: f64 = (a as f64) + b * 3.0 + (c as f64) * 5.0 + (d as f64) * 7.0 + (e as f64) * 11.0;
            v = v + f * 13.0 + (g as f64) * 17.0 + (h as f64) * 19.0 + (i as f64) * 23.0 + j * 29.0;
            v = v + (k as f64) * 31.0 + (l as f64) * 37.0 + (m as f64) * 41.0 + n * 43.0 + (o as f64) * 47.0;
            v = v + p * 53.0 + (r as f64) * 59.0 + (s as f64) * 61.0 + (t as f64) * 67.0 + u * 71.0;
            if q { v = v + 0.5; }
            ret v;
        }
        pub fn t_wide(a: i64, b: f64, c: i8, d: f32) -> f64 {
            ret wide(a, b, c, d, 9, b, 0 - 9, d, a, b, 250, d, 0 - 1000, b, 4000000000, b, true, d, c, 0 - 2, b);
        }

        pub fn t_nan(x: f64, y: f64) -> i64 {
            let r: i64 = 0;
            if x == y { r = r + 1; }
            if x != y { r = r + 2; }
            if x < y { r = r + 4; }
            if x <= y { r = r + 8; }
            if x > y { r = r + 16; }
            if x >= y { r = r + 32; }
            if !(x < y) { r = r + 64; }
            ret r;
        }

        pub fn t_loop(n: i64, x: f32) -> f32 {
            let acc: f32 = 0.0;
            let other: f32 = 1.0;
            let i: i64 = 0;
            while i < n {
                let tmp: f32 = acc;
                acc = other + x;
                other = tmp * 0.5;
                i = i + 1;
            }
            ret acc - other;
        }

        pub fn t_unsigned(a: u64, b: u64, c: u32) -> u64 {
            let r: u64 = a / b;
            r = wrapping_add(wrapping_mul(r, 31), a % b);
            r = wrapping_add(wrapping_mul(r, 31), min(a, b));
            r = wrapping_add(wrapping_mul(r, 31), max(a, b));
            r = wrapping_add(wrapping_mul(r, 31), sat_sub(a, b));
            r = wrapping_add(wrapping_mul(r, 31), sat_sub(b, a));
            r = wrapping_add(wrapping_mul(r, 31), a >> 3);
            if a > b { r = wrapping_add(r, 1); }
            if a < b { r = wrapping_add(r, 2); }
            let w: u32 = wrapping_mul(c, c);
            ret wrapping_add(wrapping_mul(r, 31), w as u64);
        }

        fn scoped(k: i64) -> i64 eff { ffi } {
            let a = Res { id: k };
            let b = Res { id: k + 1 };
            if k > 3 { ret a.id; }
            ret b.id;
        }
        pub fn t_drops(k: i64) -> i64 eff { ffi } {
            let first: i64 = scoped(k);
            let second: i64 = scoped(k + 10);
            ret h_total() * 1000 + first * 100 + second;
        }

        fn val(n: Num) -> f64 {
            ret match n {
                Num::F(x) => x as f64,
                Num::S(y) => (y as f64) * 10.0,
                Num::D(z) => z,
                Num::N => -1.0
            };
        }
        pub fn t_enum(a: f32, b: i8, c: f64) -> f64 {
            ret val(Num::F(a)) + val(Num::S(b)) * 1000.0 + val(Num::D(c)) * 1000000.0 + val(Num::N);
        }

        fn id<T>(x: T) -> T { ret x; }
        pub fn t_generic(a: f64, b: u16) -> f64 {
            let p = Pair<f64, u16> { x: a, y: b };
            let q = id(p);
            ret q.x + (id(q.y) as f64);
        }
    "#;
    let f = |v: f64| v.to_bits() as i64;
    let s = |v: f32| v.to_bits() as i64;
    let nan = f(f64::NAN);
    type Case = (
        &'static str,
        &'static str,
        &'static [&'static str],
        Vec<Vec<i64>>,
    );
    let cases: Vec<Case> = vec![
        (
            "t_aggregates",
            "double",
            &["int8_t"],
            vec![vec![-5], vec![100]],
        ),
        (
            "t_arrays",
            "double",
            &["int8_t", "int64_t"],
            vec![vec![-128, 0], vec![5, 1]],
        ),
        (
            "t_inout",
            "double",
            &["int8_t", "uint16_t", "float"],
            vec![vec![100, 0, s(2.25)], vec![-7, 9, s(-1.0)]],
        ),
        (
            "t_wide",
            "double",
            &["int64_t", "double", "int8_t", "float"],
            vec![vec![3, f(1.5), -4, s(0.25)]],
        ),
        (
            "t_nan",
            "int64_t",
            &["double", "double"],
            vec![
                vec![nan, f(1.0)],
                vec![f(1.0), nan],
                vec![nan, nan],
                vec![f(1.0), f(2.0)],
                vec![f(2.0), f(2.0)],
                vec![f(0.0), f(-0.0)],
            ],
        ),
        (
            "t_loop",
            "float",
            &["int64_t", "float"],
            vec![vec![0, s(1.0)], vec![7, s(3.5)]],
        ),
        (
            "t_unsigned",
            "uint64_t",
            &["uint64_t", "uint64_t", "uint32_t"],
            vec![
                vec![-1, 3, 70000],
                vec![5, -9, 3],
                vec![i64::MIN, i64::MAX, -1],
            ],
        ),
        ("t_drops", "int64_t", &["int64_t"], vec![vec![1], vec![5]]),
        (
            "t_enum",
            "double",
            &["float", "int8_t", "double"],
            vec![vec![s(1.5), -3, f(2.5)]],
        ),
        (
            "t_generic",
            "double",
            &["double", "uint16_t"],
            vec![vec![f(0.5), 65535]],
        ),
    ];

    let prog = parse(src);
    let module = lower_object(&prog);

    let mut driver = String::from(
        "#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n#include <string.h>\n\
         static int64_t total;\nvoid h_record(int64_t x){total=total*100+x;}\nint64_t h_total(void){return total;}\n\
         static float f32(uint64_t b){float f;uint32_t w=(uint32_t)b;memcpy(&f,&w,4);return f;}\n\
         static double f64(uint64_t b){double d;memcpy(&d,&b,8);return d;}\n",
    );
    let mut main = String::from("int main(void){\n");
    let mut expected = Vec::new();
    for (name, ret, params, inputs) in &cases {
        driver.push_str(&format!("{ret} {name}({});\n", params.join(",")));
        for input in inputs {
            let log = std::rc::Rc::new(std::cell::Cell::new(0i64));
            let mut hosts = word_ir_interp::HostRegistry::new();
            let w = log.clone();
            hosts.register("h_record", move |_, a| {
                w.set(w.get() * 100 + a[0]);
                Ok(0)
            });
            let r = log.clone();
            hosts.register("h_total", move |_, _| Ok(r.get()));
            let out = word_ir_interp::interpret_fn_with_hosts(&module, name, input, &hosts)
                .unwrap_or_else(|e| panic!("{name}{input:?}: {e}"));
            let word_ir_interp::InterpVal::Scalar(want) = out.ret else {
                panic!("{name}: scalar expected")
            };
            expected.push((format!("{name}{input:?}"), want));
            let args: Vec<String> = params
                .iter()
                .zip(input)
                .map(|(&t, &v)| match t {
                    "float" => format!("f32({}ull)", v as u64),
                    "double" => format!("f64({}ull)", v as u64),
                    _ => format!("({t}){}ull", v as u64),
                })
                .collect();
            main.push_str(&format!(
                "{{ total=0; {ret} r={name}({}); uint64_t b=0; memcpy(&b,&r,sizeof r); printf(\"%llu\\n\",(unsigned long long)b); }}\n",
                args.join(",")
            ));
        }
    }
    driver.push_str(&main);
    driver.push_str("return 0;}\n");

    let out = link_and_run(&prog, &driver);
    let got: Vec<i64> = out
        .lines()
        .map(|l| l.parse::<u64>().unwrap() as i64)
        .collect();
    assert_eq!(got.len(), expected.len());
    for (g, (label, want)) in got.iter().zip(&expected) {
        assert_eq!(g, want, "{label}");
    }
}

#[test]
fn elf_accepts_float_narrow_and_stack_argument_programs() {
    let prog = parse(
        r#"
        fn wide(a: f64, b: f64, c: f64, d: f64, e: f64, f: f64, g: f64, h: f64, i: f32,
                p: i8, q: i8, r: i8, s: i8, t: i8, u: i8, v: i8, w: i8, x: u16) -> f64 {
            ret a + h + (i as f64) + (p as f64) + (x as f64) + b + c + d + e + f + g
                + (q as f64) + (r as f64) + (s as f64) + (t as f64) + (u as f64)
                + (v as f64) + (w as f64);
        }
        fn main() -> i64 {
            let v: f64 = wide(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.5, 1, 2, 3, 4, 5, 6, 7, 8, 9);
            ret v as i64;
        }
    "#,
    );
    let elf = compile_to_elf_arm64_bytes(&prog).expect("elf codegen");
    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(elf, compile_to_elf_arm64_bytes(&prog).expect("second run"));
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn shifted_add_and_indexed_load_keep_the_original_operands() {
    let prog = parse(
        r#"
        pub extern "C" fn pick(view s: Slice<i64>, base: i64, delta: i64) -> i64 {
            let i = base + (delta >> 1);
            ret wrapping_add(s[i], base);
        }
        pub extern "C" fn pick_float(view s: Slice<f32>, i: i64) -> f32 { ret s[i]; }
        pub extern "C" fn pick_double(view s: Slice<f64>, i: i64) -> f64 { ret s[i]; }
        pub extern "C" fn shared(a: i64, b: i64) -> i64 {
            let half = b >> 1;
            ret wrapping_add(a, half) ^ half;
        }
        pub extern "C" fn signed_sum(a: i64, b: i64) -> i64 {
            ret wrapping_add(a >> 2, b >> 1);
        }
        pub extern "C" fn unsigned_sum(a: u64, b: u64) -> u64 {
            ret wrapping_add(a >> 2, b >> 1);
        }
        "#,
    );
    let driver = r#"
#include "w.h"
int main(void) {
    float floats[] = {-1.5f, 2.25f, -3.75f};
    double doubles[] = {-2.125, 1.25, 9.875};
    for (int i = 0; i < 3; i++) {
        if (pick_float(floats, 3, i) != floats[i]) return 5;
        if (pick_double(doubles, 3, i) != doubles[i]) return 6;
    }
    int64_t words[] = {-17, 19, 23, -29, 31, -37, 41, 43};
    for (int base = 0; base < 4; base++) {
        for (int delta = 0; delta < 10; delta++) {
            int half = delta / 2;
            if (pick(words, 8, base, delta) != words[base + half] + base) return 1;
            if (shared(base, delta) != ((base + half) ^ half)) return 2;
        }
    }
    if (signed_sum(-9, -3) != -5) return 3;
    uint64_t high = UINT64_C(1) << 63;
    if (unsigned_sum(high, high) != (high >> 2) + (high >> 1)) return 4;
    return 0;
}
"#;
    assert!(link_and_run(&prog, driver).is_empty());
    let artifact =
        word_codegen_aarch64::compile_ir_to_object_artifact(&lower_object(&prog)).unwrap();
    let words = artifact.code.as_chunks::<4>().0;
    let opcodes: Vec<_> = words.iter().copied().map(u32::from_le_bytes).collect();
    assert!(opcodes.iter().any(|w| w & 0xFFFF_FC00 == 0x9342_FC00));
    assert!(opcodes.iter().any(|w| w & 0xFFFF_FC00 == 0xD342_FC00));
    assert!(opcodes.iter().any(|w| w & 0xFFE0_FC00 == 0x8B80_0400));
    assert!(opcodes.iter().any(|w| w & 0xFFE0_FC00 == 0x8B40_0400));
    assert!(opcodes.iter().any(|w| w & 0xFFE0_FC00 == 0xF860_7800));
    assert!(opcodes.iter().any(|w| w & 0xFFE0_FC00 == 0xBC60_7800));
    assert!(opcodes.iter().any(|w| w & 0xFFE0_FC00 == 0xFC60_7800));
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn conditional_updates_and_swaps_use_parallel_selects() {
    let prog = parse(
        r#"
        pub extern "C" fn bounds(a: i64, b: i64, mid: i64, key: i64) -> i64 {
            let lo = a;
            let hi = b;
            if mid < key { lo = wrapping_add(mid, 1); } else { hi = mid; }
            ret wrapping_add(wrapping_mul(lo, 101), hi);
        }
        pub extern "C" fn exchange(a: i64, b: i64, flag: i64) -> i64 {
            let left = a;
            let right = b;
            if flag < 0 { left = b; right = a; }
            ret wrapping_add(wrapping_mul(left, 101), right);
        }
        "#,
    );
    let driver = r#"
#include "w.h"
int main(void) {
    for (int m = -6; m <= 6; m++) {
        for (int k = -8; k <= 8; k++) {
            if (bounds(-7, 7, m, k) != (m < k ? (m + 1) * 101 + 7 : -707 + m)) return 1;
            if (exchange(m, k, m) != (m < 0 ? k * 101 + m : m * 101 + k)) return 2;
        }
    }
    return 0;
}
"#;
    assert!(link_and_run(&prog, driver).is_empty());
    let artifact =
        word_codegen_aarch64::compile_ir_to_object_artifact(&lower_object(&prog)).unwrap();
    let words = artifact.code.as_chunks::<4>().0;
    let opcodes: Vec<_> = words.iter().copied().map(u32::from_le_bytes).collect();
    assert!(opcodes.iter().any(|w| w & 0xFFE0_0C00 == 0x9A80_0400));
    assert!(opcodes.iter().all(|w| w >> 24 != 0x54));
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn live_registers_survive_aligned_c_calls_with_repeated_arguments() {
    let prog = parse(
        r#"
        extern "C" fn probe(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64,
                            i: i64, j: i64, x: f64, y: f64, z: f64) -> i64;
        pub extern "C" fn keep(n: i64, bits: f64, x: f64) -> f64 eff { ffi } {
            let k = probe(n, n, n, n, n, n, n, n, n, 4095, x, x, x);
            if k != n { ret 1.0; }
            if x < 0.0 { ret -bits; }
            ret bits;
        }
        pub extern "C" fn keep32(n: i64, bits: f32, x: f64) -> f32 eff { ffi } {
            let k = probe(n, n, n, n, n, n, n, n, n, 4095, x, x, x);
            if k != n { ret 1.0; }
            ret -bits;
        }
        "#,
    );
    let driver = r#"
#include <stdint.h>
#include <string.h>
#include "w.h"
int64_t probe(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t f, int64_t g,
              int64_t h, int64_t i, int64_t j, double x, double y, double z) {
    uintptr_t sp;
    __asm__ volatile("mov %0, sp" : "=r"(sp));
    if ((sp & 15) || j != 4095 || x != y || y != z) return 0;
    if (a != b || b != c || c != d || d != e || e != f || f != g || g != h || h != i) return 0;
    __asm__ volatile("movi v0.16b, #0\n movi v1.16b, #0\n movi v2.16b, #0" ::: "v0", "v1", "v2");
    return i;
}
int main(void) {
    const uint64_t inputs[] = {0x8000000000000000ULL, 0x7ff8000000000123ULL, 0x7ff0000000000456ULL};
    for (int i = 0; i < 3; i++) {
        double bits;
        uint64_t got;
        memcpy(&bits, inputs+i, 8);
        double r = keep(23, bits, 3.5);
        memcpy(&got, &r, 8);
        if (got != inputs[i]) return 1;
        r = keep(23, bits, -3.5);
        memcpy(&got, &r, 8);
        if (got != (inputs[i] ^ (1ULL << 63))) return 2;
    }
    uint32_t payload = 0x7f800123;
    float bits;
    memcpy(&bits, &payload, 4);
    float r = keep32(37, bits, 3.5);
    uint32_t got;
    memcpy(&got, &r, 4);
    return got == (payload ^ (1U << 31)) ? 0 : 3;
}
"#;
    assert!(link_and_run(&prog, driver).is_empty());
}
