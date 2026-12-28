use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

use word_ast::ast::Program;
use word_codegen_x64::CodegenX64;
use word_ir::*;
use word_ir_interp::{
    interpret_entry, interpret_fn, interpret_fn_with_hosts, HostRegistry, InterpVal,
};
use word_ir_lower::{compile_to_ir, LowerOptions};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn compile_to_elf_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    CodegenX64::compile_ir_to_elf_bytes(&module)
}

fn compile_to_elf_object_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(
        program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )?;
    CodegenX64::compile_ir_to_elf_object_bytes(&module)
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {:?}\n{}", e, src))
}

fn module_of(src: &str) -> IrModule {
    compile_to_ir(
        &parse(src),
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap_or_else(|e| panic!("lower: {}\n{}", e, src))
}

struct Toolchain {
    lld: PathBuf,
}

fn work_dir() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "word-x64-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir(&dir).expect("create work dir");
    dir
}

fn run_elf(exe: &[u8]) -> Option<(i32, Vec<u8>)> {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        use std::os::unix::fs::PermissionsExt;
        let dir = work_dir();
        let path = dir.join("t");
        std::fs::write(&path, exe).expect("write ELF");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o700)).expect("chmod");
        let mut attempts = 0u8;
        let out = loop {
            match Command::new(&path).output() {
                Ok(out) => break out,
                Err(err)
                    if (err.kind() == std::io::ErrorKind::ExecutableFileBusy
                        || err.raw_os_error() == Some(26))
                        && attempts < 20 =>
                {
                    attempts += 1;
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(err) => panic!("run ELF: {err:?}"),
            }
        };
        std::fs::remove_dir_all(dir).expect("cleanup");
        return Some((out.status.code()?, out.stdout));
    }
    let mut child = Command::new("docker")
        .args([
            "run",
            "--rm",
            "-i",
            "--pull=never",
            "--network",
            "none",
            "alpine",
        ])
        .args(["sh", "-c", "cat >/tmp/t && chmod +x /tmp/t && /tmp/t"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(exe).ok()?;
    let out = child.wait_with_output().ok()?;
    Some((out.status.code()?, out.stdout))
}

#[path = "fixtures/popcount.rs"]
mod popcount;

#[path = "fixtures/memcopy.rs"]
mod memcopy;

#[test]
fn memcopy_preserves_overlap_and_guards() {
    let module = memcopy::module();
    assert_eq!(interpret_entry(&module).unwrap().ret, InterpVal::Scalar(0));
    let elf = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    assert!(elf.windows(2).any(|w| w == [0x0f, 0x6f]));
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert_eq!(run_elf(&elf), Some((0, Vec::new())));
    }
}

#[test]
fn popcount_preserves_live_inputs() {
    let module = popcount::module();
    let elf = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    let baseline = popcount::without_popcnt(&elf);
    let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
    let raw = CodegenX64::compile_ir_to_baremetal_bytes(&module).unwrap();
    for image in [object, raw] {
        assert!(!image.windows(2).any(|w| w == [0x0f, 0xb8]));
        assert!(image.windows(4).any(|w| w == [0x48, 0xc1, 0xe8, 56]));
    }
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert_eq!(run_elf(&elf), Some((42, Vec::new())));
        assert_eq!(run_elf(&baseline), Some((42, Vec::new())));
    }
}

#[test]
fn strided_loads_preserve_the_accumulator_and_live_indices() {
    let module = module_of(include_str!("fixtures/strided.word"));
    assert_eq!(interpret_entry(&module).unwrap().ret, InterpVal::Scalar(42));
    let elf = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert_eq!(run_elf(&elf), Some((42, Vec::new())));
    }
}

#[test]
fn packed_slice_loops_match_scalar_ir() {
    let module = module_of(include_str!("fixtures/packed.word"));
    let plans = module
        .functions
        .iter()
        .flat_map(word_ir::simd::plans)
        .flatten();
    assert_eq!(plans.count(), 6);
    assert_eq!(interpret_entry(&module).unwrap().ret, InterpVal::Scalar(42));
    let elf = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    assert!(elf.windows(4).any(|w| w == [0x66, 0x0f, 0x66, 0xd1]));
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert_eq!(run_elf(&elf), Some((42, Vec::new())));
    }
}

#[test]
fn sync_wait_and_wake_use_private_futexes() {
    let prog = parse(
        r#"
        fn worker(p: i64) -> i64 eff { mem, sync, raw_mem, diverge } {
            while atomic.load(p, 8) == 4294967297 { sync.wait(p, 8, 1); }
            atomic.store(p, 0, 42);
            sync.wake_one(p, 0);
            ret 7;
        }
        fn main() -> i64 eff { mem, sync, raw_mem, diverge, os, thread } {
            let _ = os.syscall6(37, 10, 0, 0, 0, 0, 0);
            let p = mem.alloc(16);
            atomic.store(p, 0, 0);
            atomic.store(p, 8, 4294967297);
            sync.wake_one(p, 8);
            sync.wait(p, 8, 2);
            let h = thread.spawn(worker, p);
            let woken = 0;
            while woken == 0 { woken = os.syscall6(202, p + 8, 129, 1, 0, 0, 0); }
            if woken != 1 { ret 1; }
            atomic.store(p, 8, 3);
            sync.wake_one(p, 8);
            while atomic.load(p, 0) == 0 { sync.wait(p, 0, 0); }
            let result = thread.join(h) + atomic.load(p, 0);
            mem.free(p, 16);
            ret result;
        }
        "#,
    );
    let elf = compile_to_elf_bytes(&prog).unwrap();
    for prefix in [
        &[0x89, 0xd2, 0xbe, 128][..],
        &[0xba, 1, 0, 0, 0, 0xbe, 129][..],
    ] {
        let mut seq = prefix.to_vec();
        seq.extend([0, 0, 0, 0x45, 0x31, 0xd2, 0xb8, 202, 0, 0, 0, 0x0f, 0x05]);
        assert!(elf.windows(seq.len()).any(|w| w == seq));
    }
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        assert_eq!(run_elf(&elf), Some((49, Vec::new())));
    }
}

fn find_toolchain() -> Result<Toolchain, String> {
    let sysroot = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .map_err(|e| format!("rustc: {}", e))?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot.stdout).trim());
    let lld = std::fs::read_dir(sysroot.join("lib/rustlib"))
        .map_err(|e| format!("rustlib: {}", e))?
        .flatten()
        .map(|d| d.path().join("bin/gcc-ld/ld.lld"))
        .find(|p| p.exists())
        .ok_or("rust-lld not found")?;
    let probe = compile_to_elf_bytes(&parse("fn main() -> i64 { ret 42; }"))?;
    match run_elf(&probe) {
        Some((42, _)) => Ok(Toolchain { lld }),
        other => Err(format!(
            "docker (alpine, x86_64 emulation) unavailable: {:?}",
            other.map(|o| o.0)
        )),
    }
}

fn toolchain() -> Option<&'static Toolchain> {
    static TOOLS: OnceLock<Result<Toolchain, String>> = OnceLock::new();
    match TOOLS.get_or_init(find_toolchain) {
        Ok(t) => Some(t),
        Err(e) => {
            let _ = writeln!(
                std::io::stderr(),
                "SKIPPED x86_64 execution test (no evidence produced): {}",
                e
            );
            None
        }
    }
}

fn run_checked(cmd: &mut Command) {
    let out = cmd.output().expect("spawn");
    assert!(
        out.status.success(),
        "{:?}\n{}",
        cmd,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn link_and_run(tools: &Toolchain, object: &[u8], c_src: &str) -> (i32, Vec<u8>) {
    let dir = work_dir();
    let word_o = dir.join("word.o");
    let c_file = dir.join("h.c");
    let c_o = dir.join("h.o");
    let exe = dir.join("t");
    std::fs::write(&word_o, object).expect("write object");
    std::fs::write(&c_file, c_src).expect("write harness");
    run_checked(
        Command::new("clang")
            .args(["-target", "x86_64-unknown-linux-gnu", "-ffreestanding"])
            .args([
                "-fno-stack-protector",
                "-fno-builtin",
                "-fno-omit-frame-pointer",
            ])
            .args(["-O1", "-c"])
            .arg(&c_file)
            .arg("-o")
            .arg(&c_o),
    );
    run_checked(
        Command::new(&tools.lld)
            .args(["-static", "-o"])
            .arg(&exe)
            .arg(&c_o)
            .arg(&word_o),
    );
    let bytes = std::fs::read(&exe).expect("read exe");
    let result = run_elf(&bytes).expect("run linked harness");
    let _ = std::fs::remove_dir_all(&dir);
    result
}

const PRELUDE: &str = r#"
typedef unsigned long u64;
static void sys_write(const char *p, long n) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(1L), "D"(1L), "S"(p), "d"(n) : "rcx", "r11", "memory");
}
__attribute__((noreturn)) static void sys_exit(long c) {
    __asm__ volatile("syscall" :: "a"(60L), "D"(c));
    __builtin_unreachable();
}
void put(u64 v) {
    char b[17];
    for (int i = 15; i >= 0; i--) { b[i] = "0123456789abcdef"[v & 15]; v >>= 4; }
    b[16] = '\n';
    sys_write(b, 17);
}
static inline double d64(u64 v) { union { u64 i; double f; } u; u.i = v; return u.f; }
static inline float f32_(u64 v) { union { unsigned i; float f; } u; u.i = (unsigned)v; return u.f; }
static inline u64 bd(double f) { union { u64 i; double f; } u; u.f = f; return u.i; }
static inline u64 bf(float f) { union { unsigned i; float f; } u; u.i = 0; u.f = f; return u.i; }
#define CHECK_ALIGN() do { if ((u64)__builtin_frame_address(0) & 15) sys_exit(99); } while (0)
"#;

fn c_program(decls: &str, body: &str) -> String {
    format!(
        "{}\n{}\n__attribute__((force_align_arg_pointer)) void _start(void) {{\n{}\nsys_exit(0);\n}}\n",
        PRELUDE, decls, body
    )
}

fn hex_lines(out: &[u8]) -> Vec<u64> {
    String::from_utf8_lossy(out)
        .lines()
        .map(|l| u64::from_str_radix(l, 16).unwrap_or_else(|_| panic!("bad line {:?}", l)))
        .collect()
}

#[derive(Clone, Copy, PartialEq)]
enum Ty {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
}

const INTS: [Ty; 9] = [
    Ty::I8,
    Ty::I16,
    Ty::I32,
    Ty::I64,
    Ty::U8,
    Ty::U16,
    Ty::U32,
    Ty::U64,
    Ty::Usize,
];

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::I8 => "i8",
            Ty::I16 => "i16",
            Ty::I32 => "i32",
            Ty::I64 => "i64",
            Ty::U8 => "u8",
            Ty::U16 => "u16",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
            Ty::Usize => "usize",
            Ty::F32 => "f32",
            Ty::F64 => "f64",
            Ty::Bool => "bool",
        }
    }

    fn c_param(self) -> &'static str {
        match self {
            Ty::F32 => "float",
            Ty::F64 => "double",
            _ => "u64",
        }
    }

    fn c_arg(self, v: u64) -> String {
        match self {
            Ty::F32 => format!("f32_(0x{:x}UL)", v),
            Ty::F64 => format!("d64(0x{:x}UL)", v),
            _ => format!("0x{:x}UL", v),
        }
    }

    fn samples(self) -> Vec<u64> {
        let f64s: [f64; 22] = [
            0.0,
            -0.0,
            1.0,
            -1.5,
            2.5,
            0.1,
            255.9,
            -129.9,
            65536.5,
            3.0e9,
            -3.0e9,
            4294967296.0,
            9.2e18,
            9223372036854775808.0,
            -9223372036854775808.0,
            1.85e19,
            18446744073709551616.0,
            1.0e300,
            -1.0e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        match self {
            Ty::F64 => f64s.iter().map(|f| f.to_bits()).collect(),
            Ty::F32 => f64s
                .iter()
                .map(|&f| u64::from((f as f32).to_bits()))
                .collect(),
            Ty::Bool => vec![0, 1],
            _ => {
                let raw: [u64; 18] = [
                    0,
                    1,
                    2,
                    7,
                    63,
                    127,
                    128,
                    255,
                    32768,
                    65535,
                    0x7fff_ffff,
                    0x8000_0000,
                    0xffff_ffff,
                    0x0020_0000_0000_0001,
                    0x7fff_ffff_ffff_ffff,
                    0x8000_0000_0000_0000,
                    0x8000_0000_0000_0401,
                    u64::MAX,
                ];
                raw.to_vec()
            }
        }
    }
}

struct Case {
    name: String,
    params: Vec<Ty>,
    ret: Ty,
    source: String,
    inputs: Vec<Vec<u64>>,
}

fn case(name: &str, params: &[Ty], ret: Ty, body: &str) -> Case {
    let decl: Vec<String> = params
        .iter()
        .enumerate()
        .map(|(i, t)| format!("p{}: {}", i, t.name()))
        .collect();
    let inputs = match params {
        [] => vec![vec![]],
        [a] => a.samples().into_iter().map(|x| vec![x]).collect(),
        [a, b] => a
            .samples()
            .into_iter()
            .flat_map(|x| b.samples().into_iter().map(move |y| vec![x, y]))
            .collect(),
        _ => (0..6)
            .map(|k| {
                params
                    .iter()
                    .enumerate()
                    .map(|(i, t)| {
                        let s = t.samples();
                        s[(i * 3 + k * 5) % s.len()]
                    })
                    .collect()
            })
            .collect(),
    };
    Case {
        name: name.to_string(),
        params: params.to_vec(),
        ret,
        source: format!(
            "pub extern \"C\" fn {}({}) -> {} {{ {} }}",
            name,
            decl.join(", "),
            ret.name(),
            body
        ),
        inputs,
    }
}

fn check_cases(extra_src: &str, cases: &[Case]) {
    let mut src = extra_src.to_string();
    for c in cases {
        src.push('\n');
        src.push_str(&c.source);
    }
    let module = module_of(&src);
    let object = compile_to_elf_object_bytes(&parse(&src)).expect("object");

    let mut decls = String::new();
    let mut body = String::new();
    let mut expected = Vec::new();
    let mut labels = Vec::new();
    for c in cases {
        let params: Vec<&str> = c.params.iter().map(|t| t.c_param()).collect();
        let (c_ret, wrap) = match c.ret {
            Ty::F32 => ("float", "bf"),
            Ty::F64 => ("double", "bd"),
            _ => ("u64", ""),
        };
        decls.push_str(&format!(
            "extern {} {}({});\n",
            c_ret,
            c.name,
            if params.is_empty() {
                "void".to_string()
            } else {
                params.join(", ")
            }
        ));
        let mut ran = 0;
        for input in &c.inputs {
            let args: Vec<i64> = input.iter().map(|&v| v as i64).collect();
            let Ok(result) = interpret_fn(&module, &c.name, &args) else {
                continue;
            };
            let InterpVal::Scalar(v) = result.ret else {
                panic!("{}: non-scalar {:?}", c.name, result.ret);
            };
            let rendered: Vec<String> = c
                .params
                .iter()
                .zip(input)
                .map(|(t, &v)| t.c_arg(v))
                .collect();
            body.push_str(&format!(
                "put({}({}({})));\n",
                wrap,
                c.name,
                rendered.join(", ")
            ));
            expected.push(v as u64);
            labels.push((c.name.clone(), c.ret, input.clone()));
            ran += 1;
        }
        assert!(ran > 0, "{}: interpreter rejected every input", c.name);
    }

    let Some(tools) = toolchain() else { return };
    let (code, out) = link_and_run(tools, &object, &c_program(&decls, &body));
    let got = hex_lines(&out);
    assert_eq!(code, 0, "harness failed after {} results", got.len());
    assert_eq!(got.len(), expected.len());
    let mut bad = Vec::new();
    for ((g, e), (name, ret, input)) in got.iter().zip(&expected).zip(&labels) {
        let same = match ret {
            Ty::F32 => {
                g == e || f32::from_bits(*g as u32).is_nan() && f32::from_bits(*e as u32).is_nan()
            }
            Ty::F64 => g == e || f64::from_bits(*g).is_nan() && f64::from_bits(*e).is_nan(),
            _ => g == e,
        };
        if !same {
            bad.push(format!("{}({:x?}) = {:x}, interp {:x}", name, input, g, e));
        }
    }
    assert!(
        bad.is_empty(),
        "{} mismatches:\n{}",
        bad.len(),
        bad[..bad.len().min(30)].join("\n")
    );
}

#[test]
fn integer_operators_match_interpreter_for_every_type() {
    let mut cases = Vec::new();
    for t in INTS {
        let n = t.name();
        for (tag, op) in [
            ("add", "+"),
            ("sub", "-"),
            ("mul", "*"),
            ("div", "/"),
            ("rem", "%"),
            ("and", "&"),
            ("or", "|"),
            ("xor", "^"),
            ("shl", "<<"),
            ("shr", ">>"),
        ] {
            cases.push(case(
                &format!("{}_{}", tag, n),
                &[t, t],
                t,
                &format!("ret p0 {} p1;", op),
            ));
        }
        for (tag, op) in [
            ("eq", "=="),
            ("ne", "!="),
            ("lt", "<"),
            ("le", "<="),
            ("gt", ">"),
            ("ge", ">="),
        ] {
            cases.push(case(
                &format!("{}_{}", tag, n),
                &[t, t],
                Ty::Bool,
                &format!("ret p0 {} p1;", op),
            ));
            cases.push(case(
                &format!("br_{}_{}", tag, n),
                &[t, t],
                Ty::I64,
                &format!("if p0 {} p1 {{ ret 11; }} ret 22;", op),
            ));
        }
        for f in [
            "min",
            "max",
            "sat_sub",
            "wrapping_add",
            "wrapping_sub",
            "wrapping_mul",
        ] {
            cases.push(case(
                &format!("{}_{}", f, n),
                &[t, t],
                t,
                &format!("ret {}(p0, p1);", f),
            ));
        }
    }
    check_cases("", &cases);
}

#[test]
fn every_cast_pair_matches_interpreter() {
    let mut sources = INTS.to_vec();
    sources.extend([Ty::F32, Ty::F64, Ty::Bool]);
    let mut targets = INTS.to_vec();
    targets.extend([Ty::F32, Ty::F64]);
    let mut cases = Vec::new();
    for from in &sources {
        for to in &targets {
            if *from == Ty::Bool && matches!(to, Ty::F32 | Ty::F64) {
                continue;
            }
            cases.push(case(
                &format!("cast_{}_{}", from.name(), to.name()),
                &[*from],
                *to,
                &format!("ret p0 as {};", to.name()),
            ));
        }
    }
    check_cases("", &cases);
}

#[test]
fn float_arithmetic_and_nan_correct_compares_match_interpreter() {
    let mut cases = Vec::new();
    for t in [Ty::F32, Ty::F64] {
        let n = t.name();
        for (tag, op) in [("add", "+"), ("sub", "-"), ("mul", "*"), ("div", "/")] {
            cases.push(case(
                &format!("f{}_{}", tag, n),
                &[t, t],
                t,
                &format!("ret p0 {} p1;", op),
            ));
        }
        cases.push(case(&format!("fneg_{}", n), &[t], t, "ret -p0;"));
        for (tag, op) in [
            ("eq", "=="),
            ("ne", "!="),
            ("lt", "<"),
            ("le", "<="),
            ("gt", ">"),
            ("ge", ">="),
        ] {
            cases.push(case(
                &format!("f{}_{}", tag, n),
                &[t, t],
                Ty::Bool,
                &format!("ret p0 {} p1;", op),
            ));
            cases.push(case(
                &format!("fbr_{}_{}", tag, n),
                &[t, t],
                Ty::I64,
                &format!("if p0 {} p1 {{ ret 11; }} ret 22;", op),
            ));
        }
    }
    cases.push(case("fconst64", &[], Ty::F64, "ret 1.0e-3;"));
    cases.push(case("fconst32", &[], Ty::F32, "ret 2.5;"));
    check_cases("", &cases);
}

#[test]
fn calls_with_register_and_stack_arguments_match_interpreter() {
    let helpers = r#"
        fn mixed(a: i64, x: f64, b: i32, y: f32, c: u8, d: u16, e: i64, f: i64, g: i64, h: i64,
                 z0: f64, z1: f64, z2: f64, z3: f64, z4: f64, z5: f64, z6: f32, z7: f64, z8: f32) -> f64 {
            let ints: i64 = a + (b as i64) * 3 + (c as i64) * 5 + (d as i64) * 7 + e * 11 + f * 13 + g * 17 + h * 19;
            ret (ints as f64) + x * 2.0 + (y as f64) * 4.0 + z0 + z1 * 2.0 + z2 * 3.0 + z3 * 4.0 + z4 * 5.0
                + z5 * 6.0 + (z6 as f64) * 7.0 + z7 * 8.0 + (z8 as f64) * 9.0;
        }
        fn half(v: f32) -> f32 { ret v / 2.0; }
        struct Big { a: f64, b: i16, c: f32, d: u64 }
        fn make(a: f64, b: i16, c: f32, d: u64) -> Big { ret Big { a: a, b: b, c: c, d: d }; }
        fn swap(a: f64, b: f64, n: i64) -> f64 {
            let x: f64 = a;
            let y: f64 = b;
            let i: i64 = 0;
            while i < n {
                let t: f64 = x;
                x = y;
                y = t + 0.5;
                i = i + 1;
            }
            ret x * 1000.0 + y;
        }
    "#;
    let cases = vec![
        case(
            "call_mixed",
            &[],
            Ty::F64,
            "ret mixed(1, 1.5, -2, 2.25, 200, 60000, -5, 6, -7, 8, 0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5);",
        ),
        case("call_half", &[Ty::F32], Ty::F32, "ret half(half(p0));"),
        case(
            "call_sret",
            &[],
            Ty::F64,
            "let s = make(2.5, -300, 1.25, 9000000000000000000); ret s.a + (s.b as f64) + (s.c as f64) + (s.d as f64);",
        ),
        case("loop_swap", &[Ty::F64, Ty::F64], Ty::F64, "ret swap(p0, p1, 5);"),
        case(
            "export_ten_ints",
            &[
                Ty::I64,
                Ty::I8,
                Ty::U8,
                Ty::I16,
                Ty::U16,
                Ty::I32,
                Ty::U32,
                Ty::Bool,
                Ty::I8,
                Ty::U16,
            ],
            Ty::I64,
            "let r: i64 = (p1 as i64) + (p2 as i64) * 3 + (p3 as i64) * 5 + (p4 as i64) * 7 + (p5 as i64) * 11 + (p6 as i64) * 13 + (p7 as i64) * 17 + (p8 as i64) * 19 + (p9 as i64) * 23; ret wrapping_add(p0, r);",
        ),
        case(
            "export_ten_floats",
            &[
                Ty::F64,
                Ty::F32,
                Ty::F64,
                Ty::F32,
                Ty::F64,
                Ty::F32,
                Ty::F64,
                Ty::F32,
                Ty::F64,
                Ty::F32,
            ],
            Ty::F64,
            "ret p0 + (p1 as f64) * 2.0 + p2 * 3.0 + (p3 as f64) * 5.0 + p4 * 7.0 + (p5 as f64) * 11.0 + p6 * 13.0 + (p7 as f64) * 17.0 + p8 * 19.0 + (p9 as f64) * 23.0;",
        ),
    ];
    check_cases(helpers, &cases);
}

#[test]
fn memory_widths_aggregates_inout_slices_and_drops_match_interpreter() {
    let helpers = r#"
        struct W { a: u8, b: u32, c: u16, d: f64, e: f32, f: i8, g: i16, h: i32, i: u64 }
        fn fill(inout w: W, n: i64) {
            w.a = 250; w.b = 4000000000; w.c = 60000; w.d = 2.5; w.e = 1.25;
            w.f = -100; w.g = -30000; w.h = -2000000000; w.i = 9000000000000000000;
        }
        fn sum(view w: W) -> f64 {
            ret (w.a as f64) + (w.b as f64) + (w.c as f64) + w.d + (w.e as f64)
                + (w.f as f64) + (w.g as f64) + (w.h as f64) + (w.i as f64);
        }
        fn bump(inout x: i16) { x = x - 3; }
        fn scale(inout x: f32) { x = x * 3.0; }
        struct Acc { total: i64 }
        struct D { id: i64, out: i64 }
        fn note(inout acc: Acc, v: i64) { acc.total = acc.total * 10 + v; }
    "#;
    let cases = vec![
        case(
            "widths",
            &[],
            Ty::F64,
            "let w = W { a: 0, b: 0, c: 0, d: 0.0, e: 0.0, f: 0, g: 0, h: 0, i: 0 }; fill(w, 1); ret sum(w);",
        ),
        case("inout_i16", &[Ty::I16], Ty::I16, "let v: i16 = p0 / 2; bump(v); ret v;"),
        case("inout_f32", &[Ty::F32], Ty::F32, "let v: f32 = p0; scale(v); ret v;"),
        case(
            "arrays",
            &[Ty::I64],
            Ty::I64,
            "let a: [i8; 4] = [-1, 2, -3, 4]; let b: [u16; 3] = [65535, 1, 40000]; let c: [i32; 2] = [-7, 2000000000]; let d: [u32; 2] = [4000000000, 3]; let i: i64 = p0 & 1; a[i] = -128; b[i] = 65000; ret (a[i] as i64) + (b[i] as i64) * 1000 + (c[i] as i64) * 7 + (d[i] as i64) * 3 + (a[2] as i64);",
        ),
    ];
    check_cases(helpers, &cases);
}

const EXTERNS: &str = r#"
extern "C" {
    fn ten_ints(a: i64, b: i8, c: u8, d: i16, e: u16, f: i32, g: u32, h: u64, i: i8, j: i64) -> i64;
    fn ten_floats(a: f64, b: f32, c: f64, d: f32, e: f64, f: f32, g: f64, h: f32, i: f64, j: f32) -> f64;
    fn many_mixed(a: i64, x: f64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, y: f32, h: i64) -> f32;
    fn r_i8(x: u64) -> i8;
    fn r_i16(x: u64) -> i16;
    fn r_i32(x: u64) -> i32;
    fn r_u8(x: u64) -> u8;
    fn r_u16(x: u64) -> u16;
    fn r_u32(x: u64) -> u32;
    fn r_bool(x: u64) -> bool;
    fn poke(inout out: i32);
    fn total(view s: Slice<u8>) -> u64;
}
"#;

const EXTERN_IMPLS: &str = r#"
typedef signed char i8; typedef short i16; typedef unsigned char u8; typedef unsigned short u16;
long ten_ints(long a, i8 b, u8 c, i16 d, u16 e, int f, unsigned g, u64 h, i8 i, long j) {
    CHECK_ALIGN();
    return a + b * 3L + c * 5L + d * 7L + e * 11L + f * 13L + g * 17L + (long)h * 19 + i * 23L + j * 29;
}
double ten_floats(double a, float b, double c, float d, double e, float f, double g, float h, double i, float j) {
    CHECK_ALIGN();
    return a + b * 2.0 + c * 3 + d * 5.0 + e * 7 + f * 11.0 + g * 13 + h * 17.0 + i * 19 + j * 23.0;
}
float many_mixed(long a, double x, long b, long c, long d, long e, long f, long g, float y, long h) {
    CHECK_ALIGN();
    return (float)(a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8) + (float)x + y;
}
u64 r_i8(u64 x) { CHECK_ALIGN(); return x; }
u64 r_i16(u64 x) { return x; }
u64 r_i32(u64 x) { return x; }
u64 r_u8(u64 x) { return x; }
u64 r_u16(u64 x) { return x; }
u64 r_u32(u64 x) { return x; }
u64 r_bool(u64 x) { return 0xabcdef00UL | (x & 1); }
void poke(int *out) { *out = *out * 2 - 100; }
u64 total(const u8 *p, u64 n) { u64 s = 0; for (u64 i = 0; i < n; i++) s = s * 31 + p[i]; return s; }
"#;

fn extern_hosts() -> HostRegistry {
    let mut h = HostRegistry::new();
    h.register("ten_ints", |_, a| {
        let k = [1i64, 3, 5, 7, 11, 13, 17, 19, 23, 29];
        Ok(a.iter()
            .zip(k)
            .fold(0i64, |s, (&v, k)| s.wrapping_add(v.wrapping_mul(k))))
    });
    h.register("ten_floats", |_, a| {
        let k = [1.0, 2.0, 3.0, 5.0, 7.0, 11.0, 13.0, 17.0, 19.0, 23.0];
        let sum = a.iter().enumerate().fold(0.0f64, |s, (i, &v)| {
            let v = if i % 2 == 1 {
                f64::from(f32::from_bits(v as u32))
            } else {
                f64::from_bits(v as u64)
            };
            s + v * k[i]
        });
        Ok(sum.to_bits() as i64)
    });
    h.register("many_mixed", |_, a| {
        let ints = [a[0], a[2], a[3], a[4], a[5], a[6], a[7], a[9]];
        let s: i64 = ints.iter().zip(1i64..).map(|(&v, k)| v * k).sum();
        let r = s as f32 + f64::from_bits(a[1] as u64) as f32 + f32::from_bits(a[8] as u32);
        Ok(i64::from(r.to_bits()))
    });
    for name in ["r_i8", "r_i16", "r_i32", "r_u8", "r_u16", "r_u32"] {
        h.register(name, |_, a| Ok(a[0]));
    }
    h.register("r_bool", |_, a| Ok(a[0] & 1));
    h.register("poke", |ctx, a| {
        let b = ctx.read(a[0], 4)?;
        let v = i32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        ctx.write(a[0], &(v * 2 - 100).to_le_bytes())?;
        Ok(0)
    });
    h.register("total", |ctx, a| {
        let bytes = ctx.read(a[0], a[1] as usize)?;
        Ok(bytes
            .iter()
            .fold(0u64, |s, &b| s.wrapping_mul(31).wrapping_add(u64::from(b))) as i64)
    });
    h
}

#[test]
fn extern_calls_follow_the_c_abi_and_canonicalise_results() {
    let src = format!(
        r#"{}
        pub extern "C" fn e_ints(k: i64) -> i64 eff {{ ffi }} {{
            ret ten_ints(k, -2, 250, -300, 60000, -70000, 4000000000, 9, -1, k);
        }}
        pub extern "C" fn e_floats(k: f64) -> f64 eff {{ ffi }} {{
            ret ten_floats(k, 1.5, -2.5, 3.5, 4.5, -5.5, 6.5, 7.5, 8.5, 9.5);
        }}
        pub extern "C" fn e_mixed(k: i64) -> f32 eff {{ ffi }} {{
            ret many_mixed(k, 1.5, 2, 3, 4, 5, 6, 7, 2.25, 8);
        }}
        pub extern "C" fn e_narrow(k: u64) -> i64 eff {{ ffi }} {{
            let a: i64 = r_i8(k) as i64;
            let b: i64 = r_i16(k) as i64;
            let c: i64 = r_i32(k) as i64;
            let d: i64 = r_u8(k) as i64;
            let e: i64 = r_u16(k) as i64;
            let f: i64 = r_u32(k) as i64;
            let g: i64 = 0;
            if r_bool(k) {{ g = 1; }}
            ret wrapping_add(wrapping_add(wrapping_add(a, wrapping_mul(b, 1000)), wrapping_add(wrapping_mul(c, 7), wrapping_mul(d, 1000003))), wrapping_add(wrapping_add(wrapping_mul(e, 99991), wrapping_mul(f, 5)), g));
        }}
        pub extern "C" fn e_ptrs(k: i32) -> u64 eff {{ ffi }} {{
            let v: i32 = k;
            poke(v);
            let a: [u8; 4] = [1, 2, 3, 250];
            let s: Slice<u8> = slice.from_array(a, 1, 3);
            ret total(s) + (v as u64);
        }}
    "#,
        EXTERNS
    );
    let module = module_of(&src);
    let object = compile_to_elf_object_bytes(&parse(&src)).expect("object");
    let hosts = extern_hosts();
    let calls: [(&str, &str, u64); 9] = [
        ("e_ints", "put(e_ints(12345UL));", 12345),
        (
            "e_floats",
            "put(bd(e_floats(d64(0x4008000000000000UL))));",
            3.0f64.to_bits(),
        ),
        ("e_mixed", "put(bf(e_mixed(1000UL)));", 1000),
        (
            "e_narrow",
            "put(e_narrow(0xdeadbeefcafef0ffUL));",
            0xdead_beef_cafe_f0ff,
        ),
        (
            "e_narrow",
            "put(e_narrow(0x1234567880808080UL));",
            0x1234_5678_8080_8080,
        ),
        ("e_narrow", "put(e_narrow(0x7f7f7f7eUL));", 0x7f7f_7f7e),
        ("e_narrow", "put(e_narrow(0UL));", 0),
        ("e_ptrs", "put(e_ptrs(1000UL));", 1000),
        ("e_ptrs", "put(e_ptrs(500000UL));", 500000),
    ];
    let expected: Vec<u64> = calls
        .iter()
        .map(|(name, _, arg)| {
            let r = interpret_fn_with_hosts(&module, name, &[*arg as i64], &hosts)
                .unwrap_or_else(|e| panic!("{}: {}", name, e));
            let InterpVal::Scalar(v) = r.ret else {
                panic!("non-scalar")
            };
            v as u64
        })
        .collect();
    let Some(tools) = toolchain() else { return };
    let decls = format!(
        "{}\nextern u64 e_ints(u64); extern double e_floats(double); extern float e_mixed(u64);\nextern u64 e_narrow(u64); extern u64 e_ptrs(u64);",
        EXTERN_IMPLS
    );
    let body: String = calls.iter().map(|c| c.1).collect::<Vec<_>>().join("\n");
    let (code, out) = link_and_run(tools, &object, &c_program(&decls, &body));
    assert_eq!(code, 0, "exit 99 means a misaligned stack at a C call");
    assert_eq!(hex_lines(&out), expected);
}

#[test]
fn exported_functions_accept_c_pointers_and_preserve_callee_saved_registers() {
    let src = r#"
        struct P { x: i32, y: f64 }
        pub extern "C" fn mutate(view a: i32, inout b: u16, view s: Slice<u16>, inout f: bool, inout p: P) -> i64 {
            b = b + 1;
            f = !f;
            p.x = p.x + a;
            p.y = p.y * 2.0;
            ret s.len * 1000 + (slice.len(s) as i64);
        }
        pub extern "C" fn busy(a: i64, b: f64) -> f64 { ret b + (a as f64); }
    "#;
    let object = compile_to_elf_object_bytes(&parse(src)).expect("object");
    let Some(tools) = toolchain() else { return };
    let decls = r#"
        struct P { int x; double y; };
        extern long mutate(const int *, unsigned short *, const unsigned short *, u64, unsigned char *, struct P *);
        extern double busy(long, double);
    "#;
    let body = r#"
        int a = -5; unsigned short b = 65000; unsigned short s[3] = {1, 2, 3}; unsigned char f = 1;
        struct P p = { 100, 1.5 };
        put(mutate(&a, &b, s, 3, &f, &p)); put(b); put(f); put(p.x); put(bd(p.y));
        register long rbx __asm__("rbx") = 0x1111;
        register long r12 __asm__("r12") = 0x2222;
        register long r13 __asm__("r13") = 0x3333;
        register long r14 __asm__("r14") = 0x4444;
        register long r15 __asm__("r15") = 0x5555;
        __asm__ volatile("" : "+r"(rbx), "+r"(r12), "+r"(r13), "+r"(r14), "+r"(r15));
        double d = busy(2, 0.5);
        __asm__ volatile("" : "+r"(rbx), "+r"(r12), "+r"(r13), "+r"(r14), "+r"(r15));
        put(bd(d)); put(rbx + r12 + r13 + r14 + r15);
    "#;
    let (code, out) = link_and_run(tools, &object, &c_program(decls, body));
    assert_eq!(code, 0);
    assert_eq!(
        hex_lines(&out),
        vec![
            3003,
            65001,
            0,
            95,
            3.0f64.to_bits(),
            2.5f64.to_bits(),
            0xffff
        ]
    );
}

#[test]
fn static_executables_match_interpreter_for_floats_drops_and_unsigned_math() {
    let src = r#"
        struct T { id: i64, w: f64 }
        drop T(self) eff { io } { io.println(self.id); io.println(self.w as i64); }
        struct Pair { a: u32, b: i8 }
        enum E { F(f64) = 1, U(u64) = 2, None = 3 }
        fn mk(id: i64) -> T { ret T { id: id, w: (id as f64) * 1.5 }; }
        fn take(own t: T) -> i64 eff { io } { ret t.id + 1; }
        fn pick(k: i64) -> E { if k == 0 { ret E::F(2.75); } if k == 1 { ret E::U(9000000000000000000); } ret E::None; }
        fn main() -> i64 eff { io } {
            let a = mk(10);
            let b = mk(20);
            let n: i64 = take(a);
            io.println(n);
            b = mk(30);
            let i: i64 = 0;
            let acc: i64 = 0;
            while i < 3 {
                let e = pick(i);
                let v: i64 = match e {
                    E::F(x) => (x * 4.0) as i64,
                    E::U(u) => (u / 1000000000000000000) as i64,
                    E::None => -1
                };
                acc = acc * 100 + v;
                i = i + 1;
            }
            io.println(acc);
            let p = Pair { a: 4000000000, b: -7 };
            io.println(p.a as i64);
            io.println(p.b as i64);
            let z: f64 = 0.0;
            let nan: f64 = z / z;
            if nan == nan { io.println(1); }
            if nan != nan { io.println(2); }
            io.println(nan as i64);
            ret n + acc;
        }
    "#;
    let program = parse(src);
    let module = compile_to_ir(&program, LowerOptions::default()).expect("lower");
    let expected = interpret_entry(&module).expect("interp");
    let InterpVal::Scalar(ret) = expected.ret else {
        panic!("non-scalar")
    };
    let exe = compile_to_elf_bytes(&program).expect("elf");
    let object = compile_to_elf_object_bytes(&program).expect("object");
    assert_eq!(&object[..4], b"\x7fELF");
    let Some(_tools) = toolchain() else { return };
    let (code, out) = run_elf(&exe).expect("run");
    assert_eq!(
        String::from_utf8_lossy(&out),
        String::from_utf8_lossy(&expected.stdout)
    );
    assert_eq!(code, (ret & 0xff) as i32);
}

#[test]
fn linked_object_resolves_rodata_strings_and_slice_returns() {
    let src = r#"
        fn greeting(k: i64) -> Slice<u8> { if k > 0 { ret "positive"; } ret "other"; }
        pub extern "C" fn greet(k: i64) -> i64 eff { io } {
            let s: Slice<u8> = greeting(k);
            io.println(s);
            ret s.len;
        }
    "#;
    let object = compile_to_elf_object_bytes(&parse(src)).expect("object");
    let Some(tools) = toolchain() else { return };
    let (code, out) = link_and_run(
        tools,
        &object,
        &c_program("extern long greet(long);", "put(greet(1)); put(greet(-1));"),
    );
    assert_eq!(code, 0);
    assert_eq!(
        String::from_utf8_lossy(&out),
        "positive\n0000000000000008\nother\n0000000000000005\n"
    );
}

#[test]
fn branch_rotates_registers_and_spills_then_fans_out_on_exit() {
    use word_ir::regalloc::{allocate_with_temporaries, CopyOp, Location};
    use ValueId as V;

    let mut module = module_of("fn main() -> i64 { ret 1; }");
    module.used_intrinsics.insert(IntrinsicKind::IoPrintln);
    let f = &mut module.functions[0];
    f.leaf_const_ret = None;
    f.value_types = vec![IrType::I64; 41];
    f.value_types[27] = IrType::Bool;
    let params = |range: std::ops::Range<u32>| range.map(|i| (V(i), IrType::I64)).collect();
    let rotate: Vec<_> = (14..25).map(V).chain([V(13), V(26)]).collect();
    let finish = (13..25).rev().map(V).chain([V(13)]).collect();
    f.blocks = vec![
        BasicBlock {
            id: BlockId(0),
            params: vec![],
            insts: (0..13)
                .map(|i| Inst::ConstInt {
                    dst: V(i),
                    val: i64::from(i),
                    ty: IrType::I64,
                })
                .collect(),
            term: Terminator::Jump {
                target: BlockId(1),
                args: (1..13).map(V).chain([V(3)]).collect(),
            },
        },
        BasicBlock {
            id: BlockId(1),
            params: params(13..26),
            insts: vec![
                Inst::BinOp {
                    dst: V(26),
                    op: IrBinOp::Sub,
                    lhs: V(25),
                    rhs: V(1),
                },
                Inst::BinOp {
                    dst: V(27),
                    op: IrBinOp::Gt,
                    lhs: V(25),
                    rhs: V(0),
                },
            ],
            term: Terminator::Branch {
                cond: V(27),
                then_bb: BlockId(1),
                then_args: rotate.clone(),
                else_bb: BlockId(2),
                else_args: finish,
            },
        },
        BasicBlock {
            id: BlockId(2),
            params: params(28..41),
            insts: (28..41)
                .map(|i| Inst::Intrinsic {
                    dst: None,
                    dst_len: None,
                    kind: IntrinsicKind::IoPrintln,
                    args: vec![V(i)],
                })
                .collect(),
            term: Terminator::Return {
                val: Some(V(28)),
                len: None,
            },
        },
    ];
    let allocation = allocate_with_temporaries(f, &[3, 12, 13, 14, 15], &[], &[8, 9], |v| {
        i32::try_from(v).is_ok()
    });
    let copies = allocation.edge_copies(&f.blocks[1], &rotate).unwrap();
    let mut cycle = copies
        .iter()
        .skip_while(|op| !matches!(op, CopyOp::SaveToScratch { .. }));
    assert!(cycle.clone().any(|op| matches!(
        op,
        CopyOp::Move {
            src: Location::Stack(_),
            dst: Location::Stack(_),
        }
    )));
    assert!(cycle.any(|op| matches!(
        op,
        CopyOp::Move {
            src: Location::Stack(_),
            dst: Location::Reg(_),
        }
    )));
    verify_module(&module).unwrap();
    let expected = interpret_entry(&module).unwrap();
    assert_eq!(
        expected.stdout,
        b"3\n2\n1\n12\n11\n10\n9\n8\n7\n6\n5\n4\n4\n"
    );
    let exe = CodegenX64::compile_ir_to_elf_bytes(&module).unwrap();
    let Some(_) = toolchain() else { return };
    assert_eq!(run_elf(&exe).unwrap(), (3, expected.stdout));
}

#[test]
fn live_values_survive_nested_calls_and_odd_stack_arguments() {
    use word_ir_lower::{compile_to_ir_with_opt, OptLevel};

    let program = parse(
        r#"
        extern "C" {
            fn probe(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64;
        }
        fn nested(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64 eff { ffi } {
            let x = probe(a, b, c, d, e, f, g);
            if x < 0 { ret x - g; }
            ret x + g;
        }
        pub extern "C" fn keep(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) -> i64 eff { ffi } {
            let r = nested(g, e, d, c, b, a, g);
            ret r + a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g;
        }
    "#,
    );
    let decls = r#"
        extern long keep(long, long, long, long, long, long, long);
        long probe(long a, long b, long c, long d, long e, long f, long g) {
            CHECK_ALIGN();
            if (a != g || b != 5 || c != 4 || d != 3 || e != 2 || f != 1) sys_exit(98);
            __asm__ volatile("xor %%r10d, %%r10d\n\txor %%r11d, %%r11d" ::: "r10", "r11", "cc");
            return a * 3;
        }
    "#;
    let body = "put(keep(1,2,3,4,5,6,7)); put(keep(1,2,3,4,5,6,-7));";
    let Some(tools) = toolchain() else { return };
    for opt in [OptLevel::Fast, OptLevel::Release] {
        let module = compile_to_ir_with_opt(
            &program,
            LowerOptions {
                keep_pub_exports: true,
            },
            opt,
        )
        .unwrap();
        let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
        let (status, out) = link_and_run(tools, &object, &c_program(decls, body));
        assert_eq!(
            status, 0,
            "{opt:?}: 98 = argument mismatch, 99 = misaligned stack"
        );
        assert_eq!(hex_lines(&out), [168, 28], "{opt:?}");
    }
}

#[test]
fn float_spills_keep_nan_payloads_and_signed_zero() {
    let program = parse(
        r#"
        fn choose32(a: f32, b: f32, swap: bool) -> f32 {
            if swap { ret -b; }
            ret a;
        }
        pub extern "C" fn flip32(a: f32) -> f32 { ret choose32(a, a, true); }
        pub extern "C" fn flip64(a: f64) -> f64 { ret -a; }
    "#,
    );
    let object = compile_to_elf_object_bytes(&program).unwrap();
    let decls = "extern float flip32(float); extern double flip64(double);";
    let body = r#"
        put(bf(flip32(f32_(0x7fc12345))));
        put(bf(flip32(f32_(0x80000000))));
        put(bd(flip64(d64(0xfff8123456789abcUL))));
        put(bd(flip64(d64(0))));
    "#;
    let Some(tools) = toolchain() else { return };
    let (status, out) = link_and_run(tools, &object, &c_program(decls, body));
    assert_eq!(status, 0);
    assert_eq!(
        hex_lines(&out),
        [0xffc12345, 0, 0x7ff8123456789abc, 1 << 63]
    );
}

#[test]
fn conditional_swap_and_indexed_loads_preserve_live_inputs() {
    let module = module_of(
        r#"
        pub extern "C" fn exchange(a: i64, b: i64, flag: u64) -> i64 {
            let x = a; let y = b;
            if flag > 1 { x = b; y = a; }
            ret x - y;
        }
        pub extern "C" fn pick(view s: Slice<i64>, base: i64, delta: i64) -> i64 {
            let i = base + (delta >> 1);
            ret (s[i] ^ (i * 8)) + s[base];
        }
        pub extern "C" fn guarded(a: i64, b: i64, inout out: i64) -> i64 {
            let x = a;
            if a < b { out = b; x = a / b; }
            ret x;
        }
    "#,
    );
    let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
    let Some(tools) = toolchain() else { return };
    let driver = c_program(
        r#"
        extern long exchange(long, long, u64);
        extern long pick(const long *, long, long, long);
        extern long guarded(long, long, long *);
        "#,
        r#"
        long data[] = {23, -17, 5, 19, 31};
        if (exchange(9, 4, 1) != 5 || exchange(9, 4, ~0UL) != -5) sys_exit(1);
        if (pick(data, 5, 1, 4) != ((19 ^ 24) - 17)) sys_exit(2);
        long value = 13;
        if (guarded(7, 0, &value) != 7 || value != 13) sys_exit(3);
        if (guarded(-6, 3, &value) != -2 || value != 3) sys_exit(4);
        "#,
    );
    assert_eq!(link_and_run(tools, &object, &driver), (0, Vec::new()));
}

#[test]
fn live_integer_and_float_values_survive_volatile_register_clobbers() {
    let module = module_of(
        r#"
        extern "C" {
            fn probe(a: f64, b: f32, c: f64, d: f32, e: f64, f: f32, g: f64, h: f32, i: f64) -> f32;
        }
        pub extern "C" fn keep(a: i64, b: f64, c: f32) -> f64 eff { ffi } {
            let x = a * 7;
            let y = b + 2.5;
            let z = c * 4.0;
            let r = probe(b, c, b, c, b, c, b, c, b);
            ret (x as f64) + y + ((z + r) as f64);
        }"#,
    );
    let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
    let driver = c_program(
        r#"
        extern double keep(long, double, float);
        float probe(double a, float b, double c, float d, double e, float f, double g, float h, double i) {
            CHECK_ALIGN();
            if (a != 3 || b != 1.25f || c != a || d != b || e != a || f != b || g != a || h != b || i != a)
                sys_exit(98);
            __asm__ volatile(
                "xor %%r8d, %%r8d\n\txor %%r9d, %%r9d\n\t"
                "pxor %%xmm8, %%xmm8\n\tpxor %%xmm9, %%xmm9\n\t"
                "pxor %%xmm10, %%xmm10\n\tpxor %%xmm11, %%xmm11\n\t"
                "pxor %%xmm12, %%xmm12\n\tpxor %%xmm13, %%xmm13\n\t"
                "pxor %%xmm14, %%xmm14\n\tpxor %%xmm15, %%xmm15"
                ::: "r8", "r9", "cc", "xmm8", "xmm9", "xmm10", "xmm11",
                    "xmm12", "xmm13", "xmm14", "xmm15");
            return 0.5f;
        }"#,
        "put(bd(keep(4, 3.0, 1.25f)));",
    );
    let Some(tools) = toolchain() else { return };
    let (status, out) = link_and_run(tools, &object, &driver);
    assert_eq!(status, 0);
    assert_eq!(hex_lines(&out), [39.0f64.to_bits()]);
}

#[test]
fn float_rotation_copies_cycles_between_xmm_registers_and_spills() {
    let module = module_of(
        r#"
        pub extern "C" fn rotate(a: f64, b: f64, c: f64, d: f64, e: f64,
                                 f: f64, g: f64, h: f64, i: f64, j: f64, n: i64) -> f64 {
            let k = 0;
            while k < n {
                let t = a;
                a = b; b = c; c = d; d = e; e = f;
                f = g; g = h; h = i; i = j; j = t;
                k = k + 1;
            }
            ret a;
        }"#,
    );
    let object = CodegenX64::compile_ir_to_elf_object_bytes(&module).unwrap();
    assert!(object
        .windows(5)
        .any(|w| w[..4] == [0x66, 0x4d, 0x0f, 0x7e] && w[4] & 0xc7 == 0xc2));
    let Some(tools) = toolchain() else { return };
    let driver = c_program(
        "extern double rotate(double,double,double,double,double,double,double,double,double,double,long);",
        "for (long n = 0; n <= 10; ++n) put(bd(rotate(1,2,3,4,5,6,7,8,9,10,n)));",
    );
    let (status, out) = link_and_run(tools, &object, &driver);
    assert_eq!(status, 0);
    let expected: Vec<_> = (1..=10)
        .chain([1])
        .map(|i| f64::from(i).to_bits())
        .collect();
    assert_eq!(hex_lines(&out), expected);
}
