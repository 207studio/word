mod support;
use support::objdump;

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::Program;
use word_codegen_pe64::compile_ir_to_pe64_bytes;
use word_ir_interp::{
    interpret_entry_with_hosts, interpret_fn_with_hosts, HostRegistry, InterpVal,
};
use word_ir_lower::{compile_to_ir, compile_to_ir_with_opt, LowerOptions, OptLevel};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn compile_to_pe64_bytes(program: &Program) -> Result<Vec<u8>, String> {
    let module = compile_to_ir(program, LowerOptions::default())?;
    compile_ir_to_pe64_bytes(&module)
}

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("tokenize"))
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {:?}\n{}", e, src))
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let p = std::env::temp_dir().join(format!(
            "word_pe64_{}_{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&p).expect("temp dir");
        TempDir(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn exec_image() -> String {
    std::env::var("WORD_PE64_EXEC_IMAGE").unwrap_or_else(|_| "debian:bookworm-slim".to_string())
}

fn run_in_container(dir: &Path, script: &str) -> Option<(bool, String, String)> {
    let tar = Command::new("tar")
        .env("COPYFILE_DISABLE", "1")
        .args(["cf", "-", "-C"])
        .arg(dir)
        .arg(".")
        .output()
        .ok()?;
    let mut child = Command::new("docker")
        .args(["run", "--rm", "-i", "--network", "none", "--pull", "never"])
        .arg(exec_image())
        .args(["sh", "-c"])
        .arg(format!("mkdir /w && cd /w && tar xf - && {}", script))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(&tar.stdout).ok()?;
    let out = child.wait_with_output().ok()?;
    Some((
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

fn build_harness(dir: &Path) -> bool {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/pe_run.c");
    let built = Command::new("zig")
        .args(["cc", "-target", "x86_64-linux-musl", "-O1"])
        .args(["-fno-omit-frame-pointer", "-o"])
        .arg(dir.join("pe_run"))
        .arg(&source)
        .arg("-lm")
        .output();
    let Ok(built) = built else {
        return false;
    };
    assert!(
        built.status.success(),
        "harness build failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    true
}

struct Outcome {
    code: String,
    stdout: Vec<u8>,
    status: String,
}

fn execute(images: &[(String, Vec<u8>)]) -> Option<(Vec<Outcome>, String)> {
    let dir = TempDir::new();
    if !build_harness(&dir.0) {
        eprintln!("SKIP x86_64 execution: zig is unavailable");
        return None;
    }
    let probe = run_in_container(&dir.0, "./pe_run");
    if !matches!(probe, Some((true, _, _))) {
        eprintln!(
            "SKIP x86_64 execution: cannot run x86_64 binaries in docker image {}",
            exec_image()
        );
        return None;
    }
    let mut script = "./pe_run".to_string();
    for (name, bytes) in images {
        std::fs::write(dir.0.join(name), bytes).expect("write image");
        let _ = write!(script, " {}", name);
    }
    let (ok, stdout, stderr) = run_in_container(&dir.0, &script).expect("docker run");
    assert!(ok, "harness failed: {}", stderr);
    let outcomes = stdout
        .lines()
        .map(|line| {
            let mut it = line.split(' ');
            let _name = it.next().expect("name");
            let status = it.next().expect("status").to_string();
            let code = it.next().expect("code").to_string();
            let hex = it.next().unwrap_or("");
            let stdout = (0..hex.len() / 2)
                .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex"))
                .collect();
            Outcome {
                code,
                stdout,
                status,
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(outcomes.len(), images.len(), "{}\n{}", stdout, stderr);
    Some((outcomes, stderr))
}

fn bits64(v: f64) -> i64 {
    if v.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        v.to_bits() as i64
    }
}

fn bits32(v: f32) -> i64 {
    if v.is_nan() {
        0x7fc0_0000
    } else {
        i64::from(v.to_bits())
    }
}

fn hosts() -> HostRegistry {
    let mut h = HostRegistry::new();
    let d = |v: i64| f64::from_bits(v as u64);
    let s = |v: i64| f32::from_bits(v as u32);
    for name in ["t_i64", "t_f64", "t_f32"] {
        h.register(name, |_, a| Ok(a[0]));
    }
    h.register("t_bits64", move |_, a| Ok(bits64(d(a[0]))));
    h.register("t_bits32", move |_, a| Ok(bits32(s(a[0]))));
    for name in ["g_i8", "g_u8", "g_i16", "g_u16", "g_i32", "g_u32", "g_bool"] {
        h.register(name, |_, _| Ok(0xA5A5_A5A5_A5A5_8181_u64 as i64));
    }
    h.register("t_mix", move |_, a| {
        let v = a[0] as f64
            + 3.0 * d(a[1])
            + 5.0 * f64::from(a[2] as i32)
            + 7.0 * f64::from(s(a[3]))
            + 11.0 * f64::from(a[4] as u8)
            + 13.0 * (a[5] & 1) as f64
            + 17.0 * f64::from(a[6] as i16)
            + 19.0 * f64::from(a[7] as u32)
            + 23.0 * d(a[8])
            + 29.0 * f64::from(s(a[9]))
            + 31.0 * f64::from(a[10] as i8);
        Ok(v.to_bits() as i64)
    });
    h.register("t_fmix", move |_, a| {
        let v = a
            .iter()
            .enumerate()
            .fold(0.0f32, |acc, (i, &x)| acc + (1 << i) as f32 * s(x));
        Ok(i64::from(v.to_bits()))
    });
    h.register("t_bump", |ctx, a| {
        let raw = ctx.read(a[0], 8)?;
        let v = i64::from_le_bytes(raw.try_into().map_err(|_| "short read".to_string())?);
        ctx.write(a[0], &(v * 3 + 1).to_le_bytes())?;
        Ok(0)
    });
    h.register("t_sum", |ctx, a| {
        Ok(ctx
            .read(a[0], a[1] as usize)?
            .iter()
            .fold(0i64, |acc, &b| acc * 10 + i64::from(b)))
    });
    h
}

const PRELUDE: &str = r#"
extern "C" {
    fn t_i64(v: i64) -> i64;
    fn t_f64(v: f64) -> f64;
    fn t_f32(v: f32) -> f32;
    fn t_bits64(v: f64) -> i64;
    fn t_bits32(v: f32) -> i64;
    fn g_i8() -> i8;
    fn g_u8() -> u8;
    fn g_i16() -> i16;
    fn g_u16() -> u16;
    fn g_i32() -> i32;
    fn g_u32() -> u32;
    fn g_bool() -> bool;
    fn t_mix(a: i64, b: f64, c: i32, d: f32, e: u8, f: bool, g: i16, h: u32, i: f64, j: f32, k: i8) -> f64;
    fn t_fmix(a: f32, b: f32, c: f32, d: f32, e: f32, f: f32) -> f32;
    fn t_bump(inout x: i64);
    fn t_sum(view s: Slice<u8>) -> i64;
}
"#;

const INT_TYPES: [(&str, i64, i64); 9] = [
    ("i8", -7, 3),
    ("i16", -300, 7),
    ("i32", -70000, 9),
    ("i64", -9_000_000_000, 11),
    ("u8", 200, 7),
    ("u16", 60000, 13),
    ("u32", 4_000_000_000, 17),
    ("u64", -16, 7),
    ("usize", -5, 3),
];

fn int_program(ty: &str, a: i64, b: i64) -> String {
    let wide = ty == "u64" || ty == "usize";
    let mut body = String::new();
    for (x, y) in [(a, b), (b, a), (a, a)] {
        let _ = writeln!(
            body,
            "if true {{ let x: {ty} = t_i64({x}) as {ty}; let y: {ty} = t_i64({y}) as {ty};"
        );
        for op in ["==", "!=", "<", "<=", ">", ">="] {
            let _ = writeln!(
                body,
                "if x {op} y {{ io.println(1); }} else {{ io.println(0); }}"
            );
        }
        for f in ["min", "max", "wrapping_add", "wrapping_sub", "wrapping_mul"] {
            let _ = writeln!(body, "io.println({f}(x, y) as i64);");
        }
        if wide || ty == "i64" || ty.starts_with('u') {
            let _ = writeln!(body, "io.println(sat_sub(x, y) as i64);");
        }
        for op in ["/", "%", "&", "|", "^"] {
            let _ = writeln!(
                body,
                "if true {{ let r: {ty} = x {op} y; io.println(r as i64); }}"
            );
        }
        body.push_str("}\n");
    }
    let _ = writeln!(
        body,
        "if true {{ let x: {ty} = t_i64({a}) as {ty}; let n: {ty} = t_i64(3) as {ty};
           let r: {ty} = x >> n; io.println(r as i64);
           let l: {ty} = x << n; io.println(l as i64);
           io.println((x as f64) as i64);
           io.println(t_bits64(x as f64)); io.println(t_bits32(x as f32)); }}"
    );
    format!("{PRELUDE}\nfn main() -> i64 eff {{ io, ffi }} {{\n{body}\nret 77; }}")
}

fn float_program(ty: &str) -> String {
    let bits = if ty == "f32" { "t_bits32" } else { "t_bits64" };
    let id = if ty == "f32" { "t_f32" } else { "t_f64" };
    let values = [
        "0.0",
        "1.5",
        "-2.25",
        "1.0 / z",
        "-1.0 / z",
        "z / z",
        "3.0e9",
        "1.0e19",
        "2.0e19",
        "-9.3e18",
        "9.3e18",
        "100000.7",
        "-100000.7",
        "255.9",
        "-0.9",
        "4294967296.5",
    ];
    let mut body = String::new();
    let _ = writeln!(body, "let z: {ty} = {id}(0.0);");
    for (i, v) in values.iter().enumerate() {
        let _ = writeln!(body, "let v{i}: {ty} = {id}({v});");
        let _ = writeln!(body, "io.println({bits}(v{i})); io.println({bits}(-v{i}));");
        for to in [
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize",
        ] {
            let _ = writeln!(body, "io.println((v{i} as {to}) as i64);");
        }
        let _ = writeln!(
            body,
            "io.println(t_bits32(v{i} as f32)); io.println(t_bits64(v{i} as f64));"
        );
    }
    for (a, b) in [
        (1, 2),
        (2, 1),
        (1, 1),
        (5, 1),
        (1, 5),
        (5, 5),
        (3, 4),
        (0, 5),
    ] {
        for op in ["+", "-", "*", "/"] {
            let _ = writeln!(
                body,
                "if true {{ let r: {ty} = v{a} {op} v{b}; io.println({bits}(r)); }}"
            );
        }
        for op in ["==", "!=", "<", "<=", ">", ">="] {
            let _ = writeln!(
                body,
                "if v{a} {op} v{b} {{ io.println(1); }} else {{ io.println(0); }}"
            );
            let _ = writeln!(
                body,
                "if true {{ let c: bool = v{a} {op} v{b}; io.println(c as i64); }}"
            );
        }
    }
    format!("{PRELUDE}\nfn main() -> i64 eff {{ io, ffi }} {{\n{body}\nret 0; }}")
}

fn programs() -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = INT_TYPES
        .iter()
        .map(|&(ty, a, b)| (format!("int_{ty}"), int_program(ty, a, b)))
        .collect();
    out.push(("float_f64".into(), float_program("f64")));
    out.push(("float_f32".into(), float_program("f32")));
    let with = |body: &str| format!("{PRELUDE}\n{body}");
    out.push((
        "memory_drops_inout".into(),
        with(
            r#"struct N { a: i8, b: u8, c: i16, d: u16, e: i32, f: u32, g: u64, h: f32, i: f64, j: bool }
enum E { F(f32) = 1, D(f64) = 2, S(i16) = 3, Z = 4 }
struct T { id: i64, w: f32 }
drop T(self) eff { io, ffi } { io.println(self.id); io.println(t_bits32(self.w)); }
fn mk(id: i64) -> T eff { ffi } { ret T { id: id, w: t_f32((id as f32) / 3.0) }; }
fn neg(inout n: N) { n.a = n.a / 2; n.e = n.e / 3; n.h = -n.h; n.i = n.i * 2.0; n.j = !n.j; }
fn step(inout x: u16, inout y: i32) { x = x / 3; y = y / 2; }
fn show(view n: N) eff { io, ffi } {
    io.println(n.a as i64); io.println(n.b as i64); io.println(n.c as i64); io.println(n.d as i64);
    io.println(n.e as i64); io.println(n.f as i64); io.println(n.g as i64);
    io.println(t_bits32(n.h)); io.println(t_bits64(n.i)); io.println(n.j as i64);
}
fn pick(k: i64) -> E eff { ffi } {
    if k == 1 { ret E::F(t_f32(1.5)); }
    if k == 2 { ret E::D(t_f64(-2.5)); }
    if k == 3 { ret E::S(t_i64(-99) as i16); }
    ret E::Z;
}
fn main() -> i64 eff { io, ffi } {
    let n: N = N { a: t_i64(-100) as i8, b: t_i64(200) as u8, c: t_i64(-30000) as i16, d: t_i64(60000) as u16,
        e: t_i64(-2000000000) as i32, f: t_i64(4000000000) as u32, g: t_i64(-3) as u64, h: t_f32(2.5), i: t_f64(1.25), j: true };
    show(n);
    neg(n);
    show(n);
    let m: N = n;
    show(m);
    let x: u16 = t_i64(65535) as u16;
    let y: i32 = t_i64(-9) as i32;
    step(x, y);
    io.println(x as i64); io.println(y as i64);
    let k: i64 = 1;
    let total: f64 = 0.0;
    let last: f32 = 0.0;
    while k <= 4 inv k >= 1 && k <= 5 dec 5 - k {
        match pick(k) {
            E::F(v) => { last = v; }
            E::D(v) => { total = total + v; }
            E::S(v) => { io.println(v as i64); }
            E::Z => { io.println(4); }
        }
        let held: T = mk(k);
        k = k + 1;
    }
    io.println(t_bits32(last)); io.println(t_bits64(total));
    let big: i64 = t_i64(9223372036854775807);
    let m1: i64 = t_i64(-1);
    io.println(sat_sub(big, m1)); io.println(sat_sub(m1, big)); io.println(sat_sub(big, big));
    let a: T = mk(7);
    a = mk(8);
    ret 0;
}"#,
        ),
    ));
    let mut casts = String::new();
    for (i, v) in [
        "0",
        "1",
        "-1",
        "9007199254740993",
        "9223372036854775807",
        "-9223372036854775807",
        "-9223372036854774783",
        "4611686293305294849",
        "-4611686293305294849",
        "16777217",
        "-1025",
    ]
    .iter()
    .enumerate()
    {
        let _ = writeln!(
            casts,
            "let s{i}: i64 = t_i64({v}); let u{i}: u64 = s{i} as u64;
             io.println(t_bits64(s{i} as f64)); io.println(t_bits32(s{i} as f32));
             io.println(t_bits64(u{i} as f64)); io.println(t_bits32(u{i} as f32));
             io.println(((u{i} as f64) as u64) as i64); io.println(((s{i} as f64) as i64));
             io.println(((u{i} as f32) as usize) as i64);"
        );
    }
    out.push((
        "conversion_rounding".into(),
        with(&format!(
            "fn main() -> i64 eff {{ io, ffi }} {{\n{casts}\nret 0; }}"
        )),
    ));
    out.push((
        "extern_abi".into(),
        with(
            r#"fn main() -> i64 eff { io, ffi } {
    io.println(g_i8() as i64); io.println(g_u8() as i64); io.println(g_i16() as i64);
    io.println(g_u16() as i64); io.println(g_i32() as i64); io.println(g_u32() as i64);
    io.println(g_bool() as i64);
    let r: f64 = t_mix(t_i64(1000), 1.5, -3, 2.25, 250, true, -300, 4000000000, -4.5, 8.5, -100);
    io.println(t_bits64(r));
    let s: f32 = t_fmix(1.5, -2.0, 3.25, 4.0, -5.5, 6.0);
    io.println(t_bits32(s));
    let x: i64 = t_i64(5);
    t_bump(x);
    io.println(x);
    let arr: [u8; 4] = [9, 8, 7, 6];
    io.println(t_sum(slice.from_array(arr, 1, 3)));
    ret x;
}"#,
        ),
    ));
    out.push((
        "internal_floats".into(),
        with(
            r#"struct P { a: f32, b: f64, c: i16, d: u32 }
fn mix(a: f64, b: i64, c: f32, d: f64, e: f32, f: i8, g: f64) -> f64 {
    ret a + (b as f64) * 2.0 + (c as f64) + d * 3.0 + (e as f64) * 5.0 + (f as f64) + g * 7.0;
}
fn half(x: f32) -> f32 { ret x / 2.0; }
fn bump(inout p: P) { p.b = p.b + 1.25; p.a = half(p.a); }
fn twice(inout v: f32) { v = v + v; }
fn main() -> i64 eff { io, ffi } {
    io.println(t_bits64(mix(t_f64(1.0), 2, 3.5, 4.0, 5.5, -6, 7.25)));
    let p: P = P { a: t_f32(9.0), b: t_f64(2.5), c: -5, d: 4000000000 };
    bump(p);
    io.println(t_bits32(p.a)); io.println(t_bits64(p.b));
    io.println(p.c as i64); io.println(p.d as i64);
    let q: f32 = t_f32(1.25);
    twice(q);
    io.println(t_bits32(q));
    let acc: f64 = 0.0;
    let i: i64 = 0;
    while i < 10 inv i >= 0 && i <= 10 dec 10 - i {
        acc = acc + t_f64(i as f64) / 4.0;
        i = i + 1;
    }
    ret acc as i64;
}"#,
        ),
    ));
    let elems = vec!["1"; 1200].join(", ");
    out.push((
        "large_frame".into(),
        format!(
            "fn main() -> i64 eff {{ io }} {{ let a: [i64; 1200] = [{elems}]; let s: i64 = 0; let i: i64 = 0;
             while i < 1200 inv i >= 0 && i <= 1200 dec 1200 - i {{ s = s + a[i]; i = i + 1; }} io.println(s); ret 3; }}"
        ),
    ));
    out
}

#[test]
fn clock_scales_large_counters_by_the_reported_frequency() {
    let prog = parse("fn main() -> i64 eff { clock, io } { io.println(clock.now_ns()); ret 0; }");
    let pe = compile_to_pe64_bytes(&prog).unwrap();
    if let Some((outcomes, err)) = execute(&[("clock.exe".into(), pe)]) {
        let got = &outcomes[0];
        assert_eq!(got.status, "0", "{err}");
        assert_eq!(got.code, "0");
        assert_eq!(got.stdout, b"34489520040213211\n");
    }
}

#[test]
fn executed_images_match_interpreter() {
    let hosts = hosts();
    let mut images = Vec::new();
    let mut expected = Vec::new();
    for (name, src) in programs() {
        let prog = parse(&src);
        let module = compile_to_ir(&prog, LowerOptions::default())
            .unwrap_or_else(|e| panic!("{name}: lower: {e}"));
        let res = interpret_entry_with_hosts(&module, &hosts)
            .unwrap_or_else(|e| panic!("{name}: interpret: {e}"));
        let InterpVal::Scalar(code) = res.ret else {
            panic!("{name}: non-scalar result")
        };
        let bytes = compile_to_pe64_bytes(&prog).unwrap_or_else(|e| panic!("{name}: {e}"));
        images.push((format!("{name}.exe"), bytes));
        expected.push((name, code as u32, res.stdout));
    }
    let Some((outcomes, stderr)) = execute(&images) else {
        return;
    };
    let mut failures = String::new();
    for ((name, code, stdout), got) in expected.iter().zip(&outcomes) {
        let want = String::from_utf8_lossy(stdout);
        let have = String::from_utf8_lossy(&got.stdout);
        let diff: Vec<_> = want
            .lines()
            .zip(have.lines())
            .enumerate()
            .filter(|(_, (w, h))| w != h)
            .take(8)
            .collect();
        if got.status != "0" || got.code != code.to_string() || want != have {
            let _ = writeln!(
                failures,
                "{name}: status={} code={} want_code={code} lines={}/{} first_diffs={diff:?}",
                got.status,
                got.code,
                have.lines().count(),
                want.lines().count()
            );
        }
    }
    assert!(failures.is_empty(), "{failures}\n{stderr}");
    eprintln!("executed {} images under x86_64", outcomes.len());
}

#[test]
fn mixed_spill_cycle_on_loop_and_exit_edges() {
    use word_ir::{
        BasicBlock, BlockId, Inst, IntrinsicKind, IrBinOp, IrType, Terminator, ValueId as V,
    };

    let prog = parse("fn main() -> i64 { ret 0; }");
    let mut module =
        compile_to_ir_with_opt(&prog, LowerOptions::default(), OptLevel::Fast).unwrap();
    module.used_intrinsics.insert(IntrinsicKind::IoPrintln);
    let func = &mut module.functions[0];
    func.value_types = vec![IrType::I64; 40];
    func.value_types[27] = IrType::Bool;
    let params = |start| (start..start + 12).map(|id| (V(id), IrType::I64)).collect();
    let mut rotate: Vec<_> = (15..24).map(V).collect();
    rotate.extend([V(14), V(14), V(26)]);
    func.blocks = vec![
        BasicBlock {
            id: BlockId(0),
            params: vec![],
            insts: (0..14)
                .map(|id| Inst::ConstInt {
                    dst: V(id),
                    val: match id {
                        11 => 0,
                        12 => 1,
                        13 => 3,
                        _ => 100 + i64::from(id),
                    },
                    ty: IrType::I64,
                })
                .collect(),
            term: Terminator::Jump {
                target: BlockId(1),
                args: (0..12).map(V).collect(),
            },
        },
        BasicBlock {
            id: BlockId(1),
            params: params(14),
            insts: vec![
                Inst::BinOp {
                    dst: V(26),
                    op: IrBinOp::Add,
                    lhs: V(25),
                    rhs: V(12),
                },
                Inst::BinOp {
                    dst: V(27),
                    op: IrBinOp::Lt,
                    lhs: V(26),
                    rhs: V(13),
                },
            ],
            term: Terminator::Branch {
                cond: V(27),
                then_bb: BlockId(1),
                then_args: rotate,
                else_bb: BlockId(2),
                else_args: (14..26).rev().map(V).collect(),
            },
        },
        BasicBlock {
            id: BlockId(2),
            params: params(28),
            insts: (28..40)
                .map(|id| Inst::Intrinsic {
                    kind: IntrinsicKind::IoPrintln,
                    dst: None,
                    dst_len: None,
                    args: vec![V(id)],
                })
                .collect(),
            term: Terminator::Return {
                val: Some(V(39)),
                len: None,
            },
        },
    ];
    check_ir_execution(&module, 102);
}

fn check_ir_execution(module: &word_ir::IrModule, code: i64) {
    word_ir::verify_module(module).unwrap();
    let expected = interpret_entry_with_hosts(module, &hosts()).unwrap();
    assert_eq!(expected.ret, InterpVal::Scalar(code));
    let pe = compile_ir_to_pe64_bytes(module).unwrap();
    let Some((out, stderr)) = execute(&[("ir.exe".into(), pe)]) else {
        return;
    };
    assert_eq!(out[0].status, "0", "{stderr}");
    assert_eq!(out[0].code, code.to_string());
    assert_eq!(out[0].stdout, expected.stdout);
}

mod popcount {
    include!("../../word-codegen-x64/tests/fixtures/popcount.rs");
}

#[test]
fn popcount_preserves_live_inputs() {
    let pe = compile_ir_to_pe64_bytes(&popcount::module()).unwrap();
    let baseline = popcount::without_popcnt(&pe);
    let images = [("count.exe".into(), pe), ("baseline.exe".into(), baseline)];
    if let Some((outcomes, stderr)) = execute(&images) {
        for out in outcomes {
            assert_eq!(out.status, "0", "{stderr}");
            assert_eq!(out.code, "42");
        }
    }
}

#[test]
fn memmove_preserves_swapped_and_repeated_pointer_operands() {
    use word_ir::{
        Inst, IntrinsicKind, IrBinOp, IrType, MemWidth, SlotId, StackSlot, Terminator, ValueId as V,
    };

    let prog = parse("fn main() -> i64 { ret 0; }");
    let mut module =
        compile_to_ir_with_opt(&prog, LowerOptions::default(), OptLevel::Fast).unwrap();
    module.used_intrinsics.insert(IntrinsicKind::MemMove);
    let func = &mut module.functions[0];
    func.slots = (0..3)
        .map(|id| StackSlot {
            id: SlotId(id),
            size: 8,
            align: 32,
        })
        .collect();
    func.value_types = vec![IrType::I64; 10];
    func.value_types[..3].fill(IrType::Ptr);
    let copy = |dst| Inst::Intrinsic {
        kind: IntrinsicKind::MemMove,
        dst: None,
        dst_len: None,
        args: vec![dst, V(2), V(3)],
    };
    let load = |dst, addr| Inst::Load {
        dst,
        addr,
        offset: 0,
        width: MemWidth::I64,
    };
    func.blocks[0].insts = vec![
        Inst::SlotAddr {
            dst: V(0),
            slot: SlotId(0),
        },
        Inst::SlotAddr {
            dst: V(1),
            slot: SlotId(1),
        },
        Inst::SlotAddr {
            dst: V(2),
            slot: SlotId(2),
        },
        Inst::ConstInt {
            dst: V(3),
            val: 8,
            ty: IrType::I64,
        },
        Inst::ConstInt {
            dst: V(4),
            val: 21,
            ty: IrType::I64,
        },
        Inst::Store {
            addr: V(2),
            val: V(4),
            offset: 0,
            width: MemWidth::I64,
        },
        Inst::MemZero { dst: V(1), size: 8 },
        copy(V(1)),
        copy(V(2)),
        Inst::MemCopy {
            dst: V(0),
            src: V(1),
            size: 8,
        },
        load(V(5), V(0)),
        load(V(6), V(1)),
        load(V(7), V(2)),
        Inst::BinOp {
            dst: V(8),
            op: IrBinOp::Add,
            lhs: V(5),
            rhs: V(6),
        },
        Inst::BinOp {
            dst: V(9),
            op: IrBinOp::Add,
            lhs: V(8),
            rhs: V(7),
        },
    ];
    func.blocks[0].term = Terminator::Return {
        val: Some(V(9)),
        len: None,
    };
    check_ir_execution(&module, 63);
}

#[test]
fn stack_arguments_straddle_slices_and_hidden_sret_in_both_modes() {
    let src = r#"
struct ResultPair { x: i64, y: i64 }
fn choose(a: i64, b: i64, c: i64, s: Slice<u8>, d: i64) -> Slice<u8> {
    if a + b + c == d { ret s; }
    ret "bad";
}
fn pack(a: i64, b: i64, s: Slice<u8>, c: i64, d: i64, e: i64, f: i64, g: i64) -> ResultPair eff { ffi } {
    let n: i64 = t_i64(s.len);
    ret ResultPair { x: a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7, y: slice.load_u8(s, 1) + n };
}
fn main() -> i64 eff { ffi, io } {
    let n: i64 = t_i64(9);
    let s: Slice<u8> = choose(n, n, 3, "hello", 21);
    let p: ResultPair = pack(n, 2, s, 3, 4, n, 6, n);
    io.println(p.x);
    io.println(s);
    ret p.y;
}
"#;
    let prog = parse(&format!("{PRELUDE}{src}"));
    let mut images = Vec::new();
    for level in [OptLevel::Fast, OptLevel::Release] {
        let module = compile_to_ir_with_opt(&prog, LowerOptions::default(), level).unwrap();
        let expected = interpret_entry_with_hosts(&module, &hosts()).unwrap();
        assert_eq!(expected.ret, InterpVal::Scalar(106));
        assert_eq!(expected.stdout, b"182\nhello\n");
        let pe = compile_ir_to_pe64_bytes(&module).unwrap();
        assert_eq!(pe, compile_ir_to_pe64_bytes(&module).unwrap());
        images.push((format!("abi_{level:?}.exe"), pe));
    }
    let Some((out, stderr)) = execute(&images) else {
        return;
    };
    for actual in out {
        assert_eq!(actual.status, "0", "{stderr}");
        assert_eq!(actual.code, "106");
        assert_eq!(actual.stdout, b"182\nhello\n");
    }
}

const EXPORTS: &str = r#"
extern "C" fn x_add(a: i64, b: i8, c: u8, d: bool, e: i16, f: u32) -> i64 {
    ret a + (b as i64) + (c as i64) * 3 + (d as i64) * 7 + (e as i64) * 11 + (f as i64) * 13;
}
extern "C" fn x_fmix(a: f64, b: f32, c: i64, d: f64, e: f32, f: f64, g: u8, h: bool, i: i8) -> f64 {
    ret a + (b as f64) * 2.0 + (c as f64) * 3.0 + d * 5.0 + (e as f64) * 7.0 + f * 11.0
        + (g as f64) * 13.0 + ((h as i64) as f64) * 17.0 + (i as f64) * 19.0;
}
extern "C" fn x_f32(a: f32, b: f32) -> f32 { ret a * b + a; }
extern "C" fn x_bool(v: i64) -> bool { ret v > 0; }
extern "C" fn x_narrow(v: i8) -> i8 { ret v; }
extern "C" fn x_u64(a: u64, b: u64) -> u64 { ret a / b; }
extern "C" fn x_inout(inout v: i64) { v = v * 3; }
extern "C" fn x_slice(view s: Slice<u8>) -> i64 { ret slice.load_u8(s, 0) * 100 + s.len; }
extern "C" fn x_const() -> f64 { ret 2.5; }
extern "C" fn x_const32() -> f32 { ret -1.5; }
extern "C" fn x_busy() -> i64 eff { io, ffi } {
    let a: i64 = t_i64(1);
    let b: i64 = t_i64(2);
    let c: i64 = t_i64(3);
    let e: i64 = t_i64(4);
    let f: i64 = t_i64(5);
    let g: i64 = t_i64(6);
    let h: i64 = t_i64(7);
    let i: i64 = t_i64(8);
    let s: f32 = x_f32(t_f32(2.0), 3.0);
    let d: f64 = x_fmix(x_const(), s, 1, 2.0, x_const32(), 3.0, 4, true, -5);
    io.println(d as i64);
    io.println(a + b * 2 + c * 3 + e * 4 + f * 5 + g * 6 + h * 7 + i * 8);
    ret (d as i64) + (x_u64(100, 7) as i64);
}
"#;

fn exports_source() -> String {
    format!("{PRELUDE}\n{EXPORTS}\nfn main() -> i64 eff {{ io, ffi }} {{ ret x_busy(); }}")
}

#[test]
fn exported_functions_follow_the_c_abi() {
    let prog = parse(&exports_source());
    let bytes = compile_to_pe64_bytes(&prog).expect("compile");
    let module = compile_to_ir(&prog, LowerOptions::default()).expect("lower");
    let hosts = hosts();
    let call = |name: &str, args: &[i64]| {
        let r = interpret_fn_with_hosts(&module, name, args, &hosts)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        match r.ret {
            InterpVal::Scalar(v) => (v, r.stdout),
            other => panic!("{name}: {other:?}"),
        }
    };
    let g = 0xC3C3_C3C3_C3C3_C300_u64 as i64;
    let d = |v: f64| v.to_bits() as i64;
    let s = |v: f32| i64::from(v.to_bits());
    let mut want = String::new();
    let mut line = |v: i64| {
        let _ = writeln!(want, "{v}");
    };
    line(
        call(
            "x_add",
            &[
                1000,
                g | 0xfb,
                g | 200,
                g | 1,
                g | 0xfffe,
                0xFFFF_FFFF_0000_0007_u64 as i64,
            ],
        )
        .0,
    );
    line(
        call(
            "x_fmix",
            &[
                d(1.5),
                s(2.25),
                -3,
                d(4.125),
                s(5.5),
                d(-6.75),
                g | 250,
                g | 1,
                g | 0x80,
            ],
        )
        .0,
    );
    line(call("x_f32", &[s(1.5), s(-0.25)]).0);
    line(call("x_bool", &[5]).0);
    line(call("x_bool", &[-5]).0);
    line(call("x_narrow", &[g | 0x9c]).0);
    line(call("x_u64", &[-16, 7]).0);
    line(42);
    line(303);
    line(call("x_const", &[]).0);
    line(call("x_const32", &[]).0);
    let (busy, mut printed) = call("x_busy", &[]);
    printed.extend_from_slice(format!("{busy}\n").as_bytes());
    want.push_str(&String::from_utf8(printed).expect("utf8"));

    let main = interpret_entry_with_hosts(&module, &hosts).expect("main");
    let InterpVal::Scalar(code) = main.ret else {
        panic!("non-scalar")
    };
    let Some((out, stderr)) = execute(&[
        ("exports.exe".to_string(), bytes.clone()),
        ("main_of_lib.exe".to_string(), bytes),
    ]) else {
        return;
    };
    assert_eq!(out[0].status, "0", "{stderr}");
    assert_eq!(String::from_utf8_lossy(&out[0].stdout), want, "{stderr}");
    assert_eq!(out[1].code, (code as u32).to_string(), "{stderr}");
    assert_eq!(out[1].stdout, main.stdout, "{stderr}");
}

fn u16_at(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes(b[o..o + 2].try_into().expect("u16"))
}

fn u32_at(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(b[o..o + 4].try_into().expect("u32"))
}

fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().expect("u64"))
}

fn offset(pe: &[u8], rva: u32) -> usize {
    let hdr = u32_at(pe, 0x3c) as usize;
    let table = hdr + 24 + u16_at(pe, hdr + 20) as usize;
    (0..u16_at(pe, hdr + 6) as usize)
        .map(|i| table + 40 * i)
        .find_map(|s| {
            let (vsize, va, raw) = (u32_at(pe, s + 8), u32_at(pe, s + 12), u32_at(pe, s + 20));
            (rva >= va && rva < va + vsize).then(|| (rva - va + raw) as usize)
        })
        .unwrap_or_else(|| panic!("unmapped rva {rva:#x}"))
}

fn cstr(pe: &[u8], o: usize) -> String {
    let n = pe[o..].iter().position(|&b| b == 0).expect("nul");
    String::from_utf8(pe[o..o + n].to_vec()).expect("utf8")
}

fn directory(pe: &[u8], index: usize) -> (u32, u32) {
    let at = u32_at(pe, 0x3c) as usize + 24 + 112 + 8 * index;
    (u32_at(pe, at), u32_at(pe, at + 4))
}

fn imports(pe: &[u8]) -> Vec<(String, Vec<String>)> {
    let (rva, size) = directory(pe, 1);
    let (iat_rva, iat_size) = directory(pe, 12);
    let mut at = offset(pe, rva);
    let mut out = Vec::new();
    while u32_at(pe, at + 12) != 0 {
        let (ilt, iat) = (u32_at(pe, at), u32_at(pe, at + 16));
        assert!(
            iat >= iat_rva && iat < iat_rva + iat_size,
            "IAT outside directory 12"
        );
        let mut names = Vec::new();
        for i in 0.. {
            let a = u64_at(pe, offset(pe, ilt) + 8 * i);
            let b = u64_at(pe, offset(pe, iat) + 8 * i);
            assert_eq!(a, b, "ILT and IAT must agree on disk");
            if a == 0 {
                break;
            }
            assert_eq!(a % 2, 0, "hint/name entries are 2-byte aligned");
            names.push(cstr(pe, offset(pe, a as u32) + 2));
        }
        out.push((cstr(pe, offset(pe, u32_at(pe, at + 12))), names));
        at += 20;
    }
    assert!(pe[at..at + 20].iter().all(|&b| b == 0));
    assert_eq!(size as usize, 20 * (out.len() + 1));
    out
}

fn exports(pe: &[u8]) -> Vec<String> {
    let (rva, size) = directory(pe, 0);
    if rva == 0 {
        assert_eq!(size, 0);
        return Vec::new();
    }
    let dir = offset(pe, rva);
    let count = u32_at(pe, dir + 24) as usize;
    assert_eq!(u32_at(pe, dir + 20) as usize, count);
    (0..count)
        .map(|i| {
            let code = u32_at(pe, offset(pe, u32_at(pe, dir + 28)) + 4 * i);
            assert!(code >= 0x1000 && code < rva, "export must point into .text");
            assert_eq!(
                u16_at(pe, offset(pe, u32_at(pe, dir + 36)) + 2 * i) as usize,
                i
            );
            cstr(
                pe,
                offset(pe, u32_at(pe, offset(pe, u32_at(pe, dir + 32)) + 4 * i)),
            )
        })
        .collect()
}

fn objdump(bytes: &[u8], flag: &str) -> String {
    let dir = TempDir::new();
    let path = dir.0.join("image.exe");
    std::fs::write(&path, bytes).expect("write");
    objdump::inspect(&path, flag)
}

#[test]
fn msvcrt_imports_are_a_separate_sorted_descriptor() {
    let src = r#"
        extern "C" { fn puts(view s: Slice<u8>) -> i32; fn labs(v: i64) -> i64; fn abs(v: i32) -> i32; }
        fn main() -> i64 eff { ffi, io } {
            let a: i64 = labs(-4);
            let b: i64 = abs(-5) as i64;
            io.println(a + b);
            ret 0;
        }
    "#;
    let pe = compile_to_pe64_bytes(&parse(src)).expect("compile");
    assert_eq!(
        imports(&pe),
        vec![
            (
                "KERNEL32.dll".to_string(),
                ["ExitProcess", "GetStdHandle", "WriteFile", "GetConsoleMode"]
                    .map(String::from)
                    .to_vec()
            ),
            (
                "msvcrt.dll".to_string(),
                ["abs", "fflush", "labs"].map(String::from).to_vec()
            ),
        ]
    );
    assert!(exports(&pe).is_empty());
    let dump = objdump(&pe, "-p");
    for needle in ["KERNEL32.dll", "msvcrt.dll", "labs", "abs", "fflush"] {
        assert!(dump.contains(needle), "missing {needle} in\n{dump}");
    }
    assert_eq!(pe, compile_to_pe64_bytes(&parse(src)).expect("again"));
}

#[test]
fn programs_without_externs_import_no_crt() {
    let pe = compile_to_pe64_bytes(&parse("fn main() -> i64 { ret 1; }")).expect("compile");
    assert_eq!(
        imports(&pe),
        vec![("KERNEL32.dll".to_string(), vec!["ExitProcess".to_string()])]
    );
    assert!(exports(&pe).is_empty());
}

#[test]
fn export_directory_lists_c_functions_sorted() {
    let pe = compile_to_pe64_bytes(&parse(&exports_source())).expect("compile");
    assert_eq!(
        exports(&pe),
        [
            "x_add",
            "x_bool",
            "x_busy",
            "x_const",
            "x_const32",
            "x_f32",
            "x_fmix",
            "x_inout",
            "x_narrow",
            "x_slice",
            "x_u64"
        ]
    );
    let dump = objdump(&pe, "-p");
    assert!(dump.contains("x_fmix"), "{dump}");
}

#[test]
fn disassembly_uses_sse2_and_unsigned_forms() {
    let mut asm = String::new();
    for (name, src) in programs() {
        let pe = compile_to_pe64_bytes(&parse(&src)).unwrap_or_else(|e| panic!("{name}: {e}"));
        let text = objdump(&pe, "-d");
        assert!(
            !text.contains("<unknown>") && !text.contains("(bad)"),
            "{name}"
        );
        asm.push_str(&text);
    }
    let insns: Vec<(String, String)> = asm
        .lines()
        .filter_map(|line| {
            let (_, rest) = line.split_once(':')?;
            let mut tokens = rest
                .split_whitespace()
                .skip_while(|t| t.len() == 2 && t.bytes().all(|b| b.is_ascii_hexdigit()));
            let op = tokens.next()?.to_string();
            let args = tokens.next().unwrap_or("").to_string();
            Some((op, args))
        })
        .collect();
    for alts in [
        &["addsd"][..],
        &["subsd"],
        &["mulsd"],
        &["divsd"],
        &["addss"],
        &["subss"],
        &["mulss"],
        &["divss"],
        &["ucomisd"],
        &["ucomiss"],
        &["cvtsi2sd", "cvtsi2sdq"],
        &["cvtsi2ss", "cvtsi2ssq"],
        &["cvttsd2si", "cvttsd2siq"],
        &["cvtsd2ss"],
        &["cvtss2sd"],
        &["maxsd"],
        &["minsd"],
        &["movq"],
        &["movd"],
        &["divq", "div"],
        &["idivq", "idiv"],
        &["cmovaq", "cmova"],
        &["cmovbq", "cmovb"],
        &["setb"],
        &["seta"],
        &["setnp"],
        &["movsbq"],
        &["movzwl"],
        &["movswq"],
        &["movslq"],
    ] {
        assert!(
            insns.iter().any(|(op, _)| alts.contains(&op.as_str())),
            "missing {}",
            alts[0]
        );
    }
    assert!(
        insns
            .iter()
            .any(|(op, args)| matches!(op.as_str(), "callq" | "call") && args.starts_with('*')),
        "missing indirect call"
    );
}

#[test]
fn unsupported_intrinsics_still_fail_closed_with_externs() {
    let err = compile_to_pe64_bytes(&parse(
        r#"extern "C" fn abs(v: i32) -> i32;
           fn main() -> i64 eff { ffi, os } { ret (abs(-1) as i64) + os.syscall6(39, 0, 0, 0, 0, 0, 0); }"#,
    ))
    .expect_err("os.syscall6 is not available on PE32+");
    assert!(err.contains("os.syscall6"), "{err}");
}
