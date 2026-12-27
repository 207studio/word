mod support;

use std::fs;
use std::process::{Command, Output};
use support::Scratch;

const PROGRAM: &str = r#"pub fn counts(x: i64, pop: i64, leading: i64, trailing: i64) -> bool {
    let u = bits_i64_to_u64(x);
    let a: i64{0..=64} = bits.popcount(x);
    let b: i64{0..=64} = bits.clz(x);
    let c: i64{0..=64} = bits.ctz(x);
    ret a == pop && b == leading && c == trailing && bits.popcount(u) == pop && bits.clz(u) == leading && bits.ctz(u) == trailing;
}

pub fn root(x: f64) -> f64 {
    ret math.sqrt_f64(x);
}

fn main() -> i64 {
    let xs = [0, -1, 40, -9223372036854775808];
    let pops = [0, 64, 2, 1];
    let heads = [64, 0, 58, 0];
    let tails = [64, 0, 3, 63];
    for i in 0..4 {
        if !counts(xs[i], pops[i], heads[i], tails[i]) { ret 1; }
        let x = i as f64;
        if root(x * x) != x { ret 2; }
    }
    if root(0.25) != 0.5 { ret 3; }
    let nan = root(-1.0);
    if nan == nan { ret 4; }
    if 1.0 / root(-0.0) >= 0.0 { ret 5; }
    ret 42;
}
"#;

fn wordc(case: &Scratch, args: &[&str], status: i32) -> Output {
    let out = case
        .wordc(args)
        .args(["probe.word", "--no-cache", "--jobs=1"])
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(status), "{args:?} {out:?}");
    out
}

#[test]
fn new_namespaces_respect_existing_local_receivers() {
    let case = Scratch::new();
    let src = r#"struct Counter { n: i64 }
impl Counter {
    fn clz(view self, x: i64) -> i64 { ret self.n; }
    fn sqrt_f64(view self, x: i64) -> i64 { ret self.n; }
    fn sleep_ms(view self, x: i64) -> i64 { ret self.n; }
}
fn read(view bits: Counter) -> i64 { ret bits.clz(1); }
fn main() -> i64 {
    if bits.clz(1) != 63 { ret 1; }
    let bits = Counter { n: 42 };
    let math = bits;
    let time = bits;
    if bits.n != 42 || read(bits) != 42 { ret 2; }
    if math.sqrt_f64(9) != 42 || time.sleep_ms(1) != 42 { ret 3; }
    ret bits.clz(1);
}"#;
    fs::write(case.0.join("probe.word"), src).unwrap();
    wordc(&case, &["run", "--interp"], 42);
    wordc(&case, &["run", "--release"], 42);
}

#[test]
fn dynamic_operands_across_targets() {
    let case = Scratch::new();
    fs::write(case.0.join("probe.word"), PROGRAM).unwrap();
    wordc(&case, &["run", "--interp"], 42);
    wordc(&case, &["run"], 42);
    for target in ["linux-arm64", "linux-x64", "windows-x64", "wasm32"] {
        wordc(
            &case,
            &["build", &format!("--target={target}"), "-o", target],
            0,
        );
    }
    let node = Command::new("node")
        .current_dir(&case.0)
        .args([
            "-e",
            r#"
const mod = new WebAssembly.Module(require("fs").readFileSync("wasm32"));
const { main, counts, root } = new WebAssembly.Instance(mod).exports;
if (main() !== 42n) throw Error("unexpected main result");
for (let i = 0n; i < 64n; i++) {
    if (counts(1n << i, 1n, 63n - i, i) !== 1n) throw Error(String(i));
}
if (counts(0n, 0n, 0n, 0n) !== 0n) throw Error("zero counts");
if (root(0x7ff0000000000000n) !== 0x7ff0000000000000n) throw Error("infinity");
if (root(1n) !== 0x1e60000000000000n) throw Error("smallest subnormal");
"#,
        ])
        .output()
        .expect("Node is required for wasm32 execution");
    assert!(node.status.success(), "{node:?}");
}

fn rejects(source: &str, code: &str) {
    let case = Scratch::new();
    fs::write(case.0.join("probe.word"), source).unwrap();
    let out = wordc(&case, &["verify"], 1);
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(code),
        "{source} {out:?}"
    );
}

#[test]
fn exact_operand_types_and_arity() {
    for expr in [
        "math.sqrt_f64(1)",
        "math.sqrt_f64(x)",
        "bits.popcount(y)",
        "bits.clz(true)",
        "bits.ctz(z)",
        "bits.clz(1.0)",
    ] {
        rejects(
            &format!("fn f(x: f32, y: u8, z: usize) {{ {expr}; }}"),
            "E_TYPE_MISMATCH",
        );
    }
    for name in ["math.sqrt_f64", "bits.popcount", "bits.clz", "bits.ctz"] {
        for args in ["", "1, 2"] {
            rejects(&format!("fn f() {{ {name}({args}); }}"), "E_ARITY_MISMATCH");
        }
    }
}

#[test]
fn counts_can_reach_both_ends_of_the_proven_range() {
    for name in ["popcount", "clz", "ctz"] {
        for range in ["0..=63", "1..=64"] {
            rejects(
                &format!("fn f(x: u64) -> i64{{{range}}} {{ ret bits.{name}(x); }}"),
                "E_POSTCOND_FAIL",
            );
        }
    }
}
