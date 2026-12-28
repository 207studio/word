mod support;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use support::Scratch;

fn compiler(dir: &Scratch, args: &[&str]) -> Output {
    dir.wordc(args)
        .args(["main.word", "--jobs=1", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap()
}

fn checked(dir: &Scratch, args: &[&str], code: i32) -> Output {
    let output = compiler(dir, args);
    assert_eq!(output.status.code(), Some(code), "{args:?}: {output:?}");
    output
}

#[test]
fn higher_order_values_and_effect_bounds_are_independent_of_argument_syntax() {
    let dir = Scratch::new();
    let source = "
fn inc(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn dbl(n: i64) -> i64 { ret wrapping_mul(n, 2); }
fn pick(b: bool) -> fn(i64) -> i64 { ret if b { inc } else { dbl }; }
fn apply(f: fn(i64) -> i64, x: i64) -> i64 { ret f(x); }
fn forward<F: Fn(i64) -> i64 eff { io }>(f: F, n: i64) -> i64 eff { io } { ret f(n); }
fn factory() -> fn(i64) -> i64 { ret inc; }
fn fetch<T>(f: fn() -> T) -> T { ret f(); }
fn main() -> i64 eff { io } {
    let a: fn(fn(i64) -> i64, i64) -> i64 = apply;
    let b: fn(fn(i64) -> i64, i64) -> i64 eff { io } = forward;
    let create: fn() -> fn(i64) -> i64 = factory;
    let f = pick(true);
    let xs: [fn(i64) -> i64; 2] = [f, pick(false)];
    if a(inc, 41) != 42 || a(xs[1], 21) != 42 { ret 1; }
    if forward(f, 41) != forward(xs[0], 41) { ret 2; }
    if b(inc, 41) != 42 { ret 3; }
    if fetch::<fn(i64) -> i64>(create)(41) != 42 { ret 4; }
    if fetch(create)(41) != 42 { ret 5; }
    ret forward(xs[1], 21);
}
";
    fs::write(dir.0.join("main.word"), source).unwrap();
    checked(&dir, &["run", "--interp", "--leak-check"], 42);
    checked(&dir, &["run", "--release"], 42);
}

#[test]
fn stored_literals_respect_shadowing_of_module_constants() {
    let dir = Scratch::new();
    for (binding, local) in [("N", ""), ("n", "let N = n;"), ("n", "")] {
        fs::write(
            dir.0.join("main.word"),
            format!(
                "const N: i64 = 42;
fn make({binding}: i64) -> fn() -> i64 {{ {local} ret || N; }}
fn main() -> i64 {{ ret make(1)(); }}"
            ),
        )
        .unwrap();
        if binding == "n" && local.is_empty() {
            checked(&dir, &["run", "--interp", "--leak-check"], 42);
        } else {
            let out = compiler(&dir, &["verify", "--no-cache"]);
            assert!(
                !out.status.success()
                    && String::from_utf8_lossy(&out.stderr).contains("E_CLOSURE_ESCAPE"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn stored_calls_share_runtime_semantics() {
    let dir = Scratch::new();
    let program = "
struct Handler<T> { run: fn(T) -> T }
fn inc(x: i64) -> i64 { ret wrapping_add(x, 1); }
fn twice(x: i64) -> i64 { ret wrapping_mul(x, 2); }
fn choose(b: bool) -> fn(i64) -> i64 { ret if b { twice } else { inc }; }
fn wrap(f: fn(i64) -> i64) -> Handler<i64> { ret Handler { run: f }; }
fn relay(f: fn(i64) -> i64) -> Handler<i64> { ret wrap(f); }
fn apply(f: fn(i64) -> i64, n: i64) -> i64 { ret f(n); }
fn invoke<T>(h: Handler<T>, x: T) -> T { ret h.run(x); }
fn forward<F: Fn(i64) -> i64>(f: F, n: i64) -> i64 { ret f(n); }
fn main() -> i64 {
    let h = relay(choose(true));
    let fs: [fn(i64) -> i64; 3] = [inc, h.run, |x| wrapping_add(x, 3)];
    if apply(h.run, 21) != 42 { ret 1; }
    if apply(fs[0], 6) != 7 { ret 2; }
    if choose(false)(10) != 11 { ret 3; }
    if invoke(h, 9) != 18 { ret 4; }
    if forward(fs[1], 10) != 20 { ret 5; }
    let update: fn(inout i64) -> () eff {} = |inout x| { x = wrapping_add(x, 1); };
    let n = 38;
    update(n);
    ret fs[2](n);
}
";
    fs::write(dir.0.join("main.word"), program).unwrap();
    for args in [&["fmt", "main.word"][..], &["fmt", "--check", "main.word"]] {
        let out = dir.wordc(args).output().unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    let verification = checked(&dir, &["verify", "--no-cache"], 0);
    assert!(
        !String::from_utf8_lossy(&verification.stderr).contains("W_UNVERIFIED_GENERIC"),
        "{verification:?}"
    );
    let ir = dir
        .wordc(&["ir", "main.word", "--no-opt"])
        .output()
        .unwrap();
    assert!(ir.status.success(), "{ir:?}");
    assert!(
        String::from_utf8_lossy(&ir.stdout).contains("call_table "),
        "{ir:?}"
    );
    let out = checked(&dir, &["run", "--interp", "--leak-check"], 42);
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("live_heap_blocks=0"),
        "{out:?}"
    );
    for (target, magic) in [
        ("linux-x64", b"\x7fELF".as_slice()),
        ("windows-x64", b"MZ"),
        ("macos-arm64", b"\xcf\xfa\xed\xfe"),
        ("wasm32", b"\0asm"),
    ] {
        checked(
            &dir,
            &["build", &format!("--target={target}"), "-o", target],
            0,
        );
        let path = dir.0.join(target);
        assert!(fs::read(&path).unwrap().starts_with(magic), "{target}");
        if target == "macos-arm64" && cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            let out = Command::new(path).output().unwrap();
            assert_eq!(out.status.code(), Some(42), "{out:?}");
        }
    }
    let wasm = Command::new("node")
        .current_dir(&dir.0)
        .args([
            "-e",
            r#"
            const mod = new WebAssembly.Module(require('fs').readFileSync('wasm32'));
            const n = new WebAssembly.Instance(mod).exports.main();
            if (n !== 42n) throw Error(String(n));
        "#,
        ])
        .output()
        .unwrap();
    assert!(wasm.status.success(), "{wasm:?}");
}

#[test]
fn cached_dispatch_tracks_target_changes_and_effects() {
    let dir = Scratch::new();
    for (target, number) in [("inc", 42), ("dec_one", 40)] {
        fs::write(
            dir.0.join("main.word"),
            format!(
                "
fn inc(x: i64) -> i64 {{ ret wrapping_add(x, 1); }}
fn dec_one(x: i64) -> i64 {{ ret wrapping_sub(x, 1); }}
fn log(view x: i64) eff {{ io }} {{ io.println(x); }}
fn main() -> i64 eff {{ io }} {{
    let f: fn(i64) -> i64 = {target};
    let output: fn(view i64) -> () eff {{ io }} = log;
    let n = f(41);
    output(n);
    ret n;
}}"
            ),
        )
        .unwrap();
        let out = checked(&dir, &["run", "--interp"], number);
        assert_eq!(out.stdout, format!("{number}\n").as_bytes());
    }
}

#[test]
fn release_relinks_when_live_targets_change_order() {
    let dir = Scratch::new();
    for (order, expected) in [("inc, dec_one", b"42\n40\n"), ("dec_one, inc", b"40\n42\n")] {
        let source = r#"
fn inc(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn dec_one(n: i64) -> i64 { ret wrapping_sub(n, 1); }
fn main() -> i64 eff { io } {
    let fs: [fn(i64) -> i64; 2] = [ORDER];
    io.println(fs[0](41));
    io.println(fs[1](41));
    ret 0;
}"#;
        fs::write(dir.0.join("main.word"), source.replace("ORDER", order)).unwrap();
        let warm = checked(&dir, &["run", "--release"], 0);
        let cold = checked(&dir, &["run", "--release", "--no-cache"], 0);
        assert_eq!(&warm.stdout, expected);
        assert_eq!(cold.stdout, warm.stdout);
    }
}

#[test]
fn owning_arguments_are_consumed_once() {
    let dir = Scratch::new();
    let source = "
struct Item { value: i64 }
drop Item(self) eff { io } { io.println(self.value); }
fn take(own x: Item) -> i64 eff { io } { ret x.value; }
fn main() -> i64 eff { io } {
    let f: fn(own Item) -> i64 eff { io } = take;
    let t = Item { value: 42 };
    ret f(t);
}";
    fs::write(dir.0.join("main.word"), source).unwrap();
    let out = checked(&dir, &["run", "--interp", "--leak-check"], 42);
    assert_eq!(out.stdout, b"42\n");
    fs::write(
        dir.0.join("main.word"),
        source.replace("ret f(t)", "f(t); ret f(t)"),
    )
    .unwrap();
    let rejected = checked(&dir, &["verify"], 1);
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("E_USE_AFTER_MOVE"),
        "{rejected:?}"
    );
}

#[test]
fn invalid_storage_and_indirect_calls_are_rejected() {
    let dir = Scratch::new();
    for (body, code) in [
        (
            "let f: fn(i64) -> i64 = |x| wrapping_add(x, n); ret f(1)",
            "E_CLOSURE_ESCAPE",
        ),
        (
            "let f: fn(i64) -> i64 = checked; ret f(1)",
            "E_CLOSURE_ESCAPE",
        ),
        ("let f: fn(i64) -> i64 = bump; ret 0", "E_CLOSURE_MODE"),
        ("let f: fn(i64) -> i64 = emit; ret 0", "E_CLOSURE_EFFECT"),
        (
            "let f: fn(i64) -> i64 eff { io } = id; ret 0",
            "E_CLOSURE_EFFECT",
        ),
        ("let f: fn(bool) -> i64 = id; ret 0", "E_TYPE_MISMATCH"),
        ("let f: fn(i64) -> bool = id; ret 0", "E_TYPE_MISMATCH"),
        ("let f: fn(i64) -> i64 = id; ret f(true)", "E_TYPE_MISMATCH"),
        ("let f: fn(i64) -> i64 = id; ret f()", "E_CLOSURE_ARITY"),
        ("let f: fn(i64) -> i64 = id; ret f", "E_TYPE_MISMATCH"),
        (
            "let f: fn(inout i64) -> i64 = bump; ret f(1)",
            "E_TYPE_MISMATCH",
        ),
        (
            "let f: fn(i64) -> i64 = |x| { io.println(x); ret x }; ret 0",
            "E_EFFECT_DENIED",
        ),
        (
            "let f: fn(i64) -> i64 = id; let h = H { run: f }; ret h.run(true)",
            "E_TYPE_MISMATCH",
        ),
        (
            "let f: fn(i64) -> i64 = id; let h = H { run: f }; h.run = emit; ret 0",
            "E_CLOSURE_EFFECT",
        ),
        (
            "let a: [fn(i64) -> i64; 2] = [id, bump]; ret 0",
            "E_CLOSURE_MODE",
        ),
        (
            "let f: fn(i64) -> i64 = id; let g: fn(bool) -> i64 = f; ret g(true)",
            "E_TYPE_MISMATCH",
        ),
        (
            "let f: fn(i64) -> i64 eff { io } = emit; ret f(n)",
            "E_EFFECT_DENIED",
        ),
        (
            "let f: fn() -> i64 = cycle; ret f()",
            "E_RECURSION_NON_TOTAL",
        ),
    ] {
        fs::write(
            dir.0.join("main.word"),
            format!(
                "
struct H {{ run: fn(i64) -> i64 }}
fn checked(x: i64) -> i64 req x > 0 {{ ret x; }}
fn id(x: i64) -> i64 {{ ret x; }}
fn bump(inout x: i64) -> i64 {{ x = 1; ret x; }}
fn emit(x: i64) -> i64 eff {{ io }} {{ io.println(x); ret x; }}
fn cycle() -> i64 {{ let n = 41; {body}; }}
fn main() -> i64 {{ ret cycle(); }}
"
            ),
        )
        .unwrap();
        let out = compiler(&dir, &["verify"]);
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains(code),
            "{body}: {out:?}"
        );
    }
}

fn linked_workspace() -> Scratch {
    let dir = Scratch::new();
    for name in ["app", "dep"] {
        fs::create_dir_all(dir.0.join(name).join("src")).unwrap();
    }
    fs::write(
        dir.0.join("Word.toml"),
        "[workspace]\nmembers = [\"dep\", \"app\"]\n",
    )
    .unwrap();
    fs::write(
        dir.0.join("dep/Word.toml"),
        "[package]\nname = \"dep\"\nkind = \"lib\"\nallowed_effects = []\n",
    )
    .unwrap();
    fs::write(dir.0.join("app/Word.toml"), "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"src/lib.word\"\nallowed_effects = []\n[dependencies]\ndep = { path = \"../dep\" }\n").unwrap();
    dir
}

#[test]
fn application_supplies_the_first_concrete_handler() {
    let dir = linked_workspace();
    let dep = dir.0.join("dep/src/lib.word");
    let app = dir.0.join("app/src/lib.word");
    let library = "
pub struct Handler { run: fn(i64) -> i64 }
pub fn invoke(view h: Handler, n: i64) -> i64 { ret h.run(n); }
";
    let generic = "
pub struct Handler<T> { run: fn(T) -> T }
fn call<T>(view h: Handler<T>, n: T) -> T { ret h.run(n); }
pub fn invoke(view h: Handler<i64>, n: i64) -> i64 { ret call(h, n); }
";
    fs::write(
        &app,
        "
use dep::*;
fn inc(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn main() -> i64 {
    let h = Handler { run: inc };
    ret invoke(h, 41);
}
",
    )
    .unwrap();
    for source in [library, generic] {
        fs::write(&dep, source).unwrap();
        let out = dir
            .wordc(&["ws", "run", ".", "--crate=app", "--no-cache"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(42), "{out:?}");
        fs::write(&dep, source.replace("i64 { ret", "i64 ens ret == n { ret")).unwrap();
        let out = dir
            .wordc(&["ws", "verify", ".", "--no-cache"])
            .output()
            .unwrap();
        assert!(
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("E_POSTCOND_FAIL"),
            "{out:?}"
        );
    }
}

#[test]
fn linked_targets_keep_private_items_private() {
    let dir = linked_workspace();
    fs::write(
        dir.0.join("dep/src/lib.word"),
        "
fn inc(x: i64) -> i64 { ret wrapping_add(x, 1); }
pub fn choose() -> fn(i64) -> i64 { ret inc; }
",
    )
    .unwrap();
    let path = dir.0.join("app/src/lib.word");
    fs::write(
        &path,
        "
use dep::choose;
fn twice(x: i64) -> i64 { ret wrapping_mul(x, 2); }
fn main() -> i64 {
    let local: fn(i64) -> i64 = twice;
    let remote = choose();
    if remote(41) != 42 { ret 1; }
    ret local(21);
}
",
    )
    .unwrap();
    let out = dir
        .wordc(&["ws", "run", ".", "--crate=app", "--no-cache"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(42), "{out:?}");
    fs::write(
        &path,
        "use dep::inc; fn main() -> i64 { let f: fn(i64) -> i64 = inc; ret f(41); }",
    )
    .unwrap();
    let out = dir
        .wordc(&["ws", "verify", ".", "--no-cache"])
        .output()
        .unwrap();
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("private"),
        "{out:?}"
    );
}
