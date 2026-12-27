mod support;

use std::path::Path;
use std::process::Output;
use support::Scratch;

fn wordc(source: &str, args: &[&str]) -> Output {
    let dir = Scratch::new();
    std::fs::write(dir.0.join("main.word"), source).unwrap();
    dir.wordc(args)
        .args(["main.word", "--no-cache", "--jobs=1", "--std"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
        .output()
        .unwrap()
}

fn runs(source: &str, expected: &[u8]) {
    let out = wordc(source, &["run", "--interp", "--leak-check"]);
    assert_eq!(out.status.code(), Some(42), "{out:?}");
    assert_eq!(out.stdout, expected);
}

fn rejects(source: &str, code: &str) {
    let out = wordc(source, &["verify"]);
    assert_eq!(out.status.code(), Some(1), "{source}\n{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(code),
        "{source}\n{out:?}"
    );
}

#[test]
fn function_items_are_static_and_preserve_evaluation_order() {
    runs(
        r#"
fn inc(x: i64) -> i64 { ret wrapping_add(x, 1); }
fn input() -> i64 eff { io } { io.println(1); ret 41; }
fn emit(x: i64) -> i64 eff { io } { io.println(x); ret x; }
fn apply<T, U, F: Fn(T) -> U>(f: F, x: T) -> U { ret f(x); }
fn once<F: FnOnce(i64) -> i64 eff { io }>(f: F, x: i64) -> i64 eff { io } { ret f(x); }
fn main() -> i64 eff { io } {
    let n = apply(inc, input());
    let inc = |x: i64| x ^ 1;
    if apply(inc, n) != 43 { ret 1; }
    ret once(emit, n);
}
"#,
        b"1\n42\n",
    );
}

#[test]
fn callback_shorthand_round_trips_and_runs() {
    let dir = Scratch::new();
    let path = dir.0.join("main.word");
    std::fs::write(
        &path,
        "fn inc(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn apply(f: fn(i64) -> i64, n: i64) -> i64 { ret f(n); }
fn main() -> i64 eff { io } { io.println(apply(inc, 41)); ret 0; }",
    )
    .unwrap();
    for args in [&["fmt", "main.word"][..], &["fmt", "--check", "main.word"]] {
        let out = dir.wordc(args).output().unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    let source = std::fs::read_to_string(path).unwrap();
    let out = wordc(&source, &["run", "--interp"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"42\n");
}

#[test]
fn method_callbacks_use_impl_and_method_type_parameters() {
    runs(
        "struct Boxed<T> { value: T }
impl<T> Boxed<T> {
    fn transform<U>(self, f: fn(T) -> U, g: fn(U) -> i64 eff { io }) -> i64 eff { io } {
        ret g(f(self.value));
    }
}
fn inc(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn emit(n: i64) -> i64 eff { io } { io.println(n); ret n; }
fn main() -> i64 eff { io } {
    let b = Boxed { value: 41 };
    ret b.transform(inc, emit);
}",
        b"42\n",
    );
}

#[test]
fn incompatible_items_are_rejected() {
    for (item, code) in [
        ("fn bad() -> i64 { ret 0; }", "E_CLOSURE_ARITY"),
        ("fn bad(x: bool) -> i64 { ret 0; }", "E_CLOSURE_INFER"),
        ("fn bad(x: i64) -> bool { ret true; }", "E_CLOSURE_INFER"),
        ("fn bad(inout x: i64) -> i64 { ret x; }", "E_CLOSURE_MODE"),
        (
            "fn bad(x: i64) -> i64 eff { io } { io.println(x); ret x; }",
            "E_CLOSURE_EFFECT",
        ),
    ] {
        for signature in [
            "apply<F: Fn(i64) -> i64>(f: F, x: i64)",
            "apply(f: fn(i64) -> i64, x: i64)",
        ] {
            rejects(
                &format!(
                    "{item}
fn {signature} -> i64 {{ ret f(x); }}
fn main() -> i64 eff {{ io }} {{ ret apply(bad, 41); }}"
                ),
                code,
            );
        }
    }
}

#[test]
fn items_preserve_contracts_and_local_shadowing() {
    let source = r#"
fn inc(x: i64) -> i64 req x < 100 ens ret == x + 1 { ret x + 1; }
fn apply<F: Fn(i64{0..100}) -> i64{1..=100}>(f: F, x: i64{0..100}) -> i64 { ret f(x); }
fn main() -> i64 { ret apply(inc, 41); }
"#;
    runs(source, b"");
    rejects(&source.replace("0..100", "0..101"), "E_PRECOND_FAIL");
    rejects(&source.replace("1..=100", "1..=98"), "E_POSTCOND_FAIL");
    rejects(
        &source.replace("ret apply", "let inc = 0; ret apply"),
        "E_CLOSURE_INFER",
    );
}

#[test]
fn named_calls_participate_in_termination_checks() {
    rejects(
        r#"
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }
fn cycle(x: i64) -> i64 { ret apply(cycle, x); }
fn main() -> i64 { ret cycle(41); }
"#,
        "E_RECURSION_NON_TOTAL",
    );
}

#[test]
fn named_once_consumes_the_argument_exactly_once() {
    let source = r#"
struct Tag { n: i64 }
drop Tag(self) eff { io } { io.println(self.n); }
fn take(own t: Tag) -> i64 eff { io } { ret t.n; }
fn apply<F: FnOnce(own Tag) -> i64 eff { io }>(f: F, own t: Tag) -> i64 eff { io } { ret f(t); }
fn main() -> i64 eff { io } { ret apply(take, Tag { n: 42 }); }
"#;
    runs(source, b"42\n");
    rejects(
        &source.replace("FnOnce(own Tag)", "FnOnce(view Tag)"),
        "E_CLOSURE_MODE",
    );
}

#[test]
fn forwarding_a_zero_argument_item_preserves_once() {
    let source = r#"
fn answer() -> i64 { ret 42; }
fn relay<F: FnOnce() -> i64>(f: F) -> i64 { ret apply(f); }
fn apply<F: FnOnce() -> i64>(f: F) -> i64 { ret f(); }
fn main() -> i64 { ret relay(answer); }
"#;
    runs(source, b"");
    rejects(
        &source.replace("ret f();", "f(); ret f();"),
        "E_CLOSURE_ONCE",
    );
}

#[test]
fn generic_item_uses_the_callback_signature() {
    runs(
        r#"
fn identity<T>(value: T) -> T { ret value; }
fn apply<F: Fn(i64) -> i64>(f: F, value: i64) -> i64 { ret f(value); }
fn main() -> i64 { ret apply(identity, 42); }
"#,
        b"",
    );
}

const VEC: &str = r#"
use std_core::*;
use std_collections::*;
fn inc(x: i64) -> i64 { ret wrapping_add(x, 1); }
fn main() -> i64 eff { mem } {
    let xs: Vec<i64> = vec_new();
    xs.push(41);
    xs.push(3);
    let ys = xs.map(inc);
    ys.sort_by(cmp_i64);
    if ys.len() != 2 { ret 1; }
    if ys.get(0) != 4 { ret 2; }
    xs.sort_by(std_core::cmp_i64);
    if xs.len() != 2 { ret 3; }
    if xs.get(0) != 3 { ret 4; }
    ret ys.get(1);
}
"#;

#[test]
fn vec_methods_accept_local_and_imported_items() {
    runs(VEC, b"");
}

#[test]
fn vec_map_checks_the_element_type() {
    rejects(
        &VEC.replace("x: i64", "x: bool")
            .replace("wrapping_add(x, 1)", "1"),
        "E_CLOSURE_INFER",
    );
}
