mod support;

use std::fs;
use support::Scratch;

fn check(source: &str, args: &[&str], success: bool) -> String {
    let dir = Scratch::new();
    fs::write(dir.0.join("input.word"), source).unwrap();
    let output = dir
        .wordc(args)
        .args(["input.word", "--jobs=2"])
        .arg(concat!(
            "--std=",
            env!("CARGO_MANIFEST_DIR"),
            "/../../std/word-std"
        ))
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.success(), success, "{text}");
    text
}

fn run(source: &str) {
    check(source, &["run", "--interp", "--leak-check"], true);
}

#[test]
fn indexed_fields() {
    run(r#"use std_collections::*;
struct S { n: i64 }
fn edit(xs: Slice<S>) req xs.len > 0 eff { mem } { xs[0].n = 4; }
fn main() -> i64 eff { mem } {
    let a: [S; 1] = [S { n: 1 }];
    a[0].n = 2;
    if a[0].n != 2 { ret 1; }
    let sl = slice.from_array(a, 0, 1);
    edit(sl);
    if sl[0].n != 4 { ret 4; }
    let xs: Vec<S> = vec_new();
    xs.push(S { n: 1 });
    xs[0].n = 3;
    if xs[0].n != 3 { ret 2; }
    xs.at_mut(0).n = 5;
    if xs[0].n != 5 { ret 3; }
    ret 0;
}"#);
}

#[test]
fn indexed_writes_preserve_bounds_and_mutability() {
    for (function, code) in [
        (
            "fn bad(inout xs: Vec<Item>) eff { mem } { xs[0].n = 2; }",
            "E_PRECOND_FAIL",
        ),
        (
            "fn bad(view xs: Vec<Item>) req xs.len > 0 eff { mem } { xs.at_mut(0).n = 2; }",
            "E_VIEW_MUTATE",
        ),
    ] {
        let source = format!("use std_collections::*;\nstruct Item {{ n: i64 }}\n{function}");
        let errors = check(&source, &["verify"], false);
        assert!(errors.contains(code), "{errors}");
    }
}

#[test]
fn user_projection_evaluates_index_once() {
    run(r#"struct Item { n: i64 }
struct Holder { item: Item }
impl Holder {
    fn slot(inout self, i: i64) -> inout Item { ret self.item; }
}
fn mark(inout calls: i64) -> i64 { calls +%= 1; ret 0; }
fn main() -> i64 {
    let xs = Holder { item: Item { n: 0 } };
    let calls = 0;
    xs.slot(mark(calls)).n = 3;
    if calls != 1 { ret 1; }
    ret xs.item.n -% 3;
}"#);
}

#[test]
fn live_index_loan() {
    for place in ["xs[0]", "xs.at_mut(0)"] {
        let source = format!(
            r#"use std_collections::*;
fn main() -> i64 eff {{ mem }} {{
    let xs: Vec<i64> = vec_new();
    xs.push(1);
    xs.push(2);
    let inout r = {place};
    let y = xs[1];
    ret r +% y;
}}"#
        );
        let errors = check(&source, &["verify"], false);
        assert!(
            errors.contains("E_ALIAS_CONFLICT") && !errors.contains("E_RANGE_BOUND"),
            "{errors}"
        );
    }
}

#[test]
fn payload_inspection() {
    run(r#"use std_collections::*;
enum Msg { Text(String), Num(i64) }
fn inspect(own m: Msg) -> Msg eff { mem } {
    match m { Msg::Text(_) => {} _ => {} }
    if let Msg::Num(n) = m { assert(n == n); }
    ret m;
}
fn main() -> i64 eff { mem } {
    let text = inspect(Msg::Text(string_from_str("abc")));
    let num = inspect(Msg::Num(2));
    if let Msg::Text(s) = text { if s.len() != 3 { ret 1; } }
    if let Msg::Num(n) = num { ret n -% 2; }
    ret 2;
}"#);
}

#[test]
fn view_temporary() {
    run(r#"use std_collections::*;
fn size(view s: String) -> i64 { ret s.len(); }
fn main() -> i64 eff { mem } {
    let n = size(string_from_str("abc"));
    ret n -% 3;
}"#);
}

#[test]
fn a_borrow_cannot_escape_its_temporary() {
    let errors = check(
        r#"struct Box { n: i64 }
drop Box(self) {}
fn borrow(view b: Box) -> view i64 { ret b.n; }
fn bad() -> view i64 { ret borrow(Box { n: 1 }); }"#,
        &["verify"],
        false,
    );
    assert!(
        errors.contains("E_STACK_ESCAPE") && !errors.contains("E_DROP_TEMP"),
        "{errors}"
    );
}

#[test]
fn binding_an_owned_payload_still_moves_the_owner() {
    let errors = check(
        r#"struct Item { n: i64 }
drop Item(self) {}
enum Msg { Text(Item), Num(i64) }
fn bad(own m: Msg) -> Msg {
    if let Msg::Text(t) = m { }
    ret m;
}"#,
        &["verify"],
        false,
    );
    assert!(errors.contains("E_USE_AFTER_MOVE"), "{errors}");
}

#[test]
fn structured_errors() {
    for (source, code, line, col) in [
        (
            r#"use std_collections::*;
struct Boxed { n: i64 }
fn bad(x: Boxed) -> String eff { mem } { ret f"{x}"; }"#,
            "E_TYPE_MISMATCH",
            3,
            49,
        ),
        (
            r#"use std_collections::*;
fn emit(n: i64) -> i64 eff { io } { io.println(n); ret n; }
fn bad() eff { mem } {
    let xs: Vec<fn(i64) -> i64> = vec_new();
    xs.push(emit);
}"#,
            "E_CLOSURE_EFFECT",
            5,
            13,
        ),
    ] {
        for format in ["--format=agent", "--format=human"] {
            let errors = check(source, &["verify", format], false);
            let (expected, location) = if format == "--format=agent" {
                (
                    format!("\"code\": \"{code}\""),
                    format!("\"line\": {line}, \"col\": {col}"),
                )
            } else {
                (format!("[{code}]"), format!("input.word:{line}:{col}"))
            };
            assert!(
                errors.contains(&expected)
                    && errors.contains("input.word")
                    && errors.contains(&location)
                    && !errors.contains("E_UNRESOLVED_SYMBOL"),
                "{errors}"
            );
        }
    }
}
