use super::*;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const PRELUDE: &str = "struct Buf { ptr: i64 } drop Buf(self) eff { mem } {} \
struct Pair { left: Buf, right: Buf, n: i64 } struct Wrap { inner: Pair, tag: i64 } \
enum Msg { Data(Buf), Empty } fn make() -> Buf { ret Buf { ptr: 0 } } \
fn take(b: Buf) {} fn peek(view b: Buf) {} fn keep(p: Pair) {} fn eat(b: Buf) -> bool { ret true }";

pub(crate) fn parse(body: &str) -> Program {
    let src = format!("{}\n{}", PRELUDE, body);
    let tokens = tokenize(&src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

pub(crate) fn run_as(body: &str, name: &str, self_name: Option<&str>) -> OwnReport {
    let program = parse(body);
    let table = TypeTable::new(&program);
    let f = program
        .functions
        .iter()
        .find(|f| f.name == name)
        .expect("function");
    analyze(&table, f, self_name)
}

pub(crate) fn run(body: &str) -> OwnReport {
    run_as(body, "f", None)
}

pub(crate) fn diags(report: &OwnReport) -> Vec<(&'static str, usize, String)> {
    report
        .diags
        .iter()
        .map(|d| {
            let subject = d.message.split('`').nth(1).unwrap_or_default();
            (d.code, d.span.line, subject.to_string())
        })
        .collect()
}

pub(crate) fn drops(report: &OwnReport) -> Vec<String> {
    report.drops().into_iter().map(|(n, _)| n).collect()
}

pub(crate) fn expect(report: &OwnReport, want_diags: &[(&str, usize, &str)], want_drops: &[&str]) {
    let want: Vec<_> = want_diags
        .iter()
        .map(|(c, l, s)| (*c, *l, s.to_string()))
        .collect();
    let got: Vec<_> = diags(report)
        .into_iter()
        .map(|(c, l, s)| (c as &str, l, s))
        .collect();
    assert_eq!(got, want);
    assert_eq!(drops(report), want_drops);
}

#[test]
fn use_after_move_names_the_variable_and_line() {
    expect(
        &run("fn f() {\n let a = make()\n peek(a)\n take(a)\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f() {\n let a = make()\n take(a)\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &[],
    );
}

#[test]
fn let_binding_moves_ownership_to_the_new_name() {
    expect(
        &run("fn f() {\n let a = make()\n let b = a\n peek(b)\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f() {\n let a = make()\n let b = a\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &["Buf"],
    );
}

#[test]
fn reassignment_revives_a_moved_variable_without_dropping_the_hole() {
    expect(
        &run("fn f() {\n let a = make()\n take(a)\n a = make()\n peek(a)\n}"),
        &[],
        &["Buf"],
    );
}

#[test]
fn overwriting_a_live_value_drops_the_old_one_at_the_assignment() {
    let report = run("fn f() {\n let a = make()\n a = make()\n peek(a)\n}");
    expect(&report, &[], &["Buf", "Buf"]);
    assert_eq!(
        report
            .drops()
            .iter()
            .map(|(_, s)| s.line)
            .collect::<Vec<_>>(),
        [4, 5]
    );
    expect(&run("fn f() {\n let a = make()\n a = a\n}"), &[], &["Buf"]);
}

#[test]
fn copy_values_are_never_moved() {
    expect(
        &run("struct P { x: i64 } fn g(p: P) {} fn f(n: i64, p: P) {\n let a = n\n let b = n\n g(p)\n g(p)\n let q = p\n g(p)\n}"),
        &[],
        &[],
    );
}

#[test]
fn moving_a_borrowed_parameter_is_an_escape_not_a_move() {
    expect(&run("fn f(view b: Buf) {\n peek(b)\n}"), &[], &[]);
    expect(
        &run("fn f(view b: Buf) {\n take(b)\n peek(b)\n}"),
        &[("E_STACK_ESCAPE", 3, "b")],
        &[],
    );
}

#[test]
fn type_parameters_move_unless_bounded_copy() {
    let body = |bound: &str| {
        format!("fn sink<T>(v: T) {{}} fn f<U{bound}>(x: U) {{\n sink(x)\n sink(x)\n}}")
    };
    expect(&run(&body(": Copy")), &[], &[]);
    expect(&run(&body("")), &[("E_USE_AFTER_MOVE", 4, "x")], &[]);
}

#[test]
fn a_callers_copy_bound_does_not_leak_into_a_same_named_callee_parameter() {
    for body in [
        "fn sink<T>(v: T) {} fn f<T: Copy>(b: Buf) {\n sink(b)\n sink(b)\n}",
        "struct Cell<V> { v: V } fn sink<T>(v: Cell<T>) {} fn f<T: Copy>(b: Cell<Buf>) {\n sink(b)\n sink(b)\n}",
    ] {
        expect(&run(body), &[("E_USE_AFTER_MOVE", 4, "b")], &[]);
    }
    expect(
        &run("fn sink<T>(v: T) {} fn f<T: Copy>(p: Pair) {\n sink(p.left)\n sink(p.left)\n}"),
        &[("E_USE_AFTER_MOVE", 4, "p.left")],
        &["Buf"],
    );
    expect(
        &run("fn sink<T>(v: T) {} fn f<T: Copy>(x: T) {\n sink(x)\n sink(x)\n}"),
        &[],
        &[],
    );
}

#[test]
fn constructors_move_their_operands() {
    expect(
        &run("fn f() {\n let a = make()\n let p = Pair { left: a,\n right: a, n: 0 }\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &["Pair"],
    );
    expect(
        &run("fn f() {\n let a = make()\n let m = Msg::Data(a)\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &["Msg"],
    );
}

#[test]
fn repeating_a_move_only_value_is_rejected() {
    let body = |bound: &str, n: usize| format!("fn f<T{bound}>(x: T) {{\n let xs = [x; {n}]\n}}");
    expect(&run(&body("", 1)), &[], &[]);
    expect(&run(&body(": Copy", 2)), &[], &[]);
    expect(&run(&body("", 2)), &[("E_USE_AFTER_MOVE", 3, "x")], &[]);
}

#[test]
fn moving_a_field_out_of_its_owner_is_a_partial_move() {
    expect(
        &run("fn f(p: Pair) {\n take(p.left)\n keep(p)\n}"),
        &[("E_USE_AFTER_MOVE", 4, "p")],
        &[],
    );
    expect(
        &run("fn f(w: Wrap) {\n let x = w.inner.left\n}"),
        &[],
        &["Buf", "Buf"],
    );
    expect(
        &run("drop Pair(self) eff { mem } {} fn f(w: Wrap) {\n let x = w.inner.left\n}"),
        &[("E_PARTIAL_MOVE", 3, "w.inner.left")],
        &["Buf", "Wrap"],
    );
}

#[test]
fn borrowing_fields_and_siblings_keeps_the_owner_whole() {
    expect(
        &run("fn f(w: Wrap) {\n peek(w.inner.left)\n peek(w.inner.right)\n let n = w.inner.n\n let t = w.tag\n}"),
        &[],
        &["Wrap"],
    );
}

#[test]
fn generic_elements_cannot_be_moved_out_of_a_slice() {
    let body = |bound: &str| {
        format!("fn sink<T>(v: T) {{}} fn f<U{bound}>(view xs: Slice<U>) {{\n sink(xs[0])\n}}")
    };
    expect(&run(&body(": Copy")), &[], &[]);
    expect(&run(&body("")), &[("E_PARTIAL_MOVE", 3, "xs[0]")], &[]);
    let get = |bound: &str| {
        format!("fn f<U{bound}>(view xs: Slice<U>) {{\n let x = slice.get(xs, 0)\n}}")
    };
    expect(&run(&get(": Copy")), &[], &[]);
    expect(&run(&get("")), &[("E_PARTIAL_MOVE", 3, "slice.get")], &[]);
}

#[test]
fn matching_on_a_droppable_field_is_a_partial_move() {
    let decl = "struct Holder { m: Msg }";
    expect(
        &run(&format!("{decl} fn f(h: Holder) {{\n match h.m {{ Msg::Data(b) => {{}} Msg::Empty => {{}} }}\n}}")),
        &[],
        &["Buf"],
    );
    expect(
        &run(&format!("{decl} fn f(view h: Holder) {{\n match h.m {{ Msg::Data(b) => {{}} Msg::Empty => {{}} }}\n}}")),
        &[],
        &[],
    );
    expect(
        &run(&format!("{decl} fn f(view h: Holder) {{\n match h.m {{ Msg::Data(b) => {{ take(b) }} Msg::Empty => {{}} }}\n}}")),
        &[("E_STACK_ESCAPE", 3, "b")],
        &[],
    );
    expect(
        &run(&format!("{decl} drop Holder(self) eff {{ mem }} {{}} fn f(h: Holder) {{\n match h.m {{ Msg::Data(b) => {{}} Msg::Empty => {{}} }}\n}}")),
        &[("E_PARTIAL_MOVE", 3, "h.m")],
        &["Buf", "Holder"],
    );
}

#[test]
fn overwriting_a_field_drops_the_old_value_and_needs_a_live_owner() {
    expect(
        &run("fn f(p: Pair) {\n p.left = make()\n}"),
        &[],
        &["Buf", "Pair"],
    );
    expect(
        &run("fn f(p: Pair) {\n keep(p)\n p.n = 1\n}"),
        &[("E_USE_AFTER_MOVE", 4, "p")],
        &[],
    );
}

#[test]
fn linear_fields_cannot_be_overwritten() {
    let decl = "resource Handle [Open] struct Guard { h: Handle@Open, n: i64 }";
    expect(
        &run(&format!("{decl} fn f(inout g: Guard) {{\n g.n = 1\n}}")),
        &[],
        &[],
    );
    expect(
        &run(&format!(
            "{decl} fn f(inout g: Guard, own h: Handle@Open) {{\n g.h = h\n}}"
        )),
        &[("E_PARTIAL_MOVE", 3, "g.h")],
        &[],
    );
}

#[test]
fn proof_statements_neither_move_nor_drop_runtime_owners() {
    let src = "lemma fn witness(x: Buf) { }
               ghost fn sample(x: Buf) -> bool { ret eat(x); }
               fn f(b: Buf) {
                   ghost let a: bool = eat(b);
                   ghost a = sample(b);
                   assert(eat(b));
                   witness(b);
                   take(b);
               }";
    let report = run(src);
    assert!(diags(&report).is_empty(), "{:?}", diags(&report));
    assert!(report.drops().is_empty());
    for name in ["witness", "sample"] {
        let proof = run_as(src, name, None);
        assert!(proof.exits.is_empty());
        assert!(proof.drops().is_empty());
    }
}

#[test]
fn partial_move_paths_rejoin_and_restore() {
    for body in [
        "let a = w.inner.left; peek(w.inner.right); w.inner.left = make(); keep(w.inner)",
        "if c { take(w.inner.left) } w.inner = other; keep(w.inner)",
        "let view b = w.inner.right; take(w.inner.left); peek(b)",
        "if c { take(w.inner.left); ret } keep(w.inner)",
        "while c { take(w.inner.left); break } peek(w.inner.right)",
        "while c { w.inner.left = make(); take(w.inner.left) } peek(w.inner.right)",
        "while c { take(w.inner.left); w.inner.left = make() } keep(w.inner)",
        "let a = w.inner.left; w.inner.left = w.inner.right; w.inner.right = a; keep(w.inner)",
    ] {
        let r = run(&format!("fn f(w: Wrap, other: Pair, c: bool) {{ {body} }}"));
        assert!(r.diags.is_empty(), "{body}: {:?}", diags(&r));
    }
    for (body, code) in [
        (
            "if c { take(w.inner.left) } keep(w.inner)",
            "E_USE_AFTER_MOVE",
        ),
        ("take(w.inner.left); peek(w.inner.left)", "E_USE_AFTER_MOVE"),
        (
            "take(w.inner.left); w.inner.left.ptr = 3",
            "E_USE_AFTER_MOVE",
        ),
        ("keep(w.inner); w.inner.left = make()", "E_USE_AFTER_MOVE"),
        (
            "while c { take(w.inner.left); continue }",
            "E_USE_AFTER_MOVE",
        ),
        (
            "let view b = w.inner.left; take(w.inner.left); peek(b)",
            "E_ALIAS_CONFLICT",
        ),
        (
            "let view p = w.inner; take(w.inner.left); peek(p.right)",
            "E_ALIAS_CONFLICT",
        ),
    ] {
        let r = run(&format!("fn f(w: Wrap, c: bool) {{ {body} }}"));
        assert!(
            r.diags.iter().any(|d| d.code == code),
            "{body}: {:?}",
            diags(&r)
        );
    }
}

#[test]
fn every_field_ancestor_must_permit_a_move() {
    for decl in [
        "drop Wrap(self) eff { mem } {} fn f(w: Wrap)",
        "drop Pair(self) eff { mem } {} fn f(w: Wrap)",
        "fn f(view w: Wrap)",
        "fn f(inout w: Wrap)",
    ] {
        let report = run(&format!("{decl} {{ take(w.inner.left) }}"));
        assert!(
            report.diags.iter().any(|d| d.code == "E_PARTIAL_MOVE"),
            "{decl}"
        );
    }
}

#[test]
fn return_transfers_only_the_selected_field() {
    let report = run("fn f(w: Wrap) -> Buf { ret w.inner.left }");
    expect(&report, &[], &["Buf"]);
    let plan = report
        .exits
        .values()
        .find(|p| p.kind == ExitKind::Return)
        .unwrap();
    assert_eq!(plan.live_flags.len(), 2);
    assert_eq!(plan.transfer, [plan.live_flags[0].clone()]);
    assert_eq!(plan.cleanup_lifo.len(), 1);
    assert_eq!(plan.cleanup_lifo[0].name, "w.inner.right");
    assert_eq!(plan.cleanup_lifo[0].binding, plan.live_flags[1]);
}
