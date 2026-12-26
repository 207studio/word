use super::tests_analyze::{expect, parse, run};
use super::*;

#[test]
fn nullary_tag_patterns_do_not_create_owners() {
    expect(
        &run("fn f(view x: Msg) -> bool { ret x != Msg::Empty && Msg::Empty == x }"),
        &[],
        &[],
    );
    let report = run("fn f(view x: Msg) -> bool { ret x != Msg::Data(make()) }");
    assert!(report.diags.iter().any(|d| d.code == "E_DROP_TEMP"));
    let report = run("fn inspect(view x: Msg) {} fn f() { inspect(Msg::Empty) }");
    assert!(report.diags.iter().any(|d| d.code == "E_DROP_TEMP"));
}

#[test]
fn a_move_in_one_branch_poisons_the_join() {
    expect(
        &run("fn f(c: bool) {\n let a = make()\n if c { peek(a) }\n peek(a)\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f(c: bool) {\n let a = make()\n if c { take(a) }\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &["Buf"],
    );
}

#[test]
fn a_value_moved_on_every_path_is_not_dropped_again() {
    let body = "fn f(c: bool) {\n let a = make()\n if c { take(a) } else { take(a) }\n}";
    expect(&run(body), &[], &[]);
    expect(
        &run("fn f(c: bool) {\n let a = make()\n if c { take(a) } else { take(a) }\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &[],
    );
}

#[test]
fn a_move_before_an_early_return_does_not_poison_the_fallthrough() {
    let report = run("fn f(c: bool) {\n let a = make()\n if c {\n take(a)\n ret\n }\n peek(a)\n}");
    expect(&report, &[], &["Buf"]);
    assert_eq!(report.drops[0].1.line, 8);
}

#[test]
fn every_return_path_drops_what_it_still_owns() {
    let report = run("fn f(c: bool) {\n let a = make()\n if c {\n ret\n }\n take(a)\n}");
    expect(&report, &[], &["Buf"]);
    assert_eq!(report.drops[0].1.line, 5);
}

#[test]
fn moving_an_outer_value_in_a_loop_body_is_rejected() {
    let report = run("fn f(c: bool) {\n let a = make()\n while c {\n take(a)\n }\n}");
    expect(&report, &[("E_USE_AFTER_MOVE", 4, "a")], &["Buf"]);
    assert_eq!(
        report.diags[0].message,
        "outer value `a` is moved inside a loop"
    );
}

#[test]
fn a_loop_may_move_a_value_it_refills_or_owns() {
    expect(
        &run("fn f(c: bool) {\n let a = make()\n while c {\n take(a)\n a = make()\n }\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f(c: bool) {\n while c {\n let a = make()\n take(a)\n }\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f(c: bool) {\n while c {\n let a = make()\n }\n}"),
        &[],
        &["Buf"],
    );
}

#[test]
fn moving_before_break_is_rejected_while_moving_before_return_is_not() {
    expect(
        &run("fn f(c: bool) {\n let a = make()\n while c {\n take(a)\n ret\n }\n peek(a)\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f(c: bool) {\n let a = make()\n while c {\n take(a)\n break\n }\n}"),
        &[("E_USE_AFTER_MOVE", 4, "a")],
        &["Buf"],
    );
}

#[test]
fn break_drops_the_loop_locals_it_leaves() {
    let report =
        run("fn f(c: bool) {\n while c {\n let t = make()\n if c {\n break\n }\n take(t)\n }\n}");
    expect(&report, &[], &["Buf"]);
    assert_eq!(report.drops[0].1.line, 6);
}

#[test]
fn a_move_in_a_loop_condition_survives_a_body_that_always_returns() {
    expect(
        &run("fn f() {\n let a = make()\n while eat(a) {\n ret\n }\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f() {\n let a = make()\n while eat(a) {\n ret\n }\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 7, "a")],
        &[],
    );
}

#[test]
fn short_circuit_operands_may_move() {
    expect(
        &run("fn f(c: bool) {\n let a = make()\n let k = c && c\n peek(a)\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f(c: bool) {\n let a = make()\n let k = c && eat(a)\n peek(a)\n}"),
        &[("E_USE_AFTER_MOVE", 5, "a")],
        &["Buf"],
    );
}

#[test]
fn match_arms_moving_different_values_poison_both() {
    expect(
        &run("fn f(k: i64) {\n let a = make()\n let b = make()\n match k { 0 => { take(a) } _ => { take(b) } }\n peek(a)\n peek(b)\n}"),
        &[("E_USE_AFTER_MOVE", 6, "a"), ("E_USE_AFTER_MOVE", 7, "b")],
        &["Buf", "Buf"],
    );
}

#[test]
fn a_match_drops_only_what_no_arm_moved() {
    expect(
        &run("fn f(k: i64) {\n let a = make()\n match k { 0 => { take(a) } _ => { take(a) } }\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f(k: i64) {\n let a = make()\n match k { 0 => { peek(a) } _ => {} }\n}"),
        &[],
        &["Buf"],
    );
}

#[test]
fn matching_an_owned_enum_consumes_it_and_drops_unmoved_payloads() {
    expect(
        &run("fn f(m: Msg) {\n match m { Msg::Data(b) => { take(b) } Msg::Empty => {} }\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f(m: Msg) {\n match m { Msg::Data(b) => { peek(b) } Msg::Empty => {} }\n}"),
        &[],
        &["Buf"],
    );
    expect(
        &run("fn f(m: Msg) {\n match m { _ => {} }\n match m { _ => {} }\n}"),
        &[("E_USE_AFTER_MOVE", 4, "m")],
        &["Buf", "Buf"],
    );
}

#[test]
fn a_match_binding_as_the_arm_value_moves_into_the_let() {
    expect(
        &run("fn f(m: Msg) {\n let v = match m { Msg::Data(b) => b, Msg::Empty => make() }\n peek(v)\n}"),
        &[],
        &["Buf"],
    );
}

#[test]
fn scope_end_drops_run_in_reverse_declaration_order() {
    let report = run("fn f(p: Pair, w: Wrap) {\n let a = make()\n let m = Msg::Empty\n}");
    expect(&report, &[], &["Msg", "Buf", "Wrap", "Pair"]);
    assert_eq!(
        report.drops.iter().map(|(_, s)| s.line).collect::<Vec<_>>(),
        [4, 4, 2, 2]
    );
}

#[test]
fn inner_scopes_drop_first_and_returned_values_not_at_all() {
    expect(
        &run("fn f(c: bool, p: Pair) -> Buf {\n let a = make()\n if c {\n let m = Msg::Empty\n }\n ret a\n}"),
        &[],
        &["Msg", "Pair"],
    );
}

#[test]
fn borrowed_temporaries_are_rejected_and_discarded_ones_dropped() {
    let report = run("fn f() {\n make()\n}");
    expect(&report, &[], &["Buf"]);
    assert_eq!(report.drops[0].1.line, 3);
    expect(&run("fn f() {\n take(make())\n}"), &[], &[]);
    expect(
        &run("fn f() {\n peek(make())\n}"),
        &[("E_DROP_TEMP", 3, "make()")],
        &[],
    );
}

#[test]
fn droppable_values_cannot_live_in_arrays_or_slices() {
    expect(
        &run("fn f(xs: Slice<i64>) {\n let ys = [1, 2]\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f() {\n let ys = [make(), make()]\n}"),
        &[
            ("E_UNSUPPORTED_DROP", 3, "[Buf; 2]"),
            ("E_UNSUPPORTED_DROP", 3, "[Buf; 2]"),
        ],
        &["Buf"],
    );
    expect(
        &run("fn f(view xs: Slice<Buf>) {}"),
        &[("E_UNSUPPORTED_DROP", 2, "Slice<Buf>")],
        &[],
    );
}

#[test]
fn an_enum_with_its_own_drop_cannot_be_destructured() {
    let decl = "enum Own { A, B } drop Own(self) eff { mem } {}";
    expect(&run(&format!("{decl} fn f(o: Own) {{}}")), &[], &["Own"]);
    expect(
        &run(&format!(
            "{decl} fn f(o: Own) {{\n match o {{ Own::A => {{}} Own::B => {{}} }}\n}}"
        )),
        &[("E_UNSUPPORTED_DROP", 3, "drop")],
        &[],
    );
}

#[test]
fn linear_resources_cannot_be_stored_in_arrays() {
    let decl = "resource Handle [Open]";
    expect(
        &run(&format!(
            "{decl} fn f(own h: Handle@Open) {{\n let xs = h\n}}"
        )),
        &[],
        &[],
    );
    for literal in ["[h]", "[h; 2]"] {
        let report = run(&format!(
            "{decl} fn f(own h: Handle@Open) {{\n let xs = {literal}\n}}"
        ));
        expect(&report, &[("E_RESOURCE_LEAK", 3, "")], &[]);
    }
}

#[test]
fn freed_vars_lists_values_absorbed_by_a_freeing_constructor() {
    let decl = "struct Raw { ptr: i64, len: i64 } drop Raw(self) eff { raw_mem } {} \
struct Quiet { ptr: i64 } drop Quiet(self) eff { io } {} struct Plain { ptr: i64 }";
    let report = run(&format!(
        "{decl} fn f(p: i64, q: i64, r: i64, n: i64) {{\n let a = Raw {{ ptr: p, len: n + 1 }}\n let b = Quiet {{ ptr: q }}\n let c = Plain {{ ptr: r }}\n}}"
    ));
    expect(&report, &[], &["Quiet", "Raw"]);
    assert_eq!(report.freed_vars, ["p"]);
}

#[test]
fn raw_stores_consume_their_operand() {
    expect(
        &run("fn f(p: i64) {\n let a = make()\n mem.put::<Buf>(p, 0, a)\n}"),
        &[],
        &[],
    );
    let report = run("fn f(p: i64) {\n let a = make()\n mem.put::<Buf>(p, 0, a)\n peek(a)\n}");
    expect(&report, &[("E_USE_AFTER_MOVE", 5, "a")], &[]);
}

#[test]
fn type_table_members_substitute_generic_arguments() {
    let program = parse(
        "resource Handle [Open] struct Cell<T> { v: T, n: i64 } enum Opt<T> { Some(T), None } struct Guard { h: Handle@Open }",
    );
    let table = TypeTable::new(&program);
    let buf = Type::Struct("Buf".to_string());
    let generic = |name: &str| Type::Generic {
        name: name.to_string(),
        args: vec![buf.clone()],
    };
    assert_eq!(
        table.members("", &generic("Cell")),
        [buf.clone(), Type::I64]
    );
    assert_eq!(
        table.members("", &generic("Opt")),
        std::slice::from_ref(&buf)
    );
    assert!(table.has_linear_field("", "Guard"));
    assert!(!table.has_linear_field("", "Cell"));
    assert!(table.drop_may_free("", &generic("Opt"), 0));
    let plain = Type::Generic {
        name: "Opt".to_string(),
        args: vec![Type::I64],
    };
    assert!(!table.drop_may_free("", &plain, 0));
}
