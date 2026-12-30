use super::tests_analyze::{diags, expect, parse, run, run_as};
use super::*;

fn slice_program(body: &str) -> OwnReport {
    run(&format!(
        "struct Packet {{ s: Slice<i64> }}
         enum Maybe {{ Some(Slice<i64>), Empty }}
         fn m(inout a: [i64; 2], view s: Slice<i64>) -> i64 {{ a[0] = 9; ret s[0]; }}
         fn mutate(inout a: [i64; 2]) {{ a[0] = 9; }}
         fn read(view a: [i64; 2], view s: Slice<i64>) -> i64 {{ ret a[0] + s[0]; }}
         fn f(flag: bool) -> i64 {{
             let x: [i64; 2] = [1, 1];
             let y: [i64; 2] = [2, 2];
             {body}
         }}"
    ))
}

#[test]
fn returned_slice_keeps_the_callers_array_live() {
    let source = "fn identity(s: Slice<i64>) -> Slice<i64> ens ret.len == s.len { ret s; }
        fn main() -> i64 {
            let a = [1, 2];
            let s = identity(slice.from_array(a, 0, 2));
            let before = s[0];
            a[0] = 4;
            let after = s[0];
            if before == 1 && after == 4 { ret 0; }
            ret 1;
        }";
    expect(
        &run_as(source, "main", None),
        &[("E_ALIAS_CONFLICT", 7, "a.[]")],
        &[],
    );
}

fn forwarded(body: &str) -> OwnReport {
    run(&format!(
        r#"
        struct Packet {{ data: Slice<i64> }}
        enum Maybe {{ S(Slice<i64>), Empty }}
        fn id1(s: Slice<i64>) -> Slice<i64> {{ ret id2(s); }}
        fn id2(s: Slice<i64>) -> Slice<i64> {{ ret s; }}
        fn project(view s: Slice<i64>) -> view Slice<i64> {{ ret s; }}
        fn either(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            if flag {{ ret x; }} ret y;
        }}
        fn second(x: Slice<i64>, y: Slice<i64>) -> Slice<i64> {{ ret y; }}
        fn prefix(s: Slice<i64>) -> Slice<i64> {{ let t = s; ret slice.sub(t, 0, 1); }}
        fn packet(s: Slice<i64>) -> Packet {{ ret Packet {{ data: s }}; }}
        fn wrap(s: Slice<i64>) -> Maybe {{ ret Maybe::S(s); }}
        fn pair(x: Slice<i64>, y: Slice<i64>) -> (Slice<i64>, Slice<i64>) {{ ret (x, y); }}
        fn unpack(p: Packet) -> Slice<i64> {{ ret p.data; }}
        fn unwrap(m: Maybe, fallback: Slice<i64>) -> Slice<i64> {{
            ret match m {{ Maybe::S(t) => t, Maybe::Empty => fallback }};
        }}
        fn again(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            if flag {{ ret x; }}
            ret again(y, x, true);
        }}
        fn looped(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            let t = y;
            let u = y;
            while flag {{ u = t; t = x; }}
            ret u;
        }}
        fn through(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            let t = y;
            while flag {{ t = x; break; }}
            ret match flag {{ true => t, false => y }};
        }}
        fn first(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            if flag {{ ret x; }} ret next(y, x, flag);
        }}
        fn next(x: Slice<i64>, y: Slice<i64>, flag: bool) -> Slice<i64> {{
            ret first(x, y, flag);
        }}
        extern "C" fn opaque_slice(s: Slice<i64>) -> Slice<i64>;
        extern "C" fn opaque_array(a: [i64; 2]) -> Slice<i64>;
        fn f(flag: bool) -> i64 {{
            let a = [1, 2];
            let b = [3, 4];
            {body}
        }}"#
    ))
}

#[test]
fn returned_slice_sources_survive_forwarding_and_control_flow() {
    for body in [
        "let s = id1(id2(slice.from_array(a, 0, 2))); a[0] = 4; ret s[0];",
        "let s = prefix(x); a[0] = 4; ret s[0];",
        "let s = project(x); a[0] = 4; ret s[0];",
        "let s = either(x, y, flag); a[0] = 4; ret s[0];",
        "let s = either(y, x, flag); a[0] = 4; ret s[0];",
        "let s = through(x, y, flag); a[0] = 4; ret s[0];",
        "let s = looped(x, y, flag); a[0] = 4; ret s[0];",
        "let s = again(y, x, flag); a[0] = 4; ret s[0];",
        "let s = first(y, x, flag); a[0] = 4; ret s[0];",
        "let p = packet(x); a[0] = 4; ret p.data[0];",
        "let s = unpack(packet(x)); a[0] = 4; ret s[0];",
        "let s = unwrap(wrap(x), y); a[0] = 4; ret s[0];",
        "let e = wrap(x); a[0] = 4; ret match e { Maybe::S(s) => s[0], Maybe::Empty => 0 };",
        "let s = pair(y, x).1; a[0] = 4; ret s[0];",
        "let s = opaque_slice(x); a[0] = 4; ret s[0];",
        "let s = opaque_array(a); a[0] = 4; ret s[0];",
    ] {
        let report = forwarded(&format!(
            "let x = slice.from_array(a, 0, 2); let y = slice.from_array(b, 0, 2); {body}"
        ));
        assert!(
            diags(&report)
                .iter()
                .any(|(code, _, root)| *code == "E_ALIAS_CONFLICT" && root == "a.[]"),
            "{body} {:?}",
            diags(&report)
        );
    }
}

#[test]
fn forwarded_loans_end_at_last_use_and_skip_unreturned_inputs() {
    for body in [
        "let s = id1(slice.from_array(a, 0, 2)); let n = s[0]; a[0] = 4; ret n;",
        "let s = id1(slice.from_array(a, 0, 2)); s = id2(slice.from_array(b, 0, 2)); a[0] = 4; ret s[0];",
        "let s = second(slice.from_array(a, 0, 2), slice.from_array(b, 0, 2)); a[0] = 4; ret s[0];",
        "let s = pair(slice.from_array(a, 0, 2), slice.from_array(b, 0, 2)).1; a[0] = 4; ret s[0];",
    ] {
        expect(&forwarded(body), &[], &[]);
    }
    let static_reuse = r#"
        struct Req { a: Slice<u8>, b: Slice<u8> }
        fn split(raw: Slice<u8>) -> Req {
            ret Req { a: slice.sub(raw, 0, 1), b: slice.sub(raw, 1, 2) };
        }
        fn f() -> u8 {
            let raw = slice.from_str("ab");
            let r1 = split(raw);
            let r2 = split(raw);
            ret r1.a[0] + r2.b[0];
        }"#;
    expect(&run(static_reuse), &[], &[]);
}

#[test]
fn wrapscalar_copies_nested_slice_length() {
    let source = "struct S { data: Slice<i64> }
        fn f() -> i64 {
            let a = [1, 2];
            let q = S { data: slice.from_array(a, 0, 2) };
            let n: i64 = q.data.len;
            a[0] = 9;
            ret n;
        }";
    expect(&run(source), &[], &[]);
}

fn wrapped_slice(binding: &str, result: &str) -> OwnReport {
    let source = format!(
        "fn identity(s: Slice<i64>) -> Slice<i64> {{ ret s; }}
         struct W {{ data: Slice<i64> }}
         fn wrap(s: Slice<i64>) -> W {{ ret W {{ data: identity(s) }}; }}
         fn main() -> i64 {{
             let xs = [1, 2];
             let ys = [3, 4];
             let q = wrap(slice.from_array(xs, 0, 2));
             {binding}
             xs[0] = 4;
             ret {result};
         }}"
    );
    run_as(&source, "main", None)
}

const SCALAR_READS: [&str; 4] = [
    "q.data.len",
    "slice.len(q.data)",
    "q.data[0]",
    "slice.get(q.data, 0)",
];

#[test]
fn wraplast_len_and_scalar_elements_end_the_wrappers_loan() {
    for value in SCALAR_READS {
        expect(&wrapped_slice(&format!("let n = {value};"), "n"), &[], &[]);
    }
}

#[test]
fn scalar_bounds_do_not_tie_a_subslice_to_a_droppable_owner() {
    for bound in SCALAR_READS {
        let source = format!(
            "struct S {{ data: Slice<i64> }} drop S(self) eff {{ mem }} {{}}
             fn f(q: S, s: Slice<i64>) -> Slice<i64> {{
                 ret slice.sub(s, 0, {bound});
             }}"
        );
        expect(&run(&source), &[], &["S"]);
    }
}

#[test]
fn scalar_fields_do_not_keep_sibling_slices_live() {
    for (ty, value) in [("i64", "7"), ("bool", "true")] {
        let source = format!(
            "struct S {{ data: Slice<i64>, tag: {ty} }}
             fn f() -> {ty} {{
                 let a = [1, 2];
                 let q = S {{ data: slice.from_array(a, 0, 2), tag: {value} }};
                 let n = q.tag;
                 a[0] = 9;
                 ret n;
             }}"
        );
        expect(&run(&source), &[], &[]);
    }
}

#[test]
fn later_wrapper_reads_and_slice_copies_keep_the_loan_live() {
    for (binding, result) in [
        ("let n = q.data.len;", "n + q.data[0]"),
        ("let n = q.data.len;", "q.data.len"),
        ("let t = q.data;", "t[0]"),
    ] {
        expect(
            &wrapped_slice(binding, result),
            &[("E_ALIAS_CONFLICT", 10, "xs.[]")],
            &[],
        );
    }
}

#[test]
fn live_slice_excludes_owner_mutation() {
    for body in [
        "let s = slice.from_array(x, 0, 2); let r = m(x, s); ret r;",
        "ret m(x, if flag { slice.from_array(x, 0, 2) } else { slice.from_array(y, 0, 2) });",
        "let p = 1; let s = slice.from_buf(p, 0, 2); p = 9; ret slice.len(s);",
        "let p = 1; let s = mem.slice::<i64>(p, 0, 2); p = 9; ret s[0];",
        "let a = [slice.from_array(x, 0, 2)]; let s = slice.from_array(a, 0, 1); let b = slice.get(s, 0); mutate(x); ret b[0];",
        "let s = slice.from_array(x, 0, 2); let b = s; s = slice.from_array(y, 0, 2); mutate(x); ret b[0];",
        "let w = Packet { s: slice.from_array(y, 0, 2) }; w.s = slice.from_array(x, 0, 2); ret m(x, w.s);",
        "let s = slice.from_array(y, 0, 2); if flag { s = slice.from_array(x, 0, 2); } mutate(x); ret s[0];",
        "let s = slice.from_array(x, 0, 2); x[0] = 9; ret s[0];",
        "let s = slice.from_array(x, 0, 2); mutate(x); ret s[0];",
        "let s = slice.from_array(x, 0, 2); let b = s; x[0] = 9; ret b[0];",
        "let s = slice.from_array(x, 0, 2); let b = slice.sub(s, 0, 1); x[0] = 9; ret b[0];",
        "let s = slice.from_array(y, 0, 2); s = slice.from_array(x, 0, 2); x[0] = 9; ret s[0];",
        "let w = Packet { s: slice.from_array(x, 0, 2) }; ret m(x, w.s);",
        "let e = Maybe::Some(slice.from_array(x, 0, 2)); x[0] = 9; ret match e { Maybe::Some(s) => s[0], Maybe::Empty => 0 };",
        "let t = (slice.from_array(x, 0, 2), 1); x[0] = 9; ret t.0[0];",
        "let e = Maybe::Some(slice.from_array(x, 0, 2)); let s = match e { Maybe::Some(b) => b, Maybe::Empty => slice.from_array(y, 0, 2) }; mutate(x); ret s[0];",
        "let s = if flag { slice.from_array(y, 0, 2) } else { slice.from_array(x, 0, 2) }; x[0] = 9; ret s[0];",
        "let s = match flag { true => slice.from_array(x, 0, 2), false => slice.from_array(y, 0, 2) }; x[0] = 9; ret s[0];",
    ] {
        let report = slice_program(body);
        assert_eq!(report.diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E_ALIAS_CONFLICT"], "{body} {:?}", diags(&report));
    }
}

#[test]
fn slice_loans_end_at_last_use_and_allow_shared_reads() {
    for body in [
        "let t = (slice.from_array(x, 0, 2), 1); let n = t.0.len; mutate(x); ret n;",
        "let e = Maybe::Some(slice.from_array(x, 0, 2)); let n = match e { Maybe::Some(s) => s.len, Maybe::Empty => 0 }; mutate(x); ret n;",
        "let s = slice.from_array(x, 0, 2); let v = s[0]; x[0] = 9; ret v + x[0];",
        "x[0] = 9; let s = slice.from_array(x, 0, 2); ret s[0];",
        "let s = slice.from_array(x, 0, 2); ret x[0] + s[0];",
        "let s = slice.from_array(x, 0, 2); ret read(x, s);",
        "let s = slice.from_array(x, 0, 2); let n = s.len; mutate(x); ret n;",
        "let e = Maybe::Some(slice.from_array(x, 0, 2)); match e { Maybe::Some(s) => { let v = s[0]; mutate(x); ret v; } Maybe::Empty => { ret 0; } }",
        "let w = Packet { s: slice.from_array(x, 0, 2) }; w.s = slice.from_array(y, 0, 2); mutate(x); ret w.s[0];",
        "let t = (slice.from_array(x, 0, 2), slice.from_array(y, 0, 2)); let s = t.1; mutate(x); ret s[0];",
        "let s = slice.from_array(x, 0, 2); let b = s; s = slice.from_array(y, 0, 2); mutate(y); ret b[0];",
        "let s = slice.from_array(x, 0, 2); let v = slice.get(s, 0); mutate(x); ret v;",
        "let s = slice.from_array(x, 0, 2); s = slice.from_array(y, 0, 2); mutate(x); ret s[0];",
        "let s = slice.from_array(x, 0, 2); mutate(x); s = slice.from_array(y, 0, 2); ret s[0];",
    ] {
        let report = slice_program(body);
        assert!(report.diags.is_empty(), "{body} {:?}", diags(&report));
    }
}

const MUTATORS: &str = "fn two(inout a: Buf, inout b: Buf) {} fn mix(inout a: Buf, view b: Buf) {} \
fn both(view a: Buf, view b: Buf) {} fn lend(view a: Buf, own b: Buf) {} fn give(own a: Buf, view b: Buf) {} \
fn whole(inout a: Pair, inout b: Buf) {} fn bump(inout p: Pair, n: i64) {} fn nums(inout a: i64, inout b: i64) {} \
fn inc(inout a: i64) -> i64 { ret 0 }";

fn with_mutators(body: &str) -> OwnReport {
    run(&format!("{MUTATORS} {body}"))
}

fn exprs(body: &str) -> Vec<Expr> {
    let program = parse(body);
    let f = program
        .functions
        .iter()
        .find(|f| f.name == "f")
        .expect("function");
    f.body
        .iter()
        .filter_map(|s| match &s.kind {
            StmtKind::Let { value, .. } => Some(value.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn place_paths_follow_fields_and_indexes_only() {
    let got: Vec<Option<Vec<String>>> =
        exprs("fn f() { let a = x let b = x.y.z let c = x[0].y let d = g(x).y let e = x.y + 1 }")
            .iter()
            .map(place_path)
            .collect();
    let path = |p: &[&str]| Some(p.iter().map(|s| s.to_string()).collect::<Vec<_>>());
    assert_eq!(
        got,
        [
            path(&["x"]),
            path(&["x", "y", "z"]),
            path(&["x", "[]", "y"]),
            None,
            None
        ]
    );
}

#[test]
fn places_overlap_exactly_when_one_is_a_prefix_of_the_other() {
    let p = |s: &str| s.split('.').map(str::to_string).collect::<Vec<_>>();
    for (a, b, want) in [
        ("a.b", "a", true),
        ("a.b", "a.b", true),
        ("a.b", "a.b.c", true),
        ("a.b", "a.c", false),
        ("a.b.c", "a.c.c", false),
        ("a", "b", false),
    ] {
        assert_eq!(overlaps(&p(a), &p(b)), want, "{a} vs {b}");
        assert_eq!(overlaps(&p(b), &p(a)), want, "{b} vs {a}");
    }
}

#[test]
fn one_place_cannot_be_two_inout_arguments() {
    expect(
        &with_mutators("fn f(inout x: Buf, inout y: Buf) {\n two(x, y)\n}"),
        &[],
        &[],
    );
    expect(
        &with_mutators("fn f(inout x: Buf) {\n two(x, x)\n}"),
        &[("E_ALIAS_CONFLICT", 3, "x")],
        &[],
    );
}

#[test]
fn inout_excludes_a_view_of_the_same_place_but_views_may_share() {
    expect(
        &with_mutators("fn f(inout x: Buf) {\n both(x, x)\n}"),
        &[],
        &[],
    );
    expect(
        &with_mutators("fn f(inout x: Buf) {\n mix(x, x)\n}"),
        &[("E_ALIAS_CONFLICT", 3, "x")],
        &[],
    );
}

#[test]
fn a_moved_argument_cannot_also_be_borrowed_in_the_same_call() {
    expect(
        &with_mutators("fn f() {\n let x = make()\n lend(x, x)\n}"),
        &[("E_USE_AFTER_MOVE", 4, "x"), ("E_ALIAS_CONFLICT", 4, "x")],
        &[],
    );
    expect(
        &with_mutators("fn f() {\n let x = make()\n give(x, x)\n}"),
        &[("E_USE_AFTER_MOVE", 4, "x"), ("E_ALIAS_CONFLICT", 4, "x")],
        &[],
    );
}

#[test]
fn field_paths_alias_their_owner_and_not_their_siblings() {
    expect(
        &with_mutators("fn f(inout s: Pair, inout w: Wrap) {\n two(s.left, s.right)\n two(w.inner.left, w.inner.right)\n two(s.left, w.inner.left)\n}"),
        &[],
        &[],
    );
    expect(
        &with_mutators("fn f(inout s: Pair) {\n whole(s, s.left)\n}"),
        &[("E_ALIAS_CONFLICT", 3, "s.left")],
        &[],
    );
    expect(
        &with_mutators("fn f(inout w: Wrap) {\n two(w.inner.left, w.inner.left)\n}"),
        &[("E_ALIAS_CONFLICT", 3, "w.inner.left")],
        &[],
    );
}

#[test]
fn indexed_places_are_assumed_to_alias() {
    expect(
        &with_mutators("fn f(inout p: Pair, inout q: Pair) {\n nums(p.n, q.n)\n}"),
        &[],
        &[],
    );
    expect(
        &with_mutators("fn f(inout xs: Slice<i64>) {\n nums(xs[0], xs[1])\n}"),
        &[("E_ALIAS_CONFLICT", 3, "xs.[]")],
        &[],
    );
}

#[test]
fn a_scalar_passed_by_value_is_copied_before_the_inout_borrow() {
    expect(
        &with_mutators("fn f(inout s: Pair) {\n bump(s, s.n)\n}"),
        &[],
        &[],
    );
}

#[test]
fn aggregate_copies_do_not_alias_neighboring_writes() {
    expect(
        &run("struct Point { x: i64 }
            fn update(a: [i64; 4], inout b: [i64; 4], inout p: Point, q: Point) {
                b[0] = a[1]; p.x = q.x + 1;
            }
            fn f(inout a: [i64; 4], inout p: Point) { update(a, a, p, p) }"),
        &[],
        &[],
    );
    expect(
        &run(&format!(
            "{TEXT} struct Point {{ x: i64 }}
            fn read(p: Point, view s: Slice<u8>) {{}}
            fn f(p: Point, t: Text) {{ read(p, t.data) }}"
        )),
        &[],
        &["Text"],
    );
}

#[test]
fn enum_copies_do_not_alias_inout_arguments() {
    expect(
        &run("enum Count { Empty, Full(i64) }
            enum Opt<T> { None, Some(T) }
            fn update(inout a: Count, b: Count, c: Opt<i64>, inout d: Opt<i64>) {}
            fn f(inout x: Count, inout y: Opt<i64>) { update(x, x, y, y) }"),
        &[],
        &[],
    );
}

#[test]
fn one_enum_place_cannot_be_two_inout_arguments() {
    expect(
        &run("enum Count { Empty, Full(i64) }
            fn update(inout a: Count, inout b: Count) {}
            fn f(inout x: Count) { update(x, x) }"),
        &[("E_ALIAS_CONFLICT", 4, "x")],
        &[],
    );
}

#[test]
fn aggregate_arguments_are_read_in_order() {
    let write = "fn write(inout a: [i64; 4]) -> i64 { a[0] = 9; ret 0 }
        fn read(a: [i64; 4], n: i64, b: [i64; 4]) {}
        fn f(inout a: [i64; 4]) { read(a, write(a), a) }";
    expect(&run(write), &[("E_ALIAS_CONFLICT", 4, "inout a")], &[]);
    expect(
        &run(&write.replace("read(a:", "read(view a:")),
        &[("E_ALIAS_CONFLICT", 4, "inout a")],
        &[],
    );
    let decl = "struct Point { x: i64 } struct Holder { p: Point, b: Buf }
        fn finish(h: Holder) -> i64 { ret 0 }";
    expect(
        &run(&format!(
            "{decl} fn pair(p: Point, n: i64) {{}}
            fn f(h: Holder) {{ pair(h.p, finish(h)) }}"
        )),
        &[],
        &[],
    );
    expect(
        &run(&format!(
            "{decl} fn pair(n: i64, p: Point) {{}}
            fn f(h: Holder) {{ pair(finish(h), h.p) }}"
        )),
        &[("E_USE_AFTER_MOVE", 4, "h")],
        &[],
    );
}

#[test]
fn aggregate_borrows_and_slice_storage_still_alias() {
    let decl = "struct Point { x: i64 } fn project(view p: Point) -> view Point { ret p }";
    for (mode, arg) in [("view ", "p"), ("inout ", "p"), ("", "project(p)")] {
        expect(
            &run(&format!(
                "{decl} fn edit(inout a: Point, {mode}b: Point) {{ a.x = 9 }}
                fn f(inout p: Point) {{ edit(p, {arg}) }}"
            )),
            &[("E_ALIAS_CONFLICT", 3, "p")],
            &[],
        );
    }
    expect(
        &run("struct S { data: Slice<i64> } fn edit(inout a: S, b: S) {}
            fn f(s: S) { edit(s, s) }"),
        &[("E_ALIAS_CONFLICT", 3, "s")],
        &[],
    );
}

#[test]
fn inout_needs_a_mutable_place() {
    expect(&with_mutators("fn f(inout n: i64) {\n inc(n)\n}"), &[], &[]);
    expect(
        &with_mutators("const K: i64 = 1 fn f() {\n inc(K)\n inc(1 + 2)\n}"),
        &[
            ("E_TYPE_MISMATCH", 3, "inout"),
            ("E_TYPE_MISMATCH", 4, "inout"),
        ],
        &[],
    );
    let report = with_mutators("fn f(view n: i64, view s: Pair) {\n inc(n)\n inc(s.n)\n}");
    expect(
        &report,
        &[("E_VIEW_MUTATE", 3, "view"), ("E_VIEW_MUTATE", 4, "view")],
        &[],
    );
    assert!(report.diags[1].message.contains("`s`"));
}

#[test]
fn an_inout_call_cannot_share_an_expression_with_its_target() {
    expect(
        &with_mutators("fn f(inout n: i64) {\n let r = inc(n)\n let s = r + n\n}"),
        &[],
        &[],
    );
    expect(
        &with_mutators("fn f(inout n: i64) {\n let r = inc(n) + n\n}"),
        &[("E_ALIAS_CONFLICT", 3, "inout n")],
        &[],
    );
    expect(
        &with_mutators("fn f(inout n: i64) {\n while inc(n) > 0 {}\n}"),
        &[("E_ALIAS_CONFLICT", 3, "inout n")],
        &[],
    );
}

#[test]
fn explicit_take_requires_initialized_inout_writebacks() {
    let start = "fn f(inout b: Buf, cond: bool) -> Buf { let own prior: Buf = b;";
    let check = |body: &str| run(&format!("{start} {body} ret prior; }}"));
    expect(&check("b = make();"), &[], &[]);
    expect(
        &check("if cond { b = make(); } else { b = make(); }"),
        &[],
        &[],
    );
    expect(&check("if cond { b = make(); } b = make();"), &[], &["Buf"]);
    for (body, code) in [
        ("", "E_STACK_ESCAPE"),
        ("if cond { b = make(); }", "E_STACK_ESCAPE"),
        ("if cond { ret prior; } b = make();", "E_STACK_ESCAPE"),
        ("peek(b); b = make();", "E_USE_AFTER_MOVE"),
        ("b.ptr = 2; b = make();", "E_USE_AFTER_MOVE"),
    ] {
        let report = check(body);
        assert!(report.diags.iter().any(|d| d.code == code), "{body}");
    }
    for (body, code) in [
        (
            "fn f(view b: Buf) { let own prior: Buf = b; }",
            "E_STACK_ESCAPE",
        ),
        (
            "fn f(inout b: Buf) { let view v = b; let own prior: Buf = b; b = make(); peek(v); }",
            "E_ALIAS_CONFLICT",
        ),
        (
            "fn f(inout b: Buf) { let inout v = b; let own prior: Buf = v; }",
            "E_STACK_ESCAPE",
        ),
        (
            "fn f(inout b: Buf) { let own prior: Buf = b; }",
            "E_STACK_ESCAPE",
        ),
    ] {
        assert!(run(body).diags.iter().any(|d| d.code == code), "{body}");
    }
}

#[test]
fn assignment_through_a_view_is_rejected_and_through_inout_drops_the_old_value() {
    expect(&run("fn f(inout b: Buf) {\n b = make()\n}"), &[], &["Buf"]);
    expect(
        &run("fn f(view b: Buf) {\n b = make()\n}"),
        &[("E_VIEW_MUTATE", 3, "view")],
        &[],
    );
}

#[test]
fn a_view_local_holds_a_droppable_place_without_moving_it() {
    expect(
        &run("fn f(p: Pair) {\n let view n = p.n\n}"),
        &[],
        &["Pair"],
    );
    expect(
        &run("fn f() {\n let a = make()\n let view v: Buf = a\n peek(a)\n}"),
        &[],
        &["Buf"],
    );
}

const TEXT: &str = "struct Text { data: Slice<u8> } drop Text(self) eff { mem } {} \
fn mk() -> Text { ret Text { data: slice.from_str(\"x\") } }";

#[test]
fn a_slice_of_a_local_owner_cannot_escape() {
    expect(
        &run(&format!(
            "{TEXT} fn f() -> i64 {{\n let t = mk()\n ret slice.len(t.data)\n}}"
        )),
        &[],
        &["Text"],
    );
    expect(
        &run(&format!(
            "{TEXT} fn f() -> Slice<u8> {{\n let t = mk()\n ret t.data\n}}"
        )),
        &[("E_STACK_ESCAPE", 4, "")],
        &["Text"],
    );
    expect(
        &run(&format!(
            "{TEXT} fn f() {{\n let t = mk()\n let s = slice.sub(t.data, 0, 1)\n}}"
        )),
        &[],
        &["Text"],
    );
}

#[test]
fn a_slice_of_a_borrowed_parameter_may_be_returned() {
    for mode in ["view", "inout"] {
        expect(
            &run(&format!(
                "{TEXT} fn f({mode} t: Text) -> Slice<u8> {{\n ret slice.sub(t.data, 0, 1)\n}}"
            )),
            &[],
            &[],
        );
    }
    expect(
        &run(&format!(
            "{TEXT} fn f(t: Text) -> Slice<u8> {{\n ret t.data\n}}"
        )),
        &[("E_STACK_ESCAPE", 3, "")],
        &["Text"],
    );
}

#[test]
fn matched_slice_keeps_the_source_borrow_through_its_last_read() {
    let check = |body: &str| {
        run(&format!(
            "{TEXT} enum Part {{ Some(Slice<u8>), None }}
             fn part(view line: Slice<u8>) -> Part {{ ret Part::Some(line); }}
             fn change(inout t: Text) {{}}
             fn f() {{
                 let t = mk();
                 match part(t.data) {{
                     Part::Some(s) => {{ {body} }}
                     Part::None => {{ change(t); }}
                 }}
             }}"
        ))
    };
    expect(&check("slice.len(s); change(t);"), &[], &["Text"]);
    for body in [
        "change(t); slice.len(s);",
        "let prefix = slice.sub(s, 0, 1); change(t); slice.len(prefix);",
    ] {
        expect(&check(body), &[("E_ALIAS_CONFLICT", 8, "t")], &["Text"]);
    }
}

#[test]
fn slice_projections_preserve_the_selected_input() {
    let decl = format!(
        "{TEXT} enum Part {{ Some(Slice<u8>), None }}
         fn select(view other: Text, view line: Slice<u8>, end: i64) -> Slice<u8> {{
             if end == 0 {{ ret slice.sub(line, 0, 0); }}
             let prefix = slice.sub(line, 0, end);
             ret prefix;
         }}"
    );
    for result in ["text", "slice.sub(text, 0, slice.len(text))"] {
        expect(
            &run(&format!(
                "{decl} fn f(view line: Slice<u8>) -> Part {{
                    let other = mk();
                    let text = select(other, line, slice.len(line));
                    other = mk();
                    ret Part::Some({result});
                }}"
            )),
            &[],
            &["Text", "Text"],
        );
    }
    expect(
        &run(&format!(
            "{decl} fn f(view line: Slice<u8>) -> Slice<u8> {{
                let other = mk();
                ret select(other, line, slice.len(line));
            }}"
        )),
        &[],
        &["Text"],
    );
}

#[test]
fn slice_projections_resolve_qualified_calls_and_all_return_paths() {
    let mut program = parse(
        "enum Part { Some(Slice<u8>), None }
         fn project(view left: Slice<u8>, view right: Slice<u8>) -> Slice<u8> {
             ret pick(right, left);
         }
         fn pick(view a: Slice<u8>, view b: Slice<u8>) -> Slice<u8> { ret b; }
         fn f(view line: Slice<u8>) -> Part {
             let a: [u8; 1] = [0];
             ret Part::Some(project(line, slice.from_array(a, 0, 1)));
         }",
    );
    let mut other = parse("fn pick(view a: Slice<u8>, view b: Slice<u8>) -> Slice<u8> { ret a; }")
        .functions
        .pop()
        .unwrap();
    other.crate_name = "other".into();
    for f in &mut program.functions {
        f.crate_name = "app".into();
    }
    program.functions.push(other);
    let f = program.functions.iter().find(|f| f.name == "f").unwrap();
    expect(&analyze(&TypeTable::new(&program), f, None), &[], &[]);
}

#[test]
fn slice_projections_reject_unproven_sources() {
    let decl = format!(
        "{TEXT} enum Part {{ Some(Slice<u8>), None }}
         fn select(view line: Slice<u8>) -> Slice<u8> {{ ret line; }}
         fn bytes(view t: Text) -> Slice<u8> {{ ret t.data; }}
         fn choose(view line: Slice<u8>, view t: Text, flag: bool) -> Slice<u8> {{
             if flag {{ ret line; }}
             ret select(bytes(t));
         }}
         fn either(view a: Slice<u8>, view b: Slice<u8>, flag: bool) -> Slice<u8> {{
             if flag {{ ret a; }}
             ret b;
         }}
         extern \"C\" fn opaque_slice(view line: Slice<u8>) -> Slice<u8>;"
    );
    for source in [
        "select(t.data)",
        "select(bytes(t))",
        "select(slice.from_array(a, 0, 1))",
        "choose(line, t, flag)",
        "either(line, bytes(t), flag)",
        "select(alias)",
        "opaque_slice(line)",
    ] {
        let report = run(&format!(
            "{decl} fn f(view line: Slice<u8>, flag: bool) -> Part {{
                let t = mk();
                let a: [u8; 1] = [0];
                let alias = line;
                if flag {{ alias = slice.from_array(a, 0, 1); }}
                let text = {source};
                ret Part::Some(slice.sub(text, 0, slice.len(text)));
            }}"
        ));
        assert!(
            report.diags.iter().any(|d| d.code == "E_STACK_ESCAPE"),
            "{source}"
        );
    }
}

#[test]
fn slice_projections_keep_the_original_loan_live() {
    let decl = "fn select(view s: Slice<u8>) -> Slice<u8> { ret s; }
                fn write(inout s: Slice<u8>) {}";
    let report = run(&format!(
        "{decl} fn f(inout line: Slice<u8>) {{
            let text = select(line);
            let part = slice.sub(text, 0, 1);
            write(line);
            slice.len(part);
        }}"
    ));
    expect(&report, &[("E_ALIAS_CONFLICT", 6, "line")], &[]);
}

#[test]
fn a_projection_return_borrows_without_moving() {
    expect(
        &run("fn f(view p: Pair) -> view Buf {\n ret p.left\n}"),
        &[],
        &[],
    );
    expect(
        &run("fn f(view p: Pair) -> Buf {\n ret p.left\n}"),
        &[("E_PARTIAL_MOVE", 3, "p.left")],
        &[],
    );
}

#[test]
fn a_drop_body_cannot_move_or_replace_its_receiver() {
    let unit = |body: &str| {
        run_as(
            &format!("{MUTATORS} fn unit(own me: Pair) {{\n {body}\n}}"),
            "unit",
            Some("me"),
        )
    };
    expect(&unit("two(me.left, me.right)"), &[], &[]);
    expect(&unit("keep(me)"), &[("E_UNSUPPORTED_DROP", 3, "me")], &[]);
    let reassigned = unit("me = Pair { left: make(), right: make(), n: 0 }");
    assert_eq!(
        diags(&reassigned),
        [("E_UNSUPPORTED_DROP", 3, "self".to_string())]
    );
    expect(
        &unit("whole(me, me.left)"),
        &[("E_ALIAS_CONFLICT", 3, "me.left")],
        &[],
    );
}

#[test]
fn a_drop_body_cannot_hand_off_a_receiver_that_owns_linear_fields() {
    let decl = "resource Handle [Open] struct Guard { h: Handle@Open } struct Plain { n: i64 } \
fn look(view g: Guard) {} fn see(view p: Plain) {}";
    expect(
        &run_as(
            &format!("{decl} fn unit(own me: Plain) {{\n see(me)\n}}"),
            "unit",
            Some("me"),
        ),
        &[],
        &[],
    );
    expect(
        &run_as(
            &format!("{decl} fn unit(own me: Guard) {{\n look(me)\n}}"),
            "unit",
            Some("me"),
        ),
        &[("E_UNSUPPORTED_DROP", 3, "self")],
        &[],
    );
}

#[test]
fn a_later_argument_cannot_consume_what_an_earlier_one_borrows() {
    let decl = "fn zap(b: Buf) -> i64 { ret 0 } fn vb(view a: Buf, n: i64) {} fn ib(inout a: Buf, n: i64) {} fn after(n: i64, view a: Buf) {}";
    expect(
        &run(&format!(
            "{decl} fn f() {{\n let x = make()\n vb(x, 1)\n vb(x, x.ptr)\n take(x)\n}}"
        )),
        &[],
        &[],
    );
    for call in ["vb(x, zap(x))", "ib(x, zap(x))", "after(zap(x), x)"] {
        expect(
            &run(&format!("{decl} fn f() {{\n let x = make()\n {call}\n}}")),
            &[("E_USE_AFTER_MOVE", 4, "x")],
            &[],
        );
    }
}

#[test]
fn a_borrowed_slice_stays_owned_while_indexes_and_offsets_are_evaluated() {
    let decl = format!("{TEXT} fn gulp(t: Text) -> i64 {{ ret 0 }}");
    let uses = [
        "let x = t.data[IDX]",
        "let x = slice.get(t.data, IDX)",
        "slice.set(t.data, IDX, 1)",
    ];
    for template in uses {
        let body = |index: &str| {
            format!(
                "{decl} fn f() {{\n let t = mk()\n {}\n}}",
                template.replace("IDX", index)
            )
        };
        expect(&run(&body("slice.len(t.data)")), &[], &["Text"]);
        expect(&run(&body("gulp(t)")), &[("E_USE_AFTER_MOVE", 4, "t")], &[]);
    }
}

#[test]
fn scoped_loans_lock_only_their_place_through_last_use() {
    expect(&with_mutators("fn f(inout s: Pair) { if true { let inout a = s.left; let view b = s.right; mix(a, b); } two(s.left, s.right); }"), &[], &[]);
    for body in [
        "let view a = s.left; s.left = make(); peek(a);",
        "let inout a = s.left; peek(s.left); peek(a);",
        "let inout a = s.left; let view b = a; a = make(); peek(b);",
        "let view a = s.left; two(s.left, s.right); peek(a);",
        "let inout a = s.left; let inout b = s.left; peek(a); peek(b);",
    ] {
        let report = with_mutators(&format!("fn f(inout s: Pair) {{ {body} }}"));
        assert!(
            report.diags.iter().any(|d| d.code == "E_ALIAS_CONFLICT"),
            "{body}: {:?}",
            diags(&report)
        );
    }
}

#[test]
fn local_slice_reborrows_retain_the_owner() {
    let prefix = format!("{TEXT} fn bytes(view t: Text) -> Slice<u8> {{ ret t.data }}");
    expect(
        &run(&format!(
            "{prefix} fn f(view t: Text) -> Slice<u8> {{ let s = bytes(t); let v = s; ret v }}"
        )),
        &[],
        &[],
    );
    for body in [
        "let s = bytes(t); let v = s; ret v",
        "let s = bytes(t); t = mk(); slice.len(s); ret slice.from_str(\"\")",
        "let s = bytes(t); let xs = [s]; ret slice.from_str(\"\")",
        "let view a = t; let other = t; bytes(a); ret slice.from_str(\"\")",
    ] {
        let report = run(&format!(
            "{prefix} fn f() -> Slice<u8> {{ let t = mk(); {body} }}"
        ));
        assert!(
            report
                .diags
                .iter()
                .any(|d| matches!(d.code, "E_STACK_ESCAPE" | "E_ALIAS_CONFLICT")),
            "{body}: {:?}",
            diags(&report)
        );
    }
}

#[test]
fn match_inout_hint_requires_a_write_to_the_borrowed_payload() {
    for (body, suggests_inout) in [
        ("b.ptr = 1", true),
        ("inc(b.ptr)", true),
        ("peek(b)", false),
        ("take(b)", false),
        ("b.ptr = 1; take(b)", false),
        ("let other = make(); inc(other.ptr)", false),
        ("if true { let b = make(); inc(b.ptr) }", false),
    ] {
        let report = with_mutators(&format!(
            "fn f(inout m: Msg) {{ match m {{ Msg::Data(b) => {{ {body} }} Msg::Empty => {{}} }} }}"
        ));
        let diag = &report.diags[0];
        assert_eq!(diag.code, "E_STACK_ESCAPE", "{body}");
        assert_eq!(
            diag.hint.contains("`match inout m`"),
            suggests_inout,
            "{body}"
        );
    }
    let report = with_mutators(
        "fn f(view m: Msg) { match m { Msg::Data(b) => { inc(b.ptr) } Msg::Empty => {} } }",
    );
    assert_eq!(report.diags[0].code, "E_VIEW_MUTATE");
    assert!(!report.diags[0].hint.contains("match inout"));
}

#[test]
fn match_inout_lends_the_payload_without_cleanup_or_move() {
    let report = run("fn f(inout m: Msg) { match inout m { Msg::Data(b) => { peek(b); } Msg::Empty => { m = Msg::Data(make()); } } }");
    expect(&report, &[], &["Msg"]);
    for body in ["take(b)", "m = Msg::Empty"] {
        let report = run(&format!("fn f(inout m: Msg) {{ match inout m {{ Msg::Data(b) => {{ {body} }} Msg::Empty => {{}} }} }}"));
        assert!(!report.diags.is_empty(), "{body}");
    }
}

#[test]
fn early_return_branch_ends_outer_slice_loan_unless_used_before_return() {
    let ok = run("fn f(flag: bool) -> i64 {
            let x: [i64; 2] = [1, 2];
            let s = slice.from_array(x, 0, 2);
            if flag {
                x[0] = 9;
                ret x[0];
            }
            ret s[0];
        }");
    expect(&ok, &[], &[]);
    let bad = run("fn f(flag: bool) -> i64 {
            let x: [i64; 2] = [1, 2];
            let s = slice.from_array(x, 0, 2);
            if flag {
                x[0] = 9;
                ret s[0];
            }
            ret s[1];
        }");
    assert!(
        bad.diags.iter().any(|d| d.code == "E_ALIAS_CONFLICT"),
        "{:?}",
        bad.diags.iter().map(|d| d.code).collect::<Vec<_>>()
    );
}
