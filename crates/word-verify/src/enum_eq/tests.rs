use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn diagnostics(src: &str) -> Vec<crate::Diagnostic> {
    diagnostics_for(src, "linux-x64")
}

fn diagnostics_for(src: &str, target: &str) -> Vec<crate::Diagnostic> {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    Verifier::new_for_target(&program, target)
        .verify_uncached()
        .diagnostics
}

fn proves(src: &str) {
    let errors = diagnostics(src);
    assert!(errors.is_empty(), "{src}\n{errors:#?}");
}

fn rejects(src: &str, code: &str) {
    let errors = diagnostics(src);
    assert!(errors.iter().any(|d| d.code == code), "{src}\n{errors:#?}");
}

#[test]
fn pure_computations_agree_only_on_the_same_enum_version() {
    let src = "enum E { A(i64), B(i64) }
        fn value(view e: E) -> i64 { ret match e { E::A(n) => n, E::B(n) => 0 }; }
        fn change(inout e: E) { e = E::A(-9223372036854775808); }
        fn sign(own e: E, view other: E) -> i64 {
            if value(e) > -1000000 { ret -value(e); }
            ret 0;
        }";
    proves(src);
    proves(&src.replace("if value(e)", "if true && value(e)"));
    rejects(
        &src.replace("if value(e)", "if true || value(e)"),
        "E_INT_OVERFLOW",
    );
    for changed in [
        "change(e); ret -value(e);",
        "e = E::A(-9223372036854775808); ret -value(e);",
        "ret -value(other);",
    ] {
        rejects(&src.replace("ret -value(e);", changed), "E_INT_OVERFLOW");
    }
}

#[test]
fn stored_enum_comparisons_include_the_active_payload() {
    let src = "enum Item { Number(i64), Missing }
        fn f(x:Item) {
            ghost let s:Seq<Item> = seq_push(seq_empty(), Item::Number(1));
            ghost let m:Map<i64,Item> = map_put(map_empty(), 3, seq_get(s,0));
            assert(same_value(map_get(m,3), Item::Number(1)));
            ghost s = seq_push(s, x);
            assert(same_value(seq_get(s,1), x));
        }";
    proves(src);
    rejects(
        &src.replace("m,3), Item::Number(1)", "m,3), Item::Number(2)"),
        "E_ASSERT_FAIL",
    );
    rejects(
        &src.replace("seq_get(s,1), x", "seq_get(s,0), x"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn nested_identity_uses_only_the_selected_payload() {
    let source = "enum Cell { Present(i64), Empty }
        enum Wrapper { Leaf(Cell), Missing }
        struct One { first: Cell }
        model items: Seq<Cell> = seq_push(seq_empty(), first)
        fn get(view xs: One) -> Cell
            ens same_value(ret, seq_get(xs.items, 0))
        { ret xs.first; }
        fn read(view xs: One) -> Wrapper
            ens same_value(ret, Wrapper::Leaf(seq_get(xs.items, 0)))
        { let c = get(xs); ret Wrapper::Leaf(c); }
        fn compare(x: Cell, y: Cell) req same_value(x, y) {
            let pair = Wrapper::Leaf(x);
            assert(same_value(pair, Wrapper::Leaf(y)));
        }";
    proves(source);
    rejects(&source.replace("req same_value(x, y)", ""), "E_ASSERT_FAIL");
    rejects(
        &source.replace("ret Wrapper::Leaf(c)", "ret Wrapper::Leaf(Cell::Empty)"),
        "E_POSTCOND_FAIL",
    );
}

#[test]
fn payload_identity_survives_generic_forwarding() {
    let src = "enum Choice { A(i64), B }
        fn copy<T>(v:T) -> T ens same_value(ret, old(v)) { ret v }
        fn f(x:i64) {
            let item = copy(Choice::A(x));
            assert(same_value(item, Choice::A(x)));
        }";
    proves(src);
    rejects(
        &src.replace("item, Choice::A(x)", "item, Choice::A(wrapping_add(x, 1))"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn payload_bounds_follow_the_selected_variant() {
    let src = r#"
        enum Outcome<T> { Got(T), Failed(i64), Empty }
        fn bounded(x: i64) -> Outcome<i64>
            ens match ret { Outcome::Got(n) => n >= 0 && n <= x, Outcome::Failed(_) => true, Outcome::Empty => true }
        {
            if x < 0 { ret Outcome::Failed(x); }
            if x == 0 { ret Outcome::Empty; }
            ret Outcome::Got(x);
        }
        fn caller(x: i64) -> i64
            ens ret >= 0 && (ret == 0 || ret <= x)
        {
            match bounded(x) {
                Outcome::Got(k) => { ret k; },
                _ => { ret 0; }
            }
        }
    "#;
    proves(src);
    for value in ["-1", "2"] {
        rejects(
            &src.replace("Got(x)", &format!("Got({value})")),
            "E_POSTCOND_FAIL",
        );
    }
    rejects(&src.replace("ret <= x", "ret < x"), "E_POSTCOND_FAIL");
    rejects(&src.replace("Got(k)", "Failed(k)"), "E_POSTCOND_FAIL");
}

#[test]
fn payload_old_uses_the_entry_value() {
    let src = r#"
        enum Change { Before(i64), Missing }
        fn reset(inout x: i64) -> Change
            ens match ret { Change::Before(n) => n == old(x), _ => true }
        {
            let saved = x;
            x = 0;
            ret Change::Before(saved);
        }
        fn check(inout x: i64) -> i64 ens ret == old(x) {
            let saved = x;
            match reset(x) {
                Change::Before(n) => { ret n; },
                _ => { ret saved; }
            }
        }
    "#;
    proves(src);
    rejects(
        &src.replace("Before(saved)", "Before(x)"),
        "E_POSTCOND_FAIL",
    );
    rejects(&src.replace("ret == old(x)", "ret == x"), "E_POSTCOND_FAIL");

    let indexed = r#"
        enum Pick { At(i64), Missing }
        fn select(inout xs: [i64;2]) -> Pick
            req xs[1] == 5
            ens match ret { Pick::At(k) => k >= 0 && k < 2 && old(xs[k]) == 5, Pick::Missing => true }
        {
            xs[1] = 4;
            ret Pick::At(1);
        }
    "#;
    proves(indexed);
    rejects(&indexed.replace("At(1)", "At(0)"), "E_POSTCOND_FAIL");
}

#[test]
fn payload_boolean_and_wildcard_are_scoped() {
    let src = r#"
        enum Flag { Set(bool), Clear }
        fn flag(x: Flag, b: bool) -> bool
            ens match x { Flag::Set(b) => ret == b, _ => ret == b }
        {
            match x { Flag::Set(v) => { ret v; }, _ => { ret b; } }
        }
    "#;
    proves(src);
    rejects(&src.replace("ret v;", "ret b;"), "E_POSTCOND_FAIL");
    rejects(&src.replace("ret b;", "ret !b;"), "E_POSTCOND_FAIL");
}

#[test]
fn payload_receive_contract_allows_errors_and_short_reads() {
    let src = r#"
        enum Read<T, E> { Bytes(T), Error(E) }
        opaque struct Socket { handle: TcpStream@Open }
        drop Socket(self) eff { net, mem } { let closed = net.close(self.handle); }
        fn status(raw: i64) -> Read<i64, i64>
            ens match ret { Read::Bytes(n) => n >= 0 && n == raw, Read::Error(_) => true }
        {
            if raw < 0 { ret Read::Error(raw); }
            ret Read::Bytes(raw);
        }
        fn receive(inout s: Socket, inout buf: Slice<u8>) -> Read<i64, i64>
            ens match ret { Read::Bytes(n) => n >= 0 && n <= buf.len, Read::Error(_) => true }
            eff { net, mem }
        {
            if buf.len == 0 { ret Read::Bytes(0); }
            ret status(net.recv(s.handle, buf));
        }
        fn checked(inout s: Socket, inout data: Slice<u8>) -> i64
            ens ret >= 0 && ret <= data.len
            eff { net, mem }
        {
            match receive(s, data) {
                Read::Bytes(k) => { assert(k >= 0 && k <= data.len); ret k; },
                Read::Error(_) => { ret 0; }
            }
        }
    "#;
    for target in ["linux-x64", "windows-x64"] {
        let errors = diagnostics_for(src, target);
        assert!(errors.is_empty(), "{target}\n{errors:#?}");
        for (bad, code) in [
            (
                src.replace("n <= buf.len", "n < buf.len"),
                "E_POSTCOND_FAIL",
            ),
            (
                src.replace("k <= data.len", "k == data.len"),
                "E_ASSERT_FAIL",
            ),
            (src.replace("k >= 0", "k > 0"), "E_ASSERT_FAIL"),
            (
                src.replace(
                    "ret status(net.recv(s.handle, buf));",
                    "ret Read::Bytes(net.recv(s.handle, buf));",
                ),
                "E_POSTCOND_FAIL",
            ),
        ] {
            let errors = diagnostics_for(&bad, target);
            assert!(
                errors.iter().any(|d| d.code == code),
                "{target}\n{bad}\n{errors:#?}"
            );
        }
    }
}

#[test]
fn payload_rejects_partial_duplicate_and_unscoped_arms() {
    let contract = |arms: &str| {
        format!("enum Choice {{ A(i64), B }} fn f(x: Choice) -> i64 ens match x {{ {arms} }} {{ ret 1; }}")
    };
    for arms in [
        "Choice::A(n) => n == n",
        "Choice::A(n) => n == n, Choice::A(q) => false, Choice::B => true",
        "Choice::A(n) => { let y = n; y == n }, Choice::B => true",
        "Choice::A(n) => true, Choice::B => n == n",
        "Choice::A(n) => old(n) == n, Choice::B => true",
        "Choice::A(n) => n, Choice::B => true",
        "Choice::A(n) => clock.now_ns() == n, Choice::B => true",
    ] {
        assert!(!diagnostics(&contract(arms)).is_empty(), "{arms}");
    }
    let borrowed = contract("Choice::A(n) => n == n, Choice::B => true");
    assert!(!diagnostics(&borrowed.replace("match x", "match inout x")).is_empty());
}

#[test]
fn payload_precondition_and_negation_guard_the_correct_arm() {
    let src = r#"
        enum Reading { Number(i64), Error }
        fn check(r: Reading)
            req !(match r { Reading::Number(n) => n < 0, Reading::Error => false })
        {
            match r { Reading::Number(k) => { assert(k >= 0); }, _ => {} }
        }
        fn use_reading() { check(Reading::Number(0)); check(Reading::Error); }
    "#;
    proves(src);
    rejects(&src.replace("k >= 0", "k > 0"), "E_ASSERT_FAIL");
    rejects(&src.replace("Number(0)", "Number(-1)"), "E_PRECOND_FAIL");
}

#[test]
fn payload_constructor_preserves_the_value() {
    let src = r#"
        enum Value { Number(i64), Test(bool) }
        fn check(x: i64)
            ens match Value::Number(x) { Value::Number(n) => n == x, _ => false }
            ens match Value::Test(x > 0) { Value::Test(flag) => flag == (x > 0), _ => false }
        {}
    "#;
    proves(src);
    rejects(&src.replace("n == x", "n != x"), "E_POSTCOND_FAIL");
    rejects(&src.replace("flag ==", "flag !="), "E_POSTCOND_FAIL");
}

#[test]
fn inferred_payload_bounds_are_variant_specific() {
    let src = r#"
        enum Status { Ok(i64), Err(i64) }
        fn check(x: i64) -> Status {
            if x == 0 { ret Status::Err(1); }
            if x < 0 { ret Status::Err(2); }
            ret Status::Ok(x);
        }
        fn main() -> i64 ens ret >= -2 && ret <= 0 {
            ret match check(-5) {
                .Ok(v) => 0,
                .Err(code) => 0 - code,
            };
        }
    "#;
    proves(src);
    proves(&src.replace(
        "ret match check(-5)",
        "let result = check(-5); ret match result",
    ));
    proves(&src.replace("Err(2)", "Err(1 + x % 2)"));
    proves(
        "enum Reply { Error(i64) }
        fn answer(n: i64{1..3}) -> Reply { ret Reply::Error(n); }
        fn read() { match answer(1) { .Error(code) => { assert(code >= 1 && code <= 2); } } }",
    );
    rejects(
        &src.replace(
            "ret Status::Ok(x);",
            "let other = Status::Err(x); ret other;",
        ),
        "E_INT_OVERFLOW",
    );
    rejects(&src.replace("Err(2)", "Err(x)"), "E_INT_OVERFLOW");
    rejects(&src.replace("Err(2)", "Err(3)"), "E_POSTCOND_FAIL");
    rejects(
        &src.replace("Ok(v) => 0", "Ok(v) => 0 - v"),
        "E_INT_OVERFLOW",
    );
}
