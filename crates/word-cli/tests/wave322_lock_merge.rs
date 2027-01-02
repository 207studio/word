mod support;

use std::fs;
use support::Scratch;

const VERIFY: &[&str] = &["verify", "a/lib.word", "--spec-lock=base/lib.word"];
const WS_VERIFY: &[&str] = &["ws", "verify", "a", "--spec-lock=base"];
const MERGE: &[&str] = &[
    "parallel-merge",
    "base/lib.word",
    "a/lib.word",
    "b/lib.word",
    "-o",
    "out.word",
];
const WS_MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];

fn invoke(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .arg("--format=agent")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?} {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn inputs(base: &str, a: &str, b: &str) -> Scratch {
    let dir = Scratch::new();
    for (name, source) in [("base", base), ("a", a), ("b", b)] {
        let root = dir.0.join(name);
        fs::create_dir(&root).unwrap();
        fs::write(
            root.join("Word.toml"),
            "[package]\nname = \"sample\"\nkind = \"lib\"\nentry = \"lib.word\"\n",
        )
        .unwrap();
        fs::write(root.join("lib.word"), source).unwrap();
    }
    dir
}

fn reject(dir: &Scratch, args: &[&str], reason: &str) -> String {
    reject_lock(dir, &[args, &["--lock-tests"]].concat(), reason)
}

fn reject_lock(dir: &Scratch, args: &[&str], reason: &str) -> String {
    let json = invoke(dir, args, 1);
    assert!(
        json.contains("E_SPEC_WEAKENED") && json.contains(reason),
        "{json}"
    );
    assert!(!dir.0.join("out.word").exists() && !dir.0.join("out").exists());
    json
}

const STRUCT_GUARD: &str = "struct P { a: i64, b: i64 }
    fn guard(p: P) {
        match p { P { a: x, b: 1 } if x >= 0 => { rt.trap(); } _ => {} }
    }";

#[test]
fn compiled_pattern_guards_control_trap_reachability() {
    for (base, guard) in [
        (STRUCT_GUARD, "x >= 0"),
        (
            "fn guard(p: (i64, i64)) {
                match p { (x, 1) if x >= 0 => { rt.trap(); } _ => {} }
            }",
            "x >= 0",
        ),
        (
            "enum E { Some(i64), None } enum Outer { W(E), Empty }
            fn guard(p: Outer) {
                match p { .W(.Some(x)) if x >= 0 => { rt.trap(); } _ => {} }
            }",
            "x >= 0",
        ),
        (
            "fn guard(a: i64) {
                match a { 0..10 if a > 5 => { rt.trap(); } _ => {} }
            }",
            "a > 5",
        ),
    ] {
        let dir = inputs(base, &base.replace(guard, "false"), base);
        reject_lock(&dir, VERIFY, "rt.trap");
    }
}

#[test]
fn compiled_pattern_guards_shadow_integer_parameters() {
    let statement = STRUCT_GUARD.replace("guard(p: P)", "guard(x: u8, p: P)");
    let expression = "struct P { a: i64, b: i64 }
        fn guard(x: u8, p: P) -> i64 {
            ret match p { P { a: x, b: 1 } if x >= 0 => { rt.trap(); 1 }, _ => 0 };
        }";
    let nested = expression.replace("x >= 0", "(if x >= 0 { true } else { false })");
    for base in [statement.as_str(), expression, &nested] {
        let dir = inputs(base, &base.replace("x >= 0", "x < 256"), base);
        reject_lock(&dir, VERIFY, "rt.trap");
    }
}

#[test]
fn compiled_pattern_guards_control_locked_assertions() {
    let base = STRUCT_GUARD.replace("rt.trap()", "assert(x >= 0)");
    let dir = inputs(&base, &base.replace("if x >= 0", "if false"), &base);
    invoke(&dir, VERIFY, 0);
    reject_lock(
        &dir,
        &[VERIFY, &["--lock-asserts"]].concat(),
        "locked assertion",
    );
}

#[test]
fn compiled_pattern_guards_lock_helpers_and_inputs() {
    let base = format!(
        "fn is_bad(n: i64) -> bool {{ ret n >= 0; }} {}",
        STRUCT_GUARD.replace("x >= 0", "is_bad(x)")
    );
    let dir = inputs(&base, &base.replace("n >= 0", "false"), &base);
    reject_lock(&dir, VERIFY, "locked function body");

    let base = format!(
        "{} impl P {{ fn is_bad(view self) -> bool {{ ret self.a >= 0; }} }}",
        STRUCT_GUARD.replace("x >= 0", "p.is_bad()")
    );
    let dir = inputs(&base, &base.replace("self.a >= 0", "false"), &base);
    reject_lock(&dir, VERIFY, "locked function body");

    let base = STRUCT_GUARD
        .replace("match p", "let limit: i64 = 0; match p")
        .replace("x >= 0", "x >= limit");
    let dir = inputs(
        &base,
        &base.replace("limit: i64 = 0", "limit: i64 = 1"),
        &base,
    );
    reject_lock(&dir, VERIFY, "rt.trap");
}

#[test]
fn compiled_pattern_guards_do_not_lock_unrelated_matches() {
    let base = "struct P { a: i64, b: i64 }
        fn guard(p: P) {
            match p { P { a: x, b: 1 } if x >= 0 => {} _ => {} }
            rt.trap();
        }";
    let dir = inputs(base, &base.replace("x >= 0", "false"), base);
    invoke(&dir, VERIFY, 0);
}

#[test]
fn compiled_pattern_guards_can_skip_a_later_trap() {
    for body in [
        "match p { P { a: x, b: 1 } if x < 0 => { ret 1; } _ => { rt.trap(); } }",
        "match p { P { a: x, b: 1 } if x < 0 => { ret 1; } _ => {} } rt.trap();",
    ] {
        let base =
            format!("struct P {{ a: i64, b: i64 }} fn guard(p: P) -> i64 {{ {body} ret 0; }}");
        let dir = inputs(&base, &base.replace("x < 0", "true"), &base);
        reject_lock(&dir, VERIFY, "rt.trap");
    }
}

#[test]
fn compiled_pattern_guards_protect_workspace_and_merge_outputs() {
    let base = STRUCT_GUARD;
    let dir = inputs(base, &base.replace("x >= 0", "false"), base);
    for args in [WS_VERIFY, MERGE, WS_MERGE] {
        reject_lock(&dir, args, "rt.trap");
    }
}

fn reject_helper(base: &str, a: &str, reason: &str) {
    let dir = inputs(base, a, base);
    for args in [VERIFY, WS_VERIFY] {
        invoke(&dir, args, 0);
        reject(&dir, args, reason);
    }
    for args in [MERGE, WS_MERGE] {
        reject(&dir, args, reason);
    }
}

#[test]
fn direct_generic_and_inherent_methods_are_locked() {
    let iface = "iface Check { fn ok(view self) -> bool; } impl Check for Sum";
    for (header, generic, call) in [
        (iface, "", "q.ok()"),
        (
            iface,
            "fn passes<T: Check>(view q: T) -> bool { ret q.ok(); }",
            "passes(q)",
        ),
        ("impl Sum", "", "q.ok()"),
    ] {
        let base = format!(
            "struct Sum {{ got: i64, want: i64 }}
            {header} {{ fn ok(view self) -> bool {{ ret self.got == self.want; }} }}
            {generic}
            fn test_sum() -> i64 {{
                let q = Sum {{ got: 2, want: 2 }};
                if {call} {{ ret 0; }} ret 1;
            }}"
        );
        reject_helper(
            &base,
            &base.replace("self.got == self.want", "true"),
            "locked test helper body",
        );
    }
}

#[test]
fn closures_and_function_items_reach_private_helpers() {
    for callback in ["helper", "|x: i64| helper(x)"] {
        let base = format!(
            "fn helper(x: i64) -> i64 {{ ret x; }}
            fn apply<F: Fn(i64) -> i64>(f: F) -> i64 {{ ret f(0); }}
            fn test_apply() -> i64 {{ ret apply({callback}); }}"
        );
        reject_helper(
            &base,
            &base.replace("ret x;", "ret 0;"),
            "locked test helper body",
        );
    }
}

#[test]
fn public_methods_without_result_equivalence_are_locked() {
    for header in [
        "impl Sum",
        "pub iface Check { fn ok(view self) -> bool; } impl Check for Sum",
    ] {
        let visibility = if header == "impl Sum" { "pub " } else { "" };
        let base = format!(
            "pub struct Sum {{ n: i64 }}
            {header} {{ {visibility}fn ok(view self) -> bool {{ ret self.n == 2; }} }}
            fn test_sum() -> i64 {{ let q = Sum {{ n: 2 }}; if q.ok() {{ ret 0; }} ret 1; }}"
        );
        reject_helper(
            &base,
            &base.replace("self.n == 2", "true"),
            "locked test helper body",
        );
    }
}

#[test]
fn partial_postconditions_do_not_exempt_private_helpers() {
    let base = "fn same(a: i64, b: i64) -> bool ens a == b ==> ret { ret a == b; }
        fn test_same() -> i64 { if same(1, 1) { ret 0; } ret 1; }";
    reject_helper(
        base,
        &base.replace("ret a == b;", "ret true;"),
        "locked test helper body",
    );
}

#[test]
fn implicit_drops_and_their_helpers_are_locked() {
    let base = "struct Item { value: i64 }
        fn inspect_item(n: i64) -> i64 { ret n; }
        drop Item(self) { let _ = inspect_item(self.value); }
        fn test_drop() -> i64 { let q = Item { value: 4 }; ret 0; }";
    reject_helper(
        base,
        &base.replace("let _ = inspect_item(self.value);", ""),
        "locked test drop body",
    );
    reject_helper(
        base,
        &base.replace("ret n;", "ret 0;"),
        "locked test helper body",
    );
}

#[test]
fn cross_crate_calls_reach_private_helpers_through_public_functions() {
    let dir = Scratch::new();
    for name in ["base", "a", "b"] {
        let root = dir.0.join(name);
        for member in ["geom", "app"] {
            let sub = root.join(member);
            fs::create_dir_all(&sub).unwrap();
            let deps = if member == "app" {
                "deps = [\"geom\"]"
            } else {
                ""
            };
            fs::write(sub.join("Word.toml"), format!("[package]\nname = \"{member}\"\nkind = \"lib\"\nentry = \"lib.word\"\n{deps}\n")).unwrap();
        }
        fs::write(
            root.join("Word.toml"),
            "[workspace]\nmembers = [\"geom\", \"app\"]\n",
        )
        .unwrap();
        let offset = if name == "a" { 3 } else { 2 };
        fs::write(
            root.join("geom/lib.word"),
            format!(
                "fn h2(x: i64) -> i64 {{ ret x +% {offset}; }}
            fn h1(x: i64) -> i64 {{ ret h2(x); }}
            pub fn pub_nocontract(x: i64) -> i64 {{ ret h1(x); }}"
            ),
        )
        .unwrap();
        fs::write(
            root.join("app/lib.word"),
            "use geom::pub_nocontract;
            fn test_hops() -> i64 { if pub_nocontract(1) == 3 { ret 0; } ret 1; }",
        )
        .unwrap();
    }
    invoke(&dir, WS_VERIFY, 0);
    for args in [WS_VERIFY, WS_MERGE] {
        let json = reject(&dir, args, "locked test helper body");
        assert!(
            json.contains(r#""fn": "h2""#) && json.contains("geom"),
            "{json}"
        );
    }
}

#[test]
fn merges_report_changed_and_removed_tests_and_respect_lock() {
    let base = "pub fn add(x: i64) -> i64 { ret x +% 1; }
fn test_add() -> i64 { if add(1) == 2 { ret 0; } ret 1; }";
    let broken = base.replace("x +% 1", "x +% 2");
    for a in [
        base.replace("if add(1) == 2 { ret 0; } ret 1;", "ret 0;"),
        base.lines().next().unwrap().to_owned(),
    ] {
        for (args, a_prefix, b_prefix) in [
            (MERGE, "agent_a:", "agent_b:"),
            (WS_MERGE, "agent_a:sample:", "agent_b:sample:"),
        ] {
            let dir = inputs(base, &a, &broken);
            let test_entry = format!("\"{a_prefix}test_add\"");
            let helper_entry = format!("\"{b_prefix}add\"");
            let field = format!(r#""test_changes": [{test_entry}, {helper_entry}]"#);
            let locked = reject(&dir, args, "test_add");
            assert!(
                locked.contains(&test_entry) && locked.contains(&helper_entry),
                "{locked}"
            );
            reject(
                &dir,
                &[args, &["--allow-contract-weakening"]].concat(),
                "test_add",
            );
            let removed = !a.contains("fn test_add");
            let json = invoke(&dir, args, i32::from(removed));
            assert!(json.contains(&field), "{json}");
            if !removed {
                assert!(json.contains("merged_and_proven"), "{json}");
            }
        }
    }
}

#[test]
fn conflicting_test_edits_are_reported_before_verification() {
    let base = "fn test_shared() -> i64 { ret 0; }";
    let dir = inputs(base, &base.replace('0', "1"), &base.replace('0', "2"));
    for args in [MERGE, WS_MERGE] {
        let json = invoke(&dir, args, 1);
        let tests = json
            .split_once(r#""test_changes": ["#)
            .unwrap()
            .1
            .split(']')
            .next()
            .unwrap();
        assert!(
            tests.contains("agent_a:")
                && tests.contains("agent_b:")
                && tests.matches("test_shared").count() == 2,
            "{json}"
        );
    }
}

#[test]
fn strengthened_struct_invariant_includes_diagnostic() {
    let base = "pub struct Span { lo: i64, hi: i64 }";
    let dir = inputs(base, &format!("{base} inv lo <= hi"), base);
    let json = invoke(&dir, MERGE, 1);
    let diagnostics = json.split_once(r#""diagnostics": ["#).unwrap().1;
    assert!(
        diagnostics.starts_with('{')
            && diagnostics.contains("E_SPEC_WEAKENED")
            && diagnostics.contains("strengthened struct"),
        "{json}"
    );
    assert!(!dir.0.join("out.word").exists());
}

#[test]
fn trap_guards_require_bidirectional_integer_implication() {
    let base = "fn guard(x: i64) { if x < 0 { rt.trap(); } }";
    for (cond, exit) in [
        ("x <= -1", 0),
        ("0 > x", 0),
        ("x < -1", 1),
        ("x <= 0", 1),
        ("false", 1),
    ] {
        let dir = inputs(base, &base.replace("x < 0", cond), base);
        for args in [VERIFY, WS_VERIFY, MERGE, WS_MERGE] {
            let json = invoke(&dir, args, exit);
            if exit != 0 {
                assert!(
                    json.contains("E_SPEC_WEAKENED") && json.contains("rt.trap"),
                    "{json}"
                );
            }
        }
    }
}

#[test]
fn trap_guards_do_not_use_shadowed_parameter_bounds() {
    for base in [
        "fn guard(x: u8, y: i64) { let x: i64 = y; if x >= 0 { rt.trap(); } }",
        "enum B { Val(i64) }
         fn guard(x: u8, b: B) { match b { .Val(x) => { if x >= 0 { rt.trap(); } } } }",
        "fn guard(x: u8, y: i64) { let (x, _) = (y, 2); if x >= 0 { rt.trap(); } }",
        "fn guard(x: u8, y: i64) { for x in 0..y { if x >= 0 { rt.trap(); } } }",
        "enum B { Val(i64), Empty }
         fn guard(x: u8, b: B) { if let .Val(x) = b { if x >= 0 { rt.trap(); } } }",
        "enum B { Val(i64), Empty }
         fn guard(x: u8, b: B) { while let .Val(x) = b { if x >= 0 { rt.trap(); } break; } }",
        "enum B { Val(i64) }
         fn guard(x: u8, b: B) { let x: i64 = match b { .Val(n) => n }; if x >= 0 { rt.trap(); } }",
        "enum B { Val(i64, i64) }
         fn guard(x: u8, b: B) { match b { .Val(_, x) => { if x >= 0 { rt.trap(); } } } }",
        "enum B { Val(i64), Empty }
         fn guard(x: u8, b: B) { let n = if let .Val(x) = b { if x >= 0 { rt.trap(); } 1 } else { 2 }; }",
        "fn guard(x: u8, y: i64) { let f = |x: i64| { if x >= 0 { rt.trap(); } x }; let v = f(y); }",
    ] {
        let dir = inputs(base, &base.replace("x >= 0", "x < 256"), base);
        for args in [VERIFY, WS_VERIFY, MERGE, WS_MERGE] {
            let json = invoke(&dir, args, 1);
            assert!(
                json.contains("E_SPEC_WEAKENED") && json.contains("rt.trap"),
                "{base}\n{args:?}\n{json}"
            );
        }
    }
}

#[test]
fn trap_guard_shadowing_ends_at_block_exit() {
    let base = "fn guard(x: i64, y: i64, b: bool) {
        if b { let x = y; if x >= 0 { rt.trap(); } }
        if x < 0 { rt.trap(); }
    }";
    let dir = inputs(base, &base.replace("x < 0", "x <= -1"), base);
    for args in [VERIFY, WS_VERIFY, MERGE, WS_MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn contracted_public_functions_and_unreachable_helpers_can_change() {
    let base = "pub fn identity(x: i64) -> i64 ens ret == x { ret x; }
        fn unused() -> i64 { ret 3; }
        fn test_identity() -> i64 { ret identity(0); }";
    let dir = inputs(
        base,
        &base
            .replace("ret x;", "let y = x; ret y;")
            .replace("ret 3;", "ret 4;"),
        base,
    );
    for args in [VERIFY, WS_VERIFY, MERGE, WS_MERGE] {
        invoke(&dir, &[args, &["--lock-tests"]].concat(), 0);
    }
}
