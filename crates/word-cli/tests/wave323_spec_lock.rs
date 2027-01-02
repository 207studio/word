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
const ALL: [&[&str]; 4] = [VERIFY, WS_VERIFY, MERGE, WS_MERGE];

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

fn rejected(dir: &Scratch, args: &[&str], reason: &str) -> String {
    let report = invoke(dir, args, 1);
    assert!(
        report.contains("E_SPEC_WEAKENED") && report.contains(reason),
        "{report}"
    );
    assert!(!dir.0.join("out.word").exists() && !dir.0.join("out").exists());
    report
}

fn fixture(old: &str, new: &str, app: Option<&str>) -> Scratch {
    package_fixture(old, new, app, "testkit")
}

fn package_fixture(old: &str, new: &str, app: Option<&str>, dep: &str) -> Scratch {
    workspace_fixture(old, new, app, dep, None)
}

fn workspace_fixture(
    old: &str,
    new: &str,
    app: Option<&str>,
    dep: &str,
    extra: Option<(&str, &str)>,
) -> Scratch {
    let dir = Scratch::new();
    for (name, source) in [("base", old), ("a", new), ("b", old)] {
        let root = dir.0.join(name);
        let package = |member: &str, code: &str, deps: &str| {
            let path = root.join(member);
            fs::create_dir_all(&path).unwrap();
            let name = if member.is_empty() { "sample" } else { member };
            fs::write(
                path.join("Word.toml"),
                format!(
                    "[package]\nname = \"{name}\"\nkind = \"lib\"\nentry = \"lib.word\"\n{deps}\n"
                ),
            )
            .unwrap();
            fs::write(path.join("lib.word"), code).unwrap();
        };
        if let Some(app) = app {
            package(dep, source, "");
            let mut deps = format!("\"{dep}\"");
            if let Some((name, code)) = extra {
                package(name, code, "");
                deps.push_str(&format!(", \"{name}\""));
            }
            package("app", app, &format!("deps = [{deps}]"));
            fs::write(
                root.join("Word.toml"),
                format!("[workspace]\nmembers = [{deps}, \"app\"]\n"),
            )
            .unwrap();
        } else {
            package("", source, "");
        }
    }
    dir
}

const TRAP_LIB: &str = "pub fn boom() { rt.trap(); }
    pub struct Guard { v: i64 } drop Guard(self) { boom(); }
    pub fn fail() -> i64 { boom(); ret 0; } pub struct Cfg { x: i64 = fail() }";

fn remove_guard(dep: &str, prefix: &str, name: &str, body: &str) -> Scratch {
    let guard = format!("if x == 0 {{ {body} }}");
    let app = format!("{prefix} pub fn {name}(x: i64) {{ {guard} }}");
    let dir = package_fixture(TRAP_LIB, TRAP_LIB, Some(&app), dep);
    fs::write(dir.0.join("a/app/lib.word"), app.replace(&guard, "")).unwrap();
    dir
}

#[test]
fn workspace_qualified_traps_survive_local_shadowing() {
    for prefix in ["", "fn boom() {}"] {
        for (name, body) in [
            ("f_qualified", "lib::boom();"),
            ("f_qdrop", "let g = lib::Guard { v: x };"),
        ] {
            let dir = remove_guard("lib", prefix, name, body);
            for args in [WS_VERIFY, WS_MERGE] {
                rejected(&dir, args, "rt.trap");
            }
        }
    }
    let dir = remove_guard("trap-lib", "", "f_ident", "trap_lib::boom();");
    for args in [WS_VERIFY, WS_MERGE] {
        rejected(&dir, args, "rt.trap");
    }
}

fn check_workspace_branch(lib: &str, app: &str, branch: &str, locked: bool) {
    let dir = package_fixture(lib, lib, Some(app), "lib");
    fs::rename(dir.0.join("a"), dir.0.join("cur")).unwrap();
    fs::write(dir.0.join("cur/app/lib.word"), app.replace(branch, "")).unwrap();
    for args in [
        &["ws", "verify", "cur", "--spec-lock=base"][..],
        &["ws", "parallel-merge", "base", "cur", "base", "-o", "out"],
    ] {
        if locked {
            rejected(&dir, args, "rt.trap");
        } else {
            invoke(&dir, args, 0);
        }
    }
}

#[test]
fn workspace_static_traps_respect_local_methods() {
    let lib = "pub struct S { v: i64 } impl S { pub fn static_boom() { rt.trap(); } }";
    let local = "struct S { v: i64 } impl S { fn static_boom() {} }";
    for (prefix, owner) in [
        ("", "lib::S"),
        ("use lib::S;", "S"),
        ("use lib::*;", "S"),
        (local, "lib::S"),
    ] {
        let branch = format!("if x == 0 {{ {owner}::static_boom(); }}");
        let app = format!("{prefix} pub fn f(x: i64) {{ {branch} }}");
        check_workspace_branch(lib, &app, &branch, true);
    }
    let branch = "if x == 0 { S::static_boom(); }";
    let app =
        format!("{local} fn other() {{ lib::S::static_boom(); }} pub fn f(x: i64) {{ {branch} }}");
    check_workspace_branch(lib, &app, branch, false);
}

#[test]
fn workspace_trapping_drops_reach_local_aggregates() {
    for (prefix, name, payload) in [
        ("", "LocalOpt", "lib::Guard"),
        ("use lib::Guard;", "LocalOpt", "Guard"),
        ("pub struct Wrapper { g: lib::Guard }", "Opt", "Wrapper"),
    ] {
        let branch = format!("if x == 0 {{ ret {name}::None; }}");
        let app = format!(
            "{prefix} pub enum {name} {{ Some({payload}), None }}
             pub fn f(x: i64, own o: {name}) -> {name} {{ {branch} ret o; }}"
        );
        check_workspace_branch(TRAP_LIB, &app, &branch, true);
    }
}

#[test]
fn workspace_trapping_defaults_require_an_omitted_field() {
    for (prefix, name, body) in [
        ("use lib::Cfg;", "f_default", "let c = Cfg {};"),
        ("use lib::*;", "f_wildcard", "let c = Cfg {};"),
        ("", "f_qdefault", "let c = lib::Cfg {};"),
    ] {
        let dir = remove_guard("lib", prefix, name, body);
        for args in [WS_VERIFY, WS_MERGE] {
            rejected(&dir, args, "rt.trap");
        }
    }
    let dir = remove_guard(
        "lib",
        "fn other() { let c = lib::Cfg {}; }",
        "f_explicit",
        "let c = lib::Cfg { x: x };",
    );
    for args in [WS_VERIFY, WS_MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn workspace_qualified_traps_do_not_lock_unrelated_local_items() {
    let prefix = "fn boom() {} struct Guard { v: i64 } struct Cfg { x: i64 = 1 }
        fn other() { lib::boom(); let g = lib::Guard { v: 1 }; let c = lib::Cfg {}; }";
    let dir = remove_guard(
        "lib",
        prefix,
        "f_local",
        "boom(); let g = Guard { v: x }; let c = Cfg {};",
    );
    for args in [WS_VERIFY, WS_MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn borrows_preserve_guard_inputs() {
    let scalar = "fn guard(x: i64) { if x < 0 { rt.trap(); } }";
    let record = "struct S { a: i64 } fn guard(s: S) { if s.a < 0 { rt.trap(); } }";
    let array = "fn guard(arr: [i64; 2]) { if arr[0] < 0 { rt.trap(); } }";
    for (base, edit) in [
        (scalar, "let inout z = x; z = 3;"),
        (
            "fn guard(x: u8) { if x == 0 { rt.trap(); } }",
            "let inout z = x; z = 3;",
        ),
        (record, "let inout z = s; z = S { a: 3 };"),
        (record, "let inout z = s.a; z = 3;"),
        (record, "let inout z = s; z.a = 3;"),
        (array, "let inout z = arr; z = [3, 3];"),
        (array, "let inout z = arr[0]; z = 3;"),
        (array, "let inout z = arr; z[0] = 3;"),
        (scalar, "let inout a = x; let inout b = a; b = 3;"),
        (scalar, "let inout z = x; z *%= 0;"),
        (scalar, "let inout z = x; z +%= 5;"),
        (scalar, "let inout z = x; z += 5;"),
        (
            "fn bump(inout v: i64) { v = 3; } fn guard(x: i64) { if x < 0 { rt.trap(); } }",
            "let inout z = x; bump(z);",
        ),
        (
            "struct S { a: i64 } impl S { fn bump(inout self) { self.a = 3; } }
          fn guard(s: S) { if s.a < 0 { rt.trap(); } }",
            "let inout z = s; z.bump();",
        ),
        (scalar, "if x < 0 { let inout z = x; z = 3; }"),
        (scalar, "while x < 0 { let inout z = x; z = 3; }"),
    ] {
        let changed = base.replace("{ if", &format!("{{ {edit} if"));
        let dir = fixture(base, &changed, None);
        rejected(&dir, VERIFY, "rt.trap");
    }
}

#[test]
fn writes_through_aliases_preserve_callers_and_alias_initializers() {
    let base = "fn guard(x: i64) { if x < 0 { rt.trap(); } }
        fn outer(x: i64) -> i64 { guard(x); ret x; }";
    let next = base.replace(
        "guard(x); ret x;",
        "let y = x; let inout z = x; z = 3; guard(x); ret y;",
    );
    let dir = fixture(base, &next, None);
    for args in ALL {
        rejected(&dir, args, "rt.trap");
    }
    let base = "struct P { a: i64, b: i64 }
        fn guard(p: P) { let inout z = p.a; z = 3; if p.a < 0 { rt.trap(); } }";
    rejected(
        &fixture(base, &base.replace("z = p.a", "z = p.b"), None),
        VERIFY,
        "rt.trap",
    );
    let base = "fn guard(x: i64) { let inout z = x; let view a = z; if a < 0 { rt.trap(); } }";
    rejected(
        &fixture(base, &base.replace("let view", "z = 3; let view"), None),
        VERIFY,
        "rt.trap",
    );
}

#[test]
fn unrelated_and_shadowed_aliases_are_not_locked() {
    let base = "fn guard(x: i64, unrelated: i64, b: bool) { if x < 0 { rt.trap(); } }";
    for edit in [
        "let inout tmp = unrelated; tmp = 1;",
        "let inout z = x; let z = unrelated; z = 1;",
        "if b { let x = unrelated; let inout z = x; z = 1; }",
        "if b { let inout z = x; } let inout z = unrelated; z = 1;",
    ] {
        let dir = fixture(base, &base.replace("{ if", &format!("{{ {edit} if")), None);
        invoke(&dir, VERIFY, 0);
    }
    let edit = "let inout z = x; if b { let z = unrelated; z = 1; } z = 3;";
    let dir = fixture(base, &base.replace("{ if", &format!("{{ {edit} if")), None);
    rejected(&dir, VERIFY, "rt.trap");
}

#[test]
fn workspace_traps_and_contracts_lock_imported_helpers_transitively() {
    let lib = "fn negative(x: i64) -> bool { ret x < 0; }
        pub fn is_bad(x: i64) -> bool { ret negative(x); }
        pub fn unused() -> bool { ret true; }";
    for body in [
        "fn guard(x: i64) { if is_bad(x) { rt.trap(); } }",
        "fn guard(x: i64) req is_bad(x) {}",
        "fn guard(x: i64) -> bool ens ret == is_bad(x) { ret is_bad(x); }",
        "struct Record { x: i64 } inv is_bad(x)",
    ] {
        let app = format!("use testkit::is_bad; {body}");
        for original in ["negative(x)", "x < 0"] {
            let dir = fixture(lib, &lib.replace(original, "false"), Some(&app));
            for args in [WS_VERIFY, WS_MERGE] {
                let report = rejected(&dir, args, "changed locked function body");
                assert!(report.contains("testkit"), "{report}");
            }
        }
    }
    let app = "use testkit::is_bad; fn guard(x: i64) { if is_bad(x) { rt.trap(); } }";
    let dir = fixture(lib, &lib.replace("ret true;", "ret false;"), Some(app));
    for args in [WS_VERIFY, WS_MERGE] {
        invoke(&dir, args, 0);
    }
}

#[test]
fn test_lock_covers_public_helpers_in_both_merge_modes() {
    let helper = "pub fn check(a: i64, b: i64) -> i64 { if a != b { ret 1; } ret 0; }";
    let test = "fn test_check() -> i64 { ret check(2, 2); }";
    let single = format!("{helper} {test}");
    let app = format!("use testkit::check; {test}");
    for (base, app, commands) in [
        (single.as_str(), None, ALL.as_slice()),
        (helper, Some(app.as_str()), &[WS_VERIFY, WS_MERGE][..]),
    ] {
        let dir = fixture(base, &base.replace("if a != b { ret 1; } ", ""), app);
        for &args in commands {
            let report = rejected(
                &dir,
                &[args, &["--lock-tests"]].concat(),
                "locked test helper body",
            );
            if args == MERGE || args == WS_MERGE {
                let owner = if app.is_some() {
                    "testkit:"
                } else if args == WS_MERGE {
                    "sample:"
                } else {
                    ""
                };
                assert!(
                    report.contains(&format!(r#""contract_breaks": ["agent_a:{owner}check"]"#)),
                    "{report}"
                );
                assert!(
                    report.contains(&format!(r#""test_changes": ["agent_a:{owner}check"]"#)),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn deterministic_results_exempt_only_pure_helpers() {
    let base = "fn parse(x: i64) -> i64 ens ret == 3 { ret 3; }
        pub fn identity(x: i64) -> i64 ens ret == x { ret x; }
        fn test_value() -> i64 { ret identity(parse(0)); }";
    let dir = fixture(
        base,
        &base
            .replace("ret 3;", "ret 1 + 2;")
            .replace("ret x;", "let y = x; ret y;"),
        None,
    );
    for args in ALL {
        invoke(&dir, &[args, &["--lock-tests"]].concat(), 0);
    }
    for signature in [
        "pub fn f(inout x: i64) -> i64 ens ret == 3",
        "pub fn f(x: i64) -> i64 eff { io } ens ret == 3",
        "pub fn f(x: i64) -> i64",
    ] {
        let base =
            format!("{signature} {{ ret 3; }} fn test_f() -> i64 {{ let a = 1; ret f(a); }}");
        let dir = fixture(&base, &base.replace("ret 3;", "ret 1 + 2;"), None);
        rejected(
            &dir,
            &[VERIFY, &["--lock-tests"]].concat(),
            "locked test helper body",
        );
    }
}

#[test]
fn integer_negation_is_bidirectional_and_excludes_floats() {
    for (op, complement) in [
        ("<", ">="),
        ("<=", ">"),
        (">", "<="),
        (">=", "<"),
        ("==", "!="),
        ("!=", "=="),
    ] {
        let base = format!("fn guard(x: i64, y: i64) {{ if x {op} y {{ rt.trap(); }} }}");
        let next = base.replace(&format!("x {op} y"), &format!("!(x {complement} y)"));
        for (old, new) in [(&base, &next), (&next, &base)] {
            invoke(&fixture(old, new, None), VERIFY, 0);
        }
        let dir = fixture(
            &base.replace("i64", "f64"),
            &next.replace("i64", "f64"),
            None,
        );
        if matches!(op, "==" | "!=") {
            invoke(&dir, VERIFY, 0);
            let rev = fixture(
                &next.replace("i64", "f64"),
                &base.replace("i64", "f64"),
                None,
            );
            invoke(&rev, VERIFY, 0);
        } else {
            rejected(&dir, VERIFY, "rt.trap");
        }
    }
}

#[test]
fn local_negative_literals_and_match_guards_normalize() {
    for (base, guard, equivalent) in [
        (
            "fn guard(y: i64) { let x = y; if x < 0 { rt.trap(); } }",
            "x < 0",
            "0 > x",
        ),
        (
            "fn guard(y: i64) { let x = y; if x <= -1 { rt.trap(); } }",
            "x <= -1",
            "-1 >= x",
        ),
        (
            "fn guard(y: i64) { let x: i64 = y; if x < 0 { rt.trap(); } }",
            "x < 0",
            "!(x >= 0)",
        ),
        (
            "fn guard(x: i64) { match x { 0..10 if x >= 0 => { rt.trap(); } _ => {} } }",
            "x >= 0",
            "0 <= x",
        ),
        (
            "fn guard(x: i64) { match x { 0..10 if x >= 0 => { rt.trap(); } _ => {} } }",
            "x >= 0",
            "!(x < 0)",
        ),
    ] {
        let dir = fixture(base, &base.replace(guard, equivalent), None);
        invoke(&dir, VERIFY, 0);
    }
}

#[test]
fn workspace_guards_lock_method_default_and_drop_dependencies() {
    for (lib, app, before, after, reason) in [
        (
            "pub struct Point { x: i64 } impl Point { pub fn bad(view self) -> bool { ret self.x < 0; } }",
            "use testkit::Point; fn guard(p: Point) { if p.bad() { rt.trap(); } }",
            "self.x < 0", "false", "changed locked function body",
        ),
        (
            "pub fn bad() -> bool { ret true; } pub struct Config { flag: bool = bad() }",
            "use testkit::Config; fn guard() { let c = Config {}; if c.flag { rt.trap(); } }",
            "ret true;", "ret false;", "changed locked function body",
        ),
        (
            "struct Item { x: i64 } drop Item(self) { let y = self.x; }
             pub fn bad(x: i64) -> bool { let item = Item { x: x }; ret item.x < 0; }",
            "use testkit::bad; fn guard(x: i64) { if bad(x) { rt.trap(); } }",
            "let y = self.x;", "let y = 0;", "changed locked drop body",
        ),
        (
            "pub const LIMIT: i64 = 0;",
            "use testkit::LIMIT; fn guard(x: i64) { if x < LIMIT { rt.trap(); } }",
            "i64 = 0", "i64 = 1", "changed constant definition",
        ),
    ] {
        let dir = fixture(lib, &lib.replace(before, after), Some(app));
        for args in [WS_VERIFY, WS_MERGE] {
            rejected(&dir, args, reason);
        }
    }
}

#[test]
fn workspace_alias_writes_before_imported_traps_are_locked() {
    let lib = "pub fn guard(x: i64) { if x < 0 { rt.trap(); } }";
    let app = "use testkit::guard; fn outer(x: i64) { guard(x); }";
    let dir = fixture(lib, lib, Some(app));
    fs::write(
        dir.0.join("a/app/lib.word"),
        app.replace("guard(x);", "let inout z = x; z = 3; guard(x);"),
    )
    .unwrap();
    for args in [WS_VERIFY, WS_MERGE] {
        rejected(&dir, args, "rt.trap");
    }
}

#[test]
fn simultaneous_workspace_edits_use_the_original_guard_graph() {
    let lib = "pub fn bad(x: i64) -> bool { ret x < 0; }";
    let app = "use testkit::bad; fn outer(x: i64) { if bad(x) { rt.trap(); } }";
    let dir = fixture(lib, &lib.replace("x < 0", "false"), Some(app));
    fs::write(dir.0.join("b/app/lib.word"), app.replace("bad(x)", "false")).unwrap();
    let report = rejected(&dir, WS_MERGE, "changed locked function body");
    assert!(
        report.contains("agent_a:testkit:bad") && report.contains("agent_b:app:outer"),
        "{report}"
    );
}

#[test]
fn specialized_static_traps_include_every_impl() {
    let lib = "pub struct GS<T> { v: T }
        impl GS<i64> { pub fn static_boom() { rt.trap(); } }
        impl GS<u64> { pub fn static_boom() {} }";
    let branch = "if x == 0 { GS::<i64>::static_boom(); }";
    let old = format!("{lib} pub fn f(x: i64) {{ {branch} }}");
    let dir = fixture(&old, &old.replace(branch, ""), None);
    rejected(&dir, VERIFY, "rt.trap");
    let branch = "if x == 0 { lib::GS::<i64>::static_boom(); }";
    let app = format!("pub fn f(x: i64) {{ {branch} }}");
    check_workspace_branch(lib, &app, branch, true);
}

#[test]
fn trapping_aliases_survive_type_expansion() {
    let lib = format!(
        "{TRAP_LIB}
        pub type InnerGuard = Guard;
        pub type GuardAlias = InnerGuard;
        pub type CfgAlias = Cfg;
        pub struct S {{ v: i64 }}
        impl S {{ pub fn static_boom() {{ rt.trap(); }} }}
        pub type SAlias = S;"
    );
    let branch = "if x == 0 { let c = lib::CfgAlias {}; }";
    check_workspace_branch(
        &lib,
        &format!("pub fn f(x: i64) {{ {branch} }}"),
        branch,
        true,
    );
    for (import, template, branch) in [
        ("GuardAlias", "pub enum LocalOpt { Some(@GuardAlias), None } pub fn f(x: i64, own o: LocalOpt) -> LocalOpt { # ret o; }", "if x == 0 { ret LocalOpt::None; }"),
        ("GuardAlias", "pub fn f(x: i64, own g: @GuardAlias, own h: @GuardAlias) -> @GuardAlias { # ret h; }", "if x == 0 { ret g; }"),
        ("SAlias", "pub fn f(x: i64) { # }", "if x == 0 { @SAlias::static_boom(); }"),
    ] {
        let source = template.replace('#', branch);
        check_workspace_branch(&lib, &source.replace('@', "lib::"), &branch.replace('@', "lib::"), true);
        let local = source.replace('@', "");
        let branch = branch.replace('@', "");
        check_workspace_branch(&lib, &format!("use lib::{import}; {local}"), &branch, true);
        let old = format!("{lib} {local}");
        let dir = fixture(&old, &old.replace(&branch, ""), None);
        rejected(&dir, VERIFY, "rt.trap");
    }
}

#[test]
fn compound_aliases_propagate_trapping_drops() {
    let lib = format!(
        "{TRAP_LIB}
        pub struct Boxed<T> {{ value: T }}
        pub enum Opt<T> {{ Some(T), None }}
        pub struct Safe {{ v: i64 }}
        pub type GuardBox = Boxed<Guard>;
        pub type GuardOpt = Opt<Guard>;
        pub type OuterBox = Boxed<Boxed<Guard>>;
        pub type GuardArr = [Guard; 2];
        pub type GuardPair = (Guard, i64);
        pub type SafeBox = Boxed<Safe>;"
    );
    let branch = "if x == 0 { ret LocalOpt::None; }";
    for alias in [
        "GuardBox",
        "GuardOpt",
        "OuterBox",
        "GuardArr",
        "GuardPair",
        "SafeBox",
    ] {
        for (prefix, ty) in [
            (String::new(), format!("lib::{alias}")),
            (format!("use lib::{alias};"), alias.to_owned()),
        ] {
            let app = format!(
                "{prefix} pub enum LocalOpt {{ Some({ty}), None }}
                pub fn f(x: i64, own o: LocalOpt) -> LocalOpt {{ {branch} ret o; }}"
            );
            check_workspace_branch(&lib, &app, branch, alias != "SafeBox");
        }
    }
    let branch = "if x == 0 { ret g; }";
    for (prefix, ty, suffix) in [
        ("", "lib::GuardBox", ""),
        (
            "pub struct Boxed<T> { value: T }",
            "LocalBox",
            "type LocalBox = Boxed<lib::Guard>;",
        ),
    ] {
        let app = format!(
            "{prefix} pub fn f(x: i64, own g: {ty}, own h: {ty}) -> {ty} {{ {branch} ret h; }} {suffix}"
        );
        check_workspace_branch(&lib, &app, branch, true);
    }
}

#[test]
fn explicit_imports_disambiguate_foreign_traps() {
    let lib1 = format!(
        "{TRAP_LIB} pub struct S {{ v: i64 }} impl S {{ pub fn static_boom() {{ rt.trap(); }} }}"
    );
    let lib2 =
        "pub struct Guard { v: i64 } pub struct S { v: i64 } impl S { pub fn static_boom() {} }";
    for wildcard in ["", "use lib1::*;"] {
        for (prefix, trap, safe, tail) in [
            (
                "use lib2::S;",
                "lib1::S::static_boom();",
                "if x == 0 { S::static_boom(); }",
                ")",
            ),
            (
                "use lib2::Guard; pub enum SafeOpt { Some(Guard), None }",
                "let g = lib1::Guard { v: 1 };",
                "if x == 0 { ret SafeOpt::None; }",
                ", own o: SafeOpt) -> SafeOpt",
            ),
        ] {
            let ret = if tail == ")" { "" } else { "ret o;" };
            let app = format!("{wildcard} {prefix} fn other() {{ {trap} }} pub fn f(x: i64{tail} {{ {safe} {ret} }}");
            for (branch, locked) in [(safe, false), (trap, true)] {
                let dir = workspace_fixture(&lib1, &lib1, Some(&app), "lib1", Some(("lib2", lib2)));
                fs::write(dir.0.join("a/app/lib.word"), app.replace(branch, "")).unwrap();
                for args in [WS_VERIFY, WS_MERGE] {
                    if locked {
                        rejected(&dir, args, "rt.trap");
                    } else {
                        invoke(&dir, args, 0);
                    }
                }
            }
        }
    }
}
