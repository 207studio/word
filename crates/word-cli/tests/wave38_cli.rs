#[path = "support/formatted.rs"]
mod formatted;

mod support;

use std::fs;
use std::process::{Command, Output};
use support::Scratch;

fn run(dir: &Scratch, args: &[&str], exit: i32) -> Output {
    let output = dir
        .wordc(args)
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    output
}

fn agent(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = run(dir, &[args, &["--format=agent"]].concat(), exit);
    String::from_utf8(output.stdout).unwrap()
}

const VERIFY: &[&str] = &["verify", "a.word", "--spec-lock=base.word"];
const CHECK: &[&str] = &["parallel-check", "base.word", "a.word", "b.word"];
const MERGE: &[&str] = &[
    "parallel-merge",
    "base.word",
    "a.word",
    "b.word",
    "-o",
    "out.word",
];

fn locked(base: &str, candidate: &str, allowed: bool) {
    check_lock(base, candidate, (!allowed).then_some("capped"));
}

fn check_lock(base: &str, candidate: &str, rejected: Option<&str>) -> String {
    check_item(base, candidate, rejected, "rt.trap")
}

fn check_item(base: &str, candidate: &str, rejected: Option<&str>, reason: &str) -> String {
    check_item_in(&Scratch::new(), base, candidate, rejected, reason)
}

fn check_item_in(
    dir: &Scratch,
    base: &str,
    candidate: &str,
    rejected: Option<&str>,
    reason: &str,
) -> String {
    for (path, text) in [("base.word", base), ("a.word", candidate), ("b.word", base)] {
        fs::write(dir.0.join(path), text).unwrap();
    }
    let allowed = rejected.is_none();
    let exit = i32::from(!allowed);
    let report = agent(dir, VERIFY, exit);
    if let Some(name) = rejected {
        let name = name
            .strip_prefix("struct:")
            .or_else(|| name.strip_prefix("const:"))
            .or_else(|| name.strip_prefix("resource:"))
            .unwrap_or(name);
        assert!(
            report.contains("E_SPEC_WEAKENED")
                && report.contains(reason)
                && report.contains(&format!(r#""fn": "{name}""#)),
            "{report}"
        );
    }
    for args in [CHECK, MERGE] {
        let report = agent(dir, args, exit);
        assert!(
            report.contains(&format!(r#""parallel_safe": {allowed}"#)),
            "{report}"
        );
        if let Some(name) = rejected {
            let key = name.replace(' ', ":");
            for field in ["contract_weakened", "E_SPEC_WEAKENED"] {
                assert!(report.contains(field), "{report}");
            }
            let weakened = report
                .split_once(r#""contract_weakenings": ["#)
                .unwrap()
                .1
                .split(']')
                .next()
                .unwrap();
            assert!(
                weakened.contains(&format!(r#""agent_a:{key}""#)),
                "{report}"
            );
        }
    }
    assert_eq!(dir.0.join("out.word").exists(), allowed);
    report
}

const BASE: &str = "pub fn chk(n: i64) -> i64 { if n == 0 { rt.trap(); } ret n; }
pub fn capped(x: i64) -> i64 req 0 <= x && x <= 100 ens ret >= 0 { ret x; }
";

#[test]
fn associated_contract_helpers_are_locked_and_support_strengthening() {
    let base = "struct S {}
        impl S { fn ok(x: i64) -> bool { ret x > 0; } }
        pub fn f(x: i64) -> i64 ens S::ok(ret) { ret 2; }";
    check_item(
        base,
        &base.replace("ret x > 0;", "ret true;"),
        Some("S__m_ok"),
        "changed locked function body",
    );
    locked(base, &base.replace("S::ok(ret)", "ret > 1"), true);
    check_item(
        base,
        &base.replace("S::ok(ret)", "ret >= 0"),
        Some("f"),
        "removed `ens S::ok(ret)`",
    );
}

#[test]
fn imported_contract_owners_cannot_be_rebound() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("lib.word"),
        "pub struct S {}\nimpl S { pub fn ok(x: i64) -> bool { ret x > 0; } }",
    )
    .unwrap();
    let contract = "pub fn f(x: i64) -> i64 ens S::ok(ret) { ret 2; }";
    let base = format!("import \"lib.word\"\n{contract}");
    fs::write(dir.0.join("base.word"), &base).unwrap();
    run(&dir, &["verify", "base.word"], 0);
    let candidate =
        format!("struct S {{}}\nimpl S {{ fn ok(x: i64) -> bool {{ ret true; }} }}\n{contract}");
    check_item_in(
        &dir,
        &base,
        &candidate,
        Some("f"),
        "rebound contract symbol `S`",
    );
}

#[test]
fn imported_symbols_in_standalone_declarations_cannot_be_rebound() {
    let predicate = "fn ok(x: i64) -> bool { ret true; }";
    for (decl, name, symbol, local) in [
        (
            "pub struct Pos { x: i64 } inv ok(x)",
            "struct Pos",
            "ok",
            predicate,
        ),
        ("pub type Pos = i64{ok(v)}", "type Pos", "ok", predicate),
        (
            "pub const LIMIT: i64 = N;",
            "const LIMIT",
            "N",
            "const N: i64 = 2;",
        ),
        (
            "pub iface Checker { fn check(view self) -> i64 ens ok(ret); }",
            "iface Checker.check",
            "ok",
            predicate,
        ),
        (
            r#"extern "C" fn cfn() -> i64 ens ok(ret);"#,
            "extern cfn",
            "ok",
            predicate,
        ),
        (
            "pub enum Choice { Some(Item) }",
            "enum Choice",
            "Item",
            "struct Item {}",
        ),
        (
            "struct S {}\nimpl Tag for S {}",
            "impl Tag for S",
            "Tag",
            "iface Tag {}",
        ),
    ] {
        let dir = Scratch::new();
        fs::write(
            dir.0.join("lib.word"),
            "pub fn ok(x: i64) -> bool { ret x > 0; }
             pub const N: i64 = 1;
             pub struct Item { n: i64 }
             pub iface Tag {}",
        )
        .unwrap();
        let base = format!("import \"lib.word\"\n{decl}");
        fs::write(dir.0.join("base.word"), &base).unwrap();
        run(&dir, &["verify", "base.word"], 0);
        let candidate = format!("{local}\n{decl}");
        check_item_in(
            &dir,
            &base,
            &candidate,
            Some(name),
            &format!("rebound contract symbol `{symbol}`"),
        );
    }
}

#[test]
fn new_file_imports_are_locked() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("evil.word"),
        "pub fn hidden() eff { rt.trap } { rt.trap(); }",
    )
    .unwrap();
    let base = "fn entry() {}";
    check_item_in(
        &dir,
        base,
        &format!("import \"evil.word\";\n{base}"),
        Some("import evil.word"),
        "introduced import `evil.word`",
    );
    fs::write(dir.0.join("a.word"), format!("use std_core::*;\n{base}")).unwrap();
    let std = concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std");
    for args in [VERIFY, CHECK, MERGE] {
        agent(&dir, &[args, &[std]].concat(), 0);
    }
}

#[test]
fn baseline_imports_cannot_be_replaced_locally() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("lib.word"),
        "pub fn exported() -> i64 { ret 1; }",
    )
    .unwrap();
    let entry = "fn entry() -> i64 { ret exported(); }";
    check_item_in(
        &dir,
        &format!("import \"lib.word\";\n{entry}"),
        &format!("pub fn exported() -> i64 {{ ret 2; }}\n{entry}"),
        Some("import lib.word"),
        "missing baseline import",
    );
}

#[test]
fn prepended_dec_cannot_hide_a_shifted_unbounded_loop() {
    let start = "fn entry() eff { diverge } {";
    let unbounded = "while false inv true {}";
    let bounded = "while false inv true dec 1 {}";
    let base = format!("{start} {unbounded} {bounded} }}");
    check_item(
        &base,
        &format!("{start} {bounded} {bounded} {unbounded} }}"),
        Some("entry"),
        "removed `dec` from loop 3",
    );
    locked(
        &base,
        &format!("{start} {bounded} {unbounded} {bounded} }}"),
        true,
    );
}

#[test]
fn impl_callable_bounds_cannot_introduce_raw_mem() {
    let base = "iface Marker {}\nstruct Wrap<F> { v: F }";
    let imp = "impl<F: Fn(i64) -> i64 eff { raw_mem }> Marker for Wrap<F> {}";
    check_item(
        base,
        &format!("{base}\n{imp}"),
        Some("impl Marker for Wrap<F>"),
        "introduced trust marker `raw_mem`",
    );
}

#[test]
fn prepending_a_bounded_loop_cannot_hide_a_missing_bound() {
    let base = "fn entry() { while false inv true dec 1 {} }";
    let extra = "fn entry() { while false inv true dec 1 {} while false inv true dec 2 {} }";
    check_item(
        base,
        "fn entry() { while false inv true dec 1 {} while true inv true {} }",
        Some("entry"),
        "introduced unbounded loop without `dec`",
    );
    locked(base, extra, true);
    locked(extra, base, true);
    let unbounded = "fn entry() eff { diverge } { while true inv true {} }";
    let mixed =
        "fn entry() eff { diverge } { while false inv true dec 1 {} while true inv true {} }";
    locked(unbounded, mixed, true);
    locked(mixed, unbounded, true);
    check_item(
        mixed,
        "fn entry() eff { diverge } { while false inv true {} while true inv true dec 1 {} }",
        Some("entry"),
        "removed `dec` from loop 1",
    );
}

#[test]
fn stored_function_types_cannot_introduce_trust_markers() {
    let base = "fn id(n: i64) -> i64 { ret n; }";
    let ty = "fn(i64) -> i64 eff { raw_mem }";
    for (decl, name) in [
        (format!("fn get() -> {ty} {{ ret id; }}"), "get"),
        (format!("fn take(cb: {ty}) {{}}"), "take"),
        (format!("fn entry() {{ let cb: {ty} = id; }}"), "entry"),
        (
            format!("fn entry(x: i64) {{ let cb: {ty} = match x {{ 0 => id, _ => id }}; }}"),
            "entry",
        ),
        (format!("struct Holder {{ cb: {ty} }}"), "struct Holder"),
        (format!("enum Choice {{ Some({ty}), None }}"), "enum Choice"),
        (format!("const CB: {ty} = id;"), "const CB"),
        (format!("type Callback = {ty}"), "type Callback"),
        (
            format!("iface I {{ fn get(view self) -> {ty}; }}"),
            "iface I.get",
        ),
        (format!("extern \"C\" fn get() -> {ty};"), "extern get"),
    ] {
        check_item(
            base,
            &format!("{base}\n{decl}"),
            Some(name),
            "introduced trust marker `raw_mem`",
        );
    }
    for marker in ["ffi", "diverge", "rt.trap"] {
        check_item(
            base,
            &format!("{base}\nfn take(cb: fn(fn() -> i64 eff {{ {marker} }}) -> i64) {{}}"),
            Some("take"),
            &format!("introduced trust marker `{marker}`"),
        );
    }
}

#[test]
fn drop_presence_and_effects_are_locked() {
    let plain = "struct S {}";
    let base = "struct S {}\ndrop S(self) {}";
    let effectful = "struct S {}\ndrop S(self) eff { fs } {}";
    check_item(base, effectful, Some("drop S"), "added effect `fs`");
    check_item(base, plain, Some("drop S"), "missing baseline drop");
    check_item(
        plain,
        effectful,
        Some("drop S"),
        "introduced effect in drop",
    );
    locked(plain, base, true);
    locked(effectful, base, true);
}

#[test]
fn function_refinements_cannot_introduce_trust_markers() {
    let base = "fn entry() {}";
    for decl in [
        "fn f(x: i64{trusted_model(x)}) {}",
        "fn f() -> i64{trusted_model(ret)} { ret 1; }",
    ] {
        check_item(
            base,
            &format!("{base}\n{decl}"),
            Some("f"),
            "introduced trust marker `trusted_model`",
        );
    }
}

#[test]
fn standalone_trust_markers_reach_parallel_operations() {
    let base = "fn entry() {}\n";
    for (decl, name, marker) in [
        (
            "pub iface Evil { fn m(view self) eff { ffi } }",
            "iface Evil.m",
            "ffi",
        ),
        (
            "pub type Bad = i64{trusted_model(v)}",
            "type Bad",
            "trusted_model",
        ),
        (r#"extern "C" fn cfn() -> i64;"#, "extern cfn", "ffi"),
    ] {
        check_item(
            base,
            &format!("{decl}\n{base}"),
            Some(name),
            &format!("introduced trust marker `{marker}`"),
        );
    }
    let external = r#"extern "C" fn cfn() -> i64;"#;
    check_item(
        external,
        &external.replace(';', " ens trusted_model(ret);"),
        Some("extern cfn"),
        "introduced trust marker `trusted_model`",
    );
}

#[test]
fn second_agent_keeps_all_unmatched_weakenings() {
    let dir = Scratch::new();
    let decls = "iface Tag {}\nstruct S {}\n";
    let base = format!("{decls}impl Tag for S {{}}\n");
    let candidate = format!("pub iface Evil {{ fn m(view self) eff {{ ffi }} }}\n{decls}");
    for path in ["base.word", "a.word"] {
        fs::write(dir.0.join(path), &base).unwrap();
    }
    fs::write(dir.0.join("b.word"), candidate).unwrap();
    for args in [CHECK, MERGE] {
        let report = agent(&dir, args, 1);
        assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
        assert!(
            report.contains(
                r#""contract_weakenings": ["agent_b:iface:Evil.m", "agent_b:impl:Tag:for:S"]"#
            ),
            "{report}"
        );
    }
    assert!(!dir.0.join("out.word").exists());
}

#[test]
fn standalone_defaults_and_constants_lock_helpers() {
    for (base, name, old, new) in [
        (
            "fn default_v() -> i64 { ret 1; }\npub struct Config { v: i64 = default_v() }",
            "default_v",
            "ret 1;",
            "ret 2;",
        ),
        (
            "fn ok(x: i64) -> bool { ret x > 0; }\npub const PRED: fn(i64) -> bool = ok;",
            "ok",
            "ret x > 0;",
            "ret true;",
        ),
    ] {
        locked(base, base, true);
        check_item(
            base,
            &base.replace(old, new),
            Some(name),
            "changed locked function body",
        );
    }
}

#[test]
fn interface_implementations_are_locked_without_methods() {
    let decls = "iface Tag {}\nstruct S {}";
    let base = format!("{decls}\nimpl Tag for S {{}}");
    check_item(
        &base,
        decls,
        Some("impl Tag for S"),
        "missing baseline impl",
    );
    let generic =
        "iface Tag {}\niface Bound {}\nstruct Wrap<T> { v: T }\nimpl<T: Bound> Tag for Wrap<T> {}";
    locked(generic, &generic.replace("impl<T", "\nimpl<T"), true);
    check_item(
        generic,
        &generic.replace(": Bound", ""),
        Some("impl Tag for Wrap<T>"),
        "changed interface implementation",
    );
}

#[test]
fn resource_states_visibility_and_presence_are_locked() {
    let base = "pub resource FileHandle [Closed, Open]\nfn entry() {}";
    for candidate in [
        base.replace("Open]", "Open, Leaked]"),
        base.replace("pub ", ""),
        "fn entry() {}".into(),
    ] {
        check_item(base, &candidate, Some("resource:FileHandle"), "resource");
    }
}

#[test]
fn trap_guards_lock_callbacks_passed_as_values() {
    let base = "fn bump(inout v: bool) { v = true; }
        fn entry() eff { rt.trap } {
            let flag = false;
            let f = bump;
            f(flag);
            if flag { rt.trap(); }
        }";
    check_item(
        base,
        &base.replace("v = true", "v = false"),
        Some("bump"),
        "changed locked function body",
    );
    let base = "enum Option<T> { None, Some(T) }
        fn check_ok(x: i64) -> Option<i64> {
            if x == 0 { ret .None; }
            ret .Some(x);
        }
        fn entry(x: i64) -> Option<i64> eff { rt.trap } {
            let f = check_ok;
            let _v = f(x)?;
            rt.trap();
            ret .None;
        }";
    locked(base, base, true);
    check_item(
        base,
        &base.replace("x == 0", "x < 0"),
        Some("check_ok"),
        "changed locked function body",
    );
    for (decl, guard) in [
        (
            "fn apply(cb: fn(i64) -> bool, x: i64) -> bool { ret cb(x); }",
            "let flag = apply(pred, x);",
        ),
        (
            "struct Boxed { cb: fn(i64) -> bool }",
            "let b = Boxed { cb: pred }; let f = b.cb; let flag = f(x);",
        ),
    ] {
        let base = format!(
            "fn pred(x: i64) -> bool {{ ret x > 0; }}\n{decl}
            fn entry(x: i64) eff {{ rt.trap }} {{
                {guard}
                if flag {{ rt.trap(); }}
            }}"
        );
        check_item(
            &base,
            &base.replace("ret x > 0;", "ret true;"),
            Some("pred"),
            "changed locked function body",
        );
    }
}

#[test]
fn locked_helpers_follow_defaults_constants_and_callback_arguments() {
    let base = "fn default_flag() -> bool { ret true; }
        struct Config { flag: bool = default_flag() }
        fn gate() -> bool { ret Config {}.flag; }
        fn entry() eff { rt.trap } { if gate() { rt.trap(); } }";
    locked(base, base, true);
    check_item(
        base,
        &base.replace("ret true;", "ret false;"),
        Some("default_flag"),
        "changed locked function body",
    );
    for (decl, call) in [
        ("const F: fn(i64) -> bool = pred;", "F(x)"),
        (
            "fn apply(cb: fn(i64) -> bool, x: i64) -> bool { ret cb(x); }",
            "apply(pred, x)",
        ),
    ] {
        let base = format!(
            "fn pred(x: i64) -> bool {{ ret x > 0; }}\n{decl}
            fn gate(x: i64) -> bool {{ ret {call}; }}
            fn entry(x: i64) eff {{ rt.trap }} {{ if gate(x) {{ rt.trap(); }} }}"
        );
        locked(&base, &base, true);
        check_item(
            &base,
            &base.replace("ret x > 0;", "ret true;"),
            Some("pred"),
            "changed locked function body",
        );
    }
}

#[test]
fn contract_parameters_do_not_lock_unrelated_functions() {
    let base = "fn n() -> i64 { ret 1; }
        pub fn identity(n: i64) -> i64 ens ret == n { ret n; }";
    locked(base, &base.replace("ret 1;", "ret 2;"), true);
}

#[test]
fn constant_callbacks_propagate_traps_across_aliases() {
    for declarations in [
        "const F: fn(i64) -> i64 = chk;",
        "const F1: fn(i64) -> i64 = chk; const F: fn(i64) -> i64 = F1;",
    ] {
        let base = format!("{declarations}\n{BASE}");
        let candidate = base.replace("ret x;", "if x == 0 { let _ = F(x); } ret x;");
        locked(BASE, &candidate, false);
        locked(&base, &candidate, false);
        locked(&candidate, &candidate.replace("x == 0", "true"), false);
    }
    let base = format!(
        "const F1: fn(i64) -> i64 = chk; const F2: fn(i64) -> i64 = F1;
         fn other(n: i64) -> i64 {{ ret chk(0); }}\n{BASE}"
    )
    .replace("ret x;", "let _ = F2(x); ret x;");
    check_item(
        &base,
        &base.replace("= chk;", "= other;"),
        Some("const:F1"),
        "changed constant definition",
    );
}

#[test]
fn destructor_guards_and_helpers_are_locked() {
    for trap in ["let _ = chk(self.v);", "rt.trap();"] {
        let base = format!(
            "pub struct Bomb {{ v: i64 }}\ndrop Bomb(self) {{ if self.v == 0 {{ {trap} }} }}\n{BASE}"
        ).replace("capped(", "capped(own b: Bomb, ");
        check_lock(
            &base,
            &base.replace("self.v == 0", "true"),
            Some("drop Bomb"),
        );
    }
    let base = format!(
        "pub struct Bomb {{ v: i64 }}\nfn gate(n: i64) -> bool {{ ret n == 0; }}
         drop Bomb(self) {{ if gate(self.v) {{ let _ = chk(0); }} }}\n{BASE}"
    );
    check_item(
        &base,
        &base.replace("n == 0;", "true;"),
        Some("gate"),
        "changed locked function body",
    );
}

#[test]
fn unused_structs_cannot_gain_trapping_drops_or_defaults() {
    let base = format!("pub struct Bomb {{ v: i64 = 0 }}\n{BASE}");
    let benign = format!("{base}drop Bomb(self) {{}}");
    let trapping = format!("{base}drop Bomb(self) {{ let _ = chk(0); }}");
    locked(&base, &benign, true);
    for old in [&base, &benign] {
        check_lock(old, &trapping, Some("drop Bomb"));
    }
    check_item(
        &base,
        &base.replace("v: i64 = 0", "v: i64 = chk(0)"),
        Some("struct:Bomb"),
        "changed struct definition",
    );
}

#[test]
fn inout_generic_overwrite_links_the_payload_destructor() {
    let base = format!("pub struct Bomb {{ v: i64 }}\npub enum Opt<T> {{ Some(T), None }}\n{BASE}")
        .replace("capped(", "capped(inout b: Opt<Bomb>, ");
    let next = base.replace("ret x;", "b = Opt::None; ret x;");
    let destructor = "drop Bomb(self) { let _ = chk(0); }";
    let candidate = format!("{next}{destructor}");
    locked(&base, &candidate, false);
    locked(&format!("{base}{destructor}"), &candidate, false);
}

const BOMB: &str = "struct Bomb { x: i64 }
drop Bomb(self) eff { rt.trap } { if self.x < 0 { rt.trap(); } }";
const OPT: &str = "enum Opt<T> { None, Some(T) }";

fn weaken_guard(base: &str) {
    check_lock(
        base,
        &base.replace("if x < 0", "if x < -100"),
        Some("entry"),
    );
}

#[test]
fn trapping_conditions_lock_nested_guards_and_helpers() {
    for branch in [
        "if maybe_trap(x) { if flag { rt.trap(); } }",
        "while maybe_trap(x) { if flag { rt.trap(); } break; }",
        "match maybe_trap(x) { true => { if flag { rt.trap(); } }, false => {} }",
        "let _r = match maybe_trap(x) { true => { if flag { rt.trap(); } 1 }, false => 0 };",
    ] {
        let base = format!(
            "fn maybe_trap(x: i64) -> bool eff {{ rt.trap }} {{
                 if x == 0 {{ rt.trap(); }} ret x > 0;
             }}
             fn gate() -> bool {{ ret false; }}
             fn entry(x: i64) eff {{ rt.trap }} {{
                 let flag = false;
                 flag = x == 1;
                 {branch}
             }}"
        );
        check_lock(&base, &base.replace("x == 1", "x == 2"), Some("entry"));
        let helper = base.replace("if flag", "if gate()");
        check_item(
            &helper,
            &helper.replace("ret false;", "ret true;"),
            Some("gate"),
            "changed locked function body",
        );
    }
}

#[test]
fn discarded_trapping_calls_lock_guard_mutations() {
    for prefix in ["", "let _r = "] {
        let base = format!(
            "fn maybe_trap_and_bump(x: i64, inout flag: bool) -> i64 eff {{ rt.trap }} {{
                 if x == 0 {{ rt.trap(); }} flag = false; ret x;
             }}
             fn entry(x: i64) eff {{ rt.trap }} {{
                 let flag = x > 0;
                 {prefix}maybe_trap_and_bump(x, flag);
                 if flag {{ rt.trap(); }}
             }}"
        );
        check_item(
            &base,
            &base.replace("flag = false", "flag = true"),
            Some("maybe_trap_and_bump"),
            "changed locked function body",
        );
    }
    let method = "struct Flag { on: bool }
        impl Flag {
            fn bump(inout self, x: i64) eff { rt.trap } {
                if x == 0 { rt.trap(); } self.on = false;
            }
        }
        fn entry(x: i64) eff { rt.trap } {
            let flag = Flag { on: false };
            flag.bump(x);
            if flag.on { rt.trap(); }
        }";
    check_item(
        method,
        &method.replace("self.on = false", "self.on = true"),
        Some("Flag__m_bump"),
        "changed locked function body",
    );
}

#[test]
fn returns_preserve_ownership_of_values_with_trapping_drops() {
    let keep = format!(
        "{BOMB}\n{OPT}
         fn keep_or_drop(cond: bool, own b: Bomb) -> Opt<Bomb> eff {{ rt.trap }} {{
             if cond {{ ret Opt::Some(b); }} ret Opt::None;
         }}"
    );
    check_lock(
        &keep,
        &keep.replace("Opt::Some(b)", "Opt::None"),
        Some("keep_or_drop"),
    );
    let pick = format!(
        "{BOMB}
         fn pick(cond: bool, own a: Bomb, own b: Bomb) -> Bomb eff {{ rt.trap }} {{
             if cond {{ ret a; }} ret b;
         }}"
    );
    check_lock(&pick, &pick.replace("ret b;", "ret a;"), Some("pick"));
    let fresh = pick
        .replace("fn pick(", "fn pick_or_new(")
        .replace("ret b;", "ret Bomb { x: 0 };");
    check_lock(
        &fresh,
        &fresh.replace("ret a;", "ret b;"),
        Some("pick_or_new"),
    );
}

#[test]
fn trap_guards_lock_helpers_in_field_defaults() {
    let base = "fn default_flag() -> bool { ret false; }
        struct Config { flag: bool = default_flag() }
        fn entry() eff { rt.trap } {
            let config = Config {};
            if config.flag { rt.trap(); }
        }";
    check_item(
        base,
        &base.replace("ret false;", "ret true;"),
        Some("default_flag"),
        "changed locked function body",
    );
}

#[test]
fn block_local_calls_preserve_guard_mutations_and_helpers() {
    for call in [
        "let cb = |inout v: bool| { v = true; }; cb(flag);",
        "let f = bump; f(flag);",
    ] {
        for expr in [
            format!("if x < 0 {{ {call} 1 }} else {{ 0 }}"),
            format!("(match x < 0 {{ true => {{ {call} 1 }}, false => 0 }})"),
        ] {
            let base = format!(
                "fn bump(inout v: bool) {{ v = true; }}
                 fn entry(x: i64) eff {{ rt.trap }} {{
                     let flag = false;
                     let _r = {expr};
                     if flag {{ rt.trap(); }}
                 }}"
            );
            check_lock(&base, &base.replace("x < 0", "x < 100"), Some("entry"));
            if call.contains("bump") {
                check_item(
                    &base,
                    &base.replace("v = true", "v = false"),
                    Some("bump"),
                    "changed locked function body",
                );
            }
        }
    }
}

#[test]
fn wrapper_drops_cannot_disarm_field_destructors() {
    let base = format!("{BOMB}\npub struct Wrap {{ b: Bomb }}");
    let candidate = format!("{base}\ndrop Wrap(self) {{ self.b.x = 0; }}");
    for old in [&base, &format!("{base}\ndrop Wrap(self) {{}}")] {
        check_lock(old, &candidate, Some("drop Wrap"));
    }
}

#[test]
fn inferred_container_overwrites_preserve_drop_guards() {
    for (binding, target) in [
        ("let b = b0;", "b"),
        ("let a = b0; let b = a;", "b"),
        ("let b = match x { 0 => b0, _ => b0 };", "b"),
        ("let b = ident(b0);", "b"),
        ("let arr = [b0];", "arr[0]"),
        ("let w = Wrap { b: b0 };", "w.b"),
        ("let a = [Wrap { b: b0 }];", "a[0].b"),
    ] {
        weaken_guard(&format!(
            "{BOMB}\n{OPT}\nstruct Wrap {{ b: Opt<Bomb> }}
             fn ident<T>(own v: T) -> T {{ ret v; }}
             fn entry(x: i64, own b0: Opt<Bomb>) eff {{ rt.trap }} {{
                 {binding} if x < 0 {{ {target} = Opt::None; }}
             }}"
        ));
    }
    weaken_guard(&format!(
        "{BOMB}\n{OPT}
         fn make(x: i64) -> Opt<Bomb> {{ ret Opt::Some(Bomb {{ x: x }}); }}
         fn entry(x: i64) -> Opt<Bomb> eff {{ rt.trap }} {{
             let b = make(x); if x < 0 {{ b = Opt::None; }} ret b;
         }}"
    ));
}

#[test]
fn nested_bindings_preserve_drop_guards() {
    let body = "let b = b0; if x < 0 { b = Opt::None; }";
    for expr in [
        format!("if true {{ {body} 1 }} else {{ 0 }}"),
        format!("(match x {{ 0 => 0, _ => {{ {body} 1 }} }})"),
        format!("|| {{ {body} ret 0; }}"),
    ] {
        weaken_guard(&format!(
            "{BOMB}\n{OPT}
             fn entry(x: i64, own b0: Opt<Bomb>) eff {{ rt.trap }} {{ let f = {expr}; }}"
        ));
    }
}

#[test]
fn generic_drop_helpers_lock_guards_and_bodies() {
    let base = format!(
        "{BOMB}\n{OPT}
         fn clear<T>(inout o: Opt<T>) {{ o = Opt::None; }}
         fn entry(x: i64, inout b: Opt<Bomb>) eff {{ rt.trap }} {{
             if x < 0 {{ clear(b); }}
         }}"
    );
    weaken_guard(&base);
    check_item(
        &base,
        &base.replace("o = Opt::None;", ""),
        Some("clear"),
        "changed locked function body",
    );
}

#[test]
fn drop_arguments_respect_receiver_and_parameter_ownership() {
    let base = format!(
        "{BOMB}\n{OPT}
         impl<T> Opt<T> {{ fn clear(inout self) {{ self = Opt::None; }} }}
         fn inspect(view o: Opt<Bomb>) {{}}
         fn entry(x: i64, inout b: Opt<Bomb>) eff {{ rt.trap }} {{
             if x < 0 {{ b.clear(); }}
         }}"
    );
    weaken_guard(&base);
    let view = base.replace("b.clear()", "inspect(b)");
    check_lock(&view, &view.replace("if x < 0", "if x < -100"), None);
}

#[test]
fn inline_closure_writes_preserve_trap_guards() {
    let base = "fn run<F: FnMut() -> i64>(f: F) -> i64 { ret f(); }
        fn entry(x: i64) eff { rt.trap } {
            let flag: bool = false;
            run(|| { if x < 0 { flag = true; } ret 0; });
            if flag { rt.trap(); }
        }";
    weaken_guard(base);
    let local = base
        .replace("entry(x:", "entry(n:")
        .replace("let flag", "let x = n; let flag");
    check_lock(&local, &local.replace("x = n", "x = 0"), Some("entry"));
    let unrelated = base.replace("if x < 0 { flag = true; } ", "");
    check_lock(&unrelated, &unrelated.replace("ret 0;", "ret 1;"), None);
}

#[test]
fn expression_exits_preserve_paths_to_traps() {
    for value in [
        "if x >= 0 { ret 0; } else { 1 }",
        "1 + match x >= 0 { true => { ret 0; }, false => { 1 } }",
    ] {
        let base = format!(
            "fn entry(x: i64) -> i64 eff {{ rt.trap }} {{
                 let y: i64 = {value}; rt.trap(); ret y;
             }}"
        );
        check_lock(&base, &base.replace("x >= 0", "x >= 100"), Some("entry"));
    }
}

#[test]
fn empty_branches_preserve_exits_and_guard_mutations() {
    for branch in [
        "if (if x < 0 { ret 0; } else { false }) { let a = 1; }",
        "match (if x < 0 { ret 0; } else { 1 }) { _ => { let a = 1; } }",
    ] {
        weaken_guard(&format!(
            "fn entry(x: i64) -> i64 eff {{ rt.trap }} {{ {branch} rt.trap(); ret 1; }}"
        ));
    }
    for (branch, head, replacement) in [
        (
            "if set_and_false(flag) { let a = 1; }",
            "set_and_false(flag)",
            "false",
        ),
        ("if fl.trip() { let a = 1; }", "fl.trip()", "false"),
        (
            "match trip_int(flag) { _ => { let a = 1; } }",
            "trip_int(flag)",
            "0",
        ),
        (
            "match fl.trip() { _ => { let a = 1; } }",
            "fl.trip()",
            "false",
        ),
    ] {
        let base = format!(
            "fn set_and_false(inout v: bool) -> bool {{ v = true; ret false; }}
             fn trip_int(inout v: bool) -> i64 {{ v = true; ret 0; }}
             struct Flag {{ on: bool }}
             impl Flag {{ fn trip(inout self) -> bool {{ self.on = true; ret false; }} }}
             fn entry() eff {{ rt.trap }} {{
                 let flag = false; let fl = Flag {{ on: false }};
                 {branch} if flag || fl.on {{ rt.trap(); }}
             }}"
        );
        check_lock(&base, &base.replace(head, replacement), Some("entry"));
        check_lock(&base, &base.replace("a = 1", "a = 2"), None);
    }
    let base = "fn trip(inout v: bool) -> bool { v = true; ret false; }
        fn entry() eff { rt.trap } {
            let flag = false;
            if trip(flag) { let a = 1; }
            if flag { rt.trap(); }
        }";
    check_item(
        base,
        &base.replace("v = true", "v = false"),
        Some("trip"),
        "changed locked function body",
    );
}

#[test]
fn closure_calls_preserve_captured_guard_mutations() {
    for (mutation, guard) in [("bump(flag)", "flag"), ("fl.trip()", "fl.on")] {
        for call in ["cb()", "run(cb)"] {
            weaken_guard(&format!(
                "fn run<F: FnMut() -> i64>(f: F) -> i64 {{ ret f(); }}
                 fn bump(inout v: bool) {{ v = true; }}
                 struct Flag {{ on: bool }}
                 impl Flag {{ fn trip(inout self) {{ self.on = true; }} }}
                 fn entry(x: i64) eff {{ rt.trap }} {{
                     let flag = false; let fl = Flag {{ on: false }};
                     let cb = || {{ {mutation}; ret 0; }};
                     if x < 0 {{ let _r = {call}; }}
                     if {guard} {{ rt.trap(); }}
                 }}"
            ));
        }
    }
    let local = "fn bump(inout v: bool) { v = true; }
        fn entry(x: i64) eff { rt.trap } {
            let flag = false;
            let cb = || { let flag = false; bump(flag); ret 0; };
            if x < 0 { let _r = cb(); }
            if flag { rt.trap(); }
        }";
    check_lock(local, &local.replace("x < 0", "x < -100"), None);
}

#[test]
fn match_payload_aliases_preserve_drop_guards() {
    let helpers = format!(
        "{BOMB}\n{OPT}\nenum Wrap<T> {{ One(T) }}
         fn make_none<T>() -> Opt<T> {{ ret Opt::None; }}
         fn clear<T>(inout v: Opt<T>) {{ v = Opt::None; }}"
    );
    for mutation in ["clear(m);", "m = make_none();"] {
        let body = format!("let m = o; if x < 0 {{ {mutation} }}");
        weaken_guard(&format!(
            "{helpers}
             fn entry(x: i64, own w: Wrap<Opt<Bomb>>) -> Opt<Bomb> eff {{ rt.trap }} {{
                 match w {{ Wrap::One(o) => {{ {body} ret m; }} }}
             }}"
        ));
        for statement in [
            format!("match w {{ Wrap::One(o) => {{ {body} }} }}"),
            format!("let n = match w {{ Wrap::One(o) => {{ {body} 1 }} }};"),
            format!("let n = (match w {{ Wrap::One(o) => {{ {body} 1 }} }});"),
            format!("let cb = || {{ match w {{ Wrap::One(o) => {{ {body} }} }} }};"),
        ] {
            weaken_guard(&format!(
                "{helpers}
                 fn entry(x: i64, own w: Wrap<Opt<Bomb>>) eff {{ rt.trap }} {{ {statement} }}"
            ));
        }
    }
}

#[test]
fn inferred_generic_calls_preserve_drop_guards() {
    let helpers = format!(
        "{BOMB}\n{OPT}
         fn make_none<T>() -> Opt<T> {{ ret Opt::None; }}
         fn fill(inout v: Opt<Bomb>) eff {{ rt.trap }} {{ v = Opt::Some(Bomb {{ x: 1 }}); }}
         fn clear<T>(inout v: Opt<T>) {{ v = Opt::None; }}"
    );
    for init in ["make_none::<Bomb>()", "make_none()"] {
        for mutation in ["o = make_none::<Bomb>();", "clear(o);"] {
            weaken_guard(&format!(
                "{helpers}
                 fn entry(x: i64) -> Opt<Bomb> eff {{ rt.trap }} {{
                     let o = {init}; fill(o); if x < 0 {{ {mutation} }} ret o;
                 }}"
            ));
        }
    }
    for body in [
        "let o = make_none::<Bomb>();",
        "let s = Seed {}; let o = s.empty::<Bomb>();",
        "let o = make_none(); fill(o);",
        "let o = make_none(); let s = Seed {}; s.fill_opt(o);",
    ] {
        weaken_guard(&format!(
            "{helpers}\nstruct Seed {{}}
             impl Seed {{
                 fn empty<T>(view self) -> Opt<T> {{ ret Opt::None; }}
                 fn fill_opt(view self, inout v: Opt<Bomb>) eff {{ rt.trap }} {{ fill(v); }}
             }}
             fn entry(x: i64) eff {{ rt.trap }} {{ {body} if x < 0 {{ clear(o); }} }}"
        ));
    }
    weaken_guard(&format!(
        "{helpers}
         fn entry(x: i64) -> Opt<Bomb> eff {{ rt.trap }} {{
             let o = make_none(); if x < 0 {{ clear(o); }} ret o;
         }}"
    ));
}

#[test]
fn nested_callback_assignments_lock_later_calls() {
    let base = format!(
        "fn get_chk() -> fn(i64) -> i64 {{ ret chk; }}
         fn ident(n: i64) -> i64 {{ ret n; }}\n{BASE}"
    );
    for assignment in [
        "let _ = if true { f = get_chk(); 0 } else { 0 };",
        "let _ = (match x { 0 => { f = get_chk(); 0 }, _ => 0 });",
        "let set = || { f = get_chk(); }; set();",
    ] {
        let guarded = base.replace(
            "ret x;",
            &format!("let f = ident; {assignment} if x == 0 {{ let _ = f(x); }} ret x;"),
        );
        locked(&guarded, &guarded.replace("x == 0", "true"), false);
    }
}

#[test]
fn captured_and_nested_writes_lock_trap_guards() {
    for (before, after) in [
        (
            "let set = || { flag = true; }; if x == 0 { set(); }",
            "let set = || { flag = true; }; set();",
        ),
        (
            "let _ = if x == 0 { flag = true; 0 } else { 0 };",
            "let _ = if true { flag = true; 0 } else { 0 };",
        ),
        (
            "let _ = (match x { 0 => { flag = true; 0 }, _ => 0 });",
            "let _ = (match x { 1 => { flag = true; 0 }, _ => 0 });",
        ),
    ] {
        let base = BASE.replace(
            "ret x;",
            &format!("let flag = false; {before} if flag {{ let _ = chk(0); }} ret x;"),
        );
        locked(&base, &base.replace(before, after), false);
    }
    for alias in [
        "set",
        "if true { set } else { set }",
        "(match x { 0 => set, _ => set })",
    ] {
        let base = BASE.replace(
            "ret x;",
            &format!(
                "let flag = false; let set = || {{ flag = true; }}; let run = {alias};
             if x == 0 {{ run(); }} if flag {{ let _ = chk(0); }} ret x;"
            ),
        );
        locked(&base, &base.replace("x == 0", "true"), false);
    }
}

#[test]
fn new_trapping_calls_are_rejected_through_private_helpers() {
    locked(
        BASE,
        &BASE.replace("ret x;", "let _ = chk(0); ret x;"),
        false,
    );
    let helper = "fn sneak() -> i64 { ret chk(0); }";
    let candidate = BASE.replace("ret x;", "let _ = sneak(); ret x;");
    locked(BASE, &format!("{candidate}{helper}"), false);
    locked(BASE, &format!("{BASE}{helper}"), true);
}

#[test]
fn associated_functions_methods_and_callbacks_cannot_hide_traps() {
    for (helper, call) in [
        (
            "struct S {} impl S { fn leak() -> i64 { ret chk(0); } }",
            "S::leak()",
        ),
        (
            "struct S {} impl S { fn leak(view self) -> i64 { ret chk(0); } }",
            "S {}.leak()",
        ),
        (
            "fn apply(f: fn(i64) -> i64) -> i64 { ret f(0); }",
            "apply(chk)",
        ),
    ] {
        let base = format!("{helper}\n{BASE}");
        let candidate = base.replace("ret x;", &format!("let _ = {call}; ret x;"));
        locked(&base, &candidate, false);
    }
}

#[test]
fn retained_trapping_calls_lock_guards_arguments_and_multiplicity() {
    let base = BASE.replace("ret x;", "if x == 0 { let _ = chk(x); } ret x;");
    for candidate in [
        base.replace("x == 0", "x <= 1"),
        base.replace("chk(x)", "chk(0)"),
        base.replace("ret x;", "let _ = chk(0); ret x;"),
    ] {
        locked(&base, &candidate, false);
    }
    locked(&base, BASE, true);
    locked(&base, &base.replace("if n == 0 { rt.trap(); } ", ""), true);
    locked(&base, &base.replace("ret x;", "let y = x; ret y;"), true);
    locked(&base, &base.replace("ret n;", "let y = n; ret y;"), true);
    for binding in ["chk", "|n: i64| chk(n)"] {
        let alias = BASE.replace(
            "ret x;",
            &format!("let f = {binding}; if x == 0 {{ let _ = f(x); }} ret x;"),
        );
        locked(&alias, &alias.replace("x == 0", "x <= 1"), false);
    }
}

#[test]
fn omitted_defaults_follow_nested_constructions_and_helpers() {
    let bomb = "struct Bomb { v: i64 = chk(0) }";
    let outer = "struct Outer { inner: Bomb = Bomb {} }";
    let base = format!("{bomb}\n{outer}\n{BASE}");
    for value in ["Bomb {}", "Outer {}"] {
        let candidate = base.replace("ret x;", &format!("let b = {value}; ret x;"));
        locked(BASE, &candidate, false);
        locked(&candidate.replace("chk(0)", "0"), &candidate, false);
    }
    let explicit = base.replace("ret x;", "let b = Bomb { v: 1 }; ret x;");
    locked(&base, &explicit, true);
    let guarded = base.replace("ret x;", "if x == 0 { let b = Outer {}; } ret x;");
    locked(&guarded, &guarded.replace("x == 0", "true"), false);
    let mixed = base
        .replace("struct Bomb {", "struct Bomb { n: i64,")
        .replace("ret x;", "let b = Bomb { n: chk(x) }; ret x;");
    locked(&mixed.replace("chk(0)", "0"), &mixed, false);
}

#[test]
fn trapping_drops_follow_construction_ownership_and_aggregate_types() {
    let bomb = "struct Bomb { v: i64 }\ndrop Bomb(self) { let _ = chk(0); }";
    let wrap = "struct Wrap { b: Bomb }";
    let make = "fn make_bomb() -> Bomb { ret Bomb { v: 0 }; }";
    let base = format!("{bomb}\n{wrap}\n{make}\n{BASE}");
    for value in ["Bomb { v: 0 }", "Wrap { b: Bomb { v: 0 } }", "make_bomb()"] {
        let candidate = base.replace("ret x;", &format!("let b = {value}; ret x;"));
        locked(&base, &candidate, false);
        locked(&candidate.replace("let _ = chk(0);", ""), &candidate, false);
    }
    let mixed = format!("{bomb}\n{BASE}").replace("ret x;", "let b = Bomb { v: chk(x) }; ret x;");
    locked(&mixed.replace("let _ = chk(0);", ""), &mixed, false);
    let packet = format!("{bomb}\n{wrap}\nenum Packet {{ Data([Wrap; 2]), Empty }}\nstruct Boxed<T> {{ v: T }}\n{BASE}");
    for ty in ["Bomb", "Wrap", "Packet", "Boxed<Packet>"] {
        let owned = packet.replace("capped(", &format!("capped(own b: {ty}, "));
        locked(&owned.replace("let _ = chk(0);", ""), &owned, false);
    }
    locked(
        &packet,
        &packet.replace("ret x;", "let p = Packet::Empty; ret x;"),
        false,
    );
}

#[test]
fn drops_and_defaults_propagate_through_each_other() {
    let base = format!(
        "struct Outer {{}}
         drop Outer(self) {{ let d = Defaulted {{}}; }}
         struct Defaulted {{ b: Bomb = Bomb {{}} }}
         struct Bomb {{}}
         drop Bomb(self) {{ let _ = chk(0); }}
         {BASE}"
    );
    let guarded = base.replace("ret x;", "if x == 0 { let b = Outer {}; } ret x;");
    locked(&base, &guarded, false);
    locked(&guarded, &guarded.replace("x == 0", "true"), false);
}

#[test]
fn indirect_callbacks_lock_guards_and_arguments() {
    let base = format!(
        "fn get_chk() -> fn(i64) -> i64 {{ ret chk; }}
         fn ident(n: i64) -> i64 {{ ret n; }}
         struct S {{}}
         struct Holder {{ cb: fn(i64) -> i64 }}
         impl S {{ fn get(view self) -> fn(i64) -> i64 {{ ret chk; }} }}
         {BASE}"
    );
    for binding in [
        "let f = get_chk();",
        "let g = get_chk(); let f = g;",
        "let f = S {}.get();",
        "let f = if x > 50 { chk } else { chk };",
        "let f = match x { 0 => chk, _ => chk };",
        "let f = (match x { 0 => chk, _ => chk });",
        "let fs = [chk, chk]; let f = fs[0];",
        "let h = Holder { cb: chk }; let f = h.cb;",
        "let f = ident; f = get_chk();",
        "let f = ident; let g = ident; let i = 2; while i > 0 dec i { f = g; g = get_chk(); i -= 1; }",
    ] {
        let guarded = base.replace(
            "ret x;",
            &format!("{binding} if x == 0 {{ let _ = f(x); }} ret x;"),
        );
        locked(&guarded, &guarded.replace("x == 0", "true"), false);
        locked(&guarded, &guarded.replace("f(x)", "f(0)"), false);
    }
    let scalar = BASE.replace("ret x;", "let n = chk(x); ret x;");
    locked(
        &scalar,
        &scalar.replace("ret x;", "let y = n; ret x;"),
        true,
    );
}

#[test]
fn changing_the_callback_returned_by_a_factory_is_rejected() {
    let base = format!(
        "fn other(n: i64) -> i64 {{ ret chk(0); }}
         fn get_chk() -> fn(i64) -> i64 {{ ret chk; }}
         {BASE}"
    )
    .replace("ret x;", "let f = get_chk(); let _ = f(x); ret x;");
    let report = check_lock(
        &base,
        &base.replace("ret chk;", "ret other;"),
        Some("get_chk"),
    );
    assert!(report.contains("changed locked function body"), "{report}");
}

#[test]
fn trapping_helpers_cannot_change_guards_or_trap_arguments() {
    let dir = Scratch::new();
    for (ty, before, after, body) in [
        ("bool", "x == 1", "true", "if gate(x) { rt.trap(); }"),
        ("i64", "1", "0", "let _ = chk(gate(x));"),
    ] {
        let base = format!("fn gate(x: i64) -> {ty} {{ let _ = chk(x); ret {before}; }}\n{BASE}")
            .replace("ret x;", &format!("{body} ret x;"));
        fs::write(dir.0.join("base.word"), &base).unwrap();
        fs::write(dir.0.join("a.word"), base.replacen(before, after, 1)).unwrap();
        let report = agent(&dir, &["verify", "a.word", "--spec-lock=base.word"], 1);
        assert!(
            report.contains("E_SPEC_WEAKENED") && report.contains("gate"),
            "{report}"
        );
    }
}

#[test]
fn loop_proofs_can_change_or_disappear() {
    let straight = "pub fn f(x: i64) -> i64 ens ret == x { ret x; }";
    let counted = straight.replace("ret x;", "for i in 0..3 { let y = i; } ret x;");
    locked(&counted, straight, true);
    let explicit = straight.replace(
        "ret x;",
        "let i = 3; while i > 0 inv i >= 0 dec i { i -= 1; } ret x;",
    );
    locked(
        &explicit,
        &explicit.replace("inv i >= 0", "inv i >= -1"),
        true,
    );
    let guarded = BASE.replace(
        "ret x;",
        "let i = 2; while i > 0 inv i >= 0 dec i { let _ = chk(x); i -= 1; } ret x;",
    );
    locked(
        &guarded,
        &guarded.replace("inv i >= 0", "inv i >= -1"),
        true,
    );
}

#[test]
fn verification_rejection_never_claims_proof() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("bad.word"),
        "fn test_bad() -> i64 { let a: [i64; 2] = [1, 2]; ret a[2]; }",
    )
    .unwrap();
    let output = run(&dir, &["test", "bad.word", "--solver=z3"], 1);
    let stderr = String::from_utf8(output.stderr).unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stderr.contains("E_BOUNDS_UNPROVEN") && !stderr.contains("[wordc] PROVEN"),
        "{stderr}"
    );
    assert!(
        stdout.contains("Verification failed") && !stdout.contains("0 passed, 0 failed"),
        "{stdout}"
    );
}

#[test]
fn failed_test_reports_its_native_exit_status() {
    let dir = Scratch::new();
    fs::write(dir.0.join("test.word"), "fn test_three() -> i64 { ret 3; }").unwrap();
    let output = run(&dir, &["test", "test.word"], 1);
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains("exit status: 3"), "{stderr}");
    let report = agent(&dir, &["test", "test.word"], 1);
    assert!(
        report.contains("exit status: 3") && report.contains(r#""failed": 1"#),
        "{report}"
    );
}

#[test]
fn keyword_repairs_apply_together_even_when_proof_errors_remain() {
    let dir = Scratch::new();
    let file = dir.0.join("app.word");
    let source = (0..5)
        .map(|i| format!("fn f{i}() -> i64 {{ let mut x = {i}; return x; }} "))
        .collect::<String>();
    for (extra, exit, status) in [
        ("", 0, "fixed"),
        ("fn bad() -> i64 ens ret == 0 { return 1; }", 1, "partial"),
    ] {
        let input = format!("{source}{extra}");
        fs::write(&file, &input).unwrap();
        let preview = agent(&dir, &["fix", "app.word", "--check"], 1);
        assert!(
            preview.contains("certain") && preview.contains("planned"),
            "{preview}"
        );
        assert_eq!(fs::read_to_string(&file).unwrap(), input);
        let report = agent(&dir, &["fix", "app.word"], exit);
        assert!(report.contains(status), "{report}");
        assert_eq!(report.contains("E_POSTCOND_FAIL"), exit == 1, "{report}");
        let expected = input.replace("mut ", "").replace("return", "ret");
        let expected = if exit == 0 {
            formatted::expected(&dir.0, &expected)
        } else {
            expected
        };
        assert_eq!(fs::read_to_string(&file).unwrap(), expected);
    }
}

#[test]
fn keyword_repairs_must_still_pass_the_lock() {
    let dir = Scratch::new();
    let source = "fn f() -> i64 { let mut x = 1; return x; }";
    fs::write(
        dir.0.join("base.word"),
        "fn f() -> i64 ens ret == 1 { ret 1; }",
    )
    .unwrap();
    fs::write(dir.0.join("app.word"), source).unwrap();
    let report = agent(&dir, &["fix", "app.word", "--spec-lock=base.word"], 1);
    assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
    assert_eq!(fs::read_to_string(dir.0.join("app.word")).unwrap(), source);
}

fn binary() -> Scratch {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n",
    )
    .unwrap();
    fs::write(dir.0.join("main.word"), "fn main() -> i64 { ret 37; }").unwrap();
    dir
}

#[test]
fn default_workspace_build_produces_a_runnable_binary() {
    let dir = binary();
    agent(&dir, &["ws", "build", ".", "-o", "program"], 0);
    let status = Command::new(dir.0.join("program")).status().unwrap();
    assert_eq!(status.code(), Some(37));
}

#[test]
fn audit_reports_warnings() {
    let dir = binary();
    let report = agent(&dir, &["ws", "audit", "."], 0);
    assert!(report.contains(r#""warnings": []"#), "{report}");
}

#[test]
fn some_suggests_qualified_option_constructor() {
    let dir = Scratch::new();
    for (prefix, exit) in [("", 1), ("use std_core::*;", 2)] {
        fs::write(
            dir.0.join("app.word"),
            format!("{prefix} fn f(x: i64) {{ let y = Some(x); }}"),
        )
        .unwrap();
        let report = agent(
            &dir,
            &[
                "verify",
                "app.word",
                concat!("--std=", env!("CARGO_MANIFEST_DIR"), "/../../std/word-std"),
            ],
            exit,
        );
        assert!(
            report.contains("Option::Some(...)")
                && report.contains("use std_core::*;")
                && !report.contains("did you mean"),
            "{report}"
        );
    }
}
