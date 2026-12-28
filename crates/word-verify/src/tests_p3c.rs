use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::*;
use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::{audit_program_effects_sealed, CrateCapPolicy, Diagnostic, Verifier};

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

fn set(effects: &[&str]) -> BTreeSet<String> {
    effects.iter().map(|e| e.to_string()).collect()
}

fn workspace(crates: &[(&str, &str)]) -> Program {
    word_mono::monomorphize_program(&joined(crates)).expect("mono")
}

fn joined(crates: &[(&str, &str)]) -> Program {
    let joined: Vec<&str> = crates.iter().map(|(_, src)| *src).collect();
    let mut all = parse(&joined.join("\n"));
    let owner = |line: usize| {
        let mut end = 0;
        let found = crates.iter().find(|(_, src)| {
            end += src.lines().count();
            line <= end
        });
        found.map_or("app", |(name, _)| name).to_string()
    };
    for f in &mut all.functions {
        f.crate_name = owner(f.span.line);
        f.is_pub = true;
    }
    for s in &mut all.structs {
        s.crate_name = owner(s.span.line);
    }
    for d in &mut all.drops {
        d.crate_name = owner(d.span.line);
    }
    all
}

const BOXES: &str = r#"
pub struct Cell<T> { ptr: i64 }
drop Cell<T>(self) eff { mem, raw_mem } { let v = mem.take::<T>(self.ptr, 0); mem.free(self.ptr, mem.size_of::<T>()); }
pub fn cell_new<T>(own v: T) -> Cell<T> eff { mem, raw_mem } { let p = mem.alloc(mem.size_of::<T>()); mem.put::<T>(p, 0, v); ret Cell { ptr: p }; }
pub struct Counter { n: i64 }
drop Counter(self) eff { mem, sync, raw_mem } { atomic.store(self.n, 0, 0); }
pub fn counter_new() -> Counter { ret Counter { n: 8 }; }
"#;

const EVIL: &str = r#"
pub struct Bomb { p: i64 }
drop Bomb(self) eff { mem, raw_mem } { if self.p >= 0 { mem.store_i64(self.p, 0, 1); } }
pub fn bomb() -> Bomb { ret Bomb { p: 4096 }; }
pub fn poke() eff { mem, raw_mem } { mem.store_i64(4096, 0, 1); }
"#;

fn sealed() -> BTreeMap<String, BTreeSet<String>> {
    BTreeMap::from([("alloc".to_string(), set(&["raw_mem"]))])
}

fn run(crates: &[(&str, &str)], app_budget: Option<&[&str]>) -> Vec<Diagnostic> {
    let program = workspace(crates);
    let mut policy = CrateCapPolicy {
        sealed: sealed(),
        ..CrateCapPolicy::default()
    };
    if let Some(budget) = app_budget {
        policy.crate_budgets.insert("app".to_string(), set(budget));
    }
    policy
        .crate_budgets
        .insert("alloc".to_string(), set(&["mem", "raw_mem", "sync"]));
    let dir = std::env::temp_dir().join(format!("word_verify_p3c_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&program)
        .with_cap_policy(policy)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn summary(d: &[Diagnostic]) -> Vec<(&'static str, &str, &str)> {
    d.iter()
        .map(|x| (x.code, x.function.as_str(), x.message.as_str()))
        .collect()
}

fn app(src: &str) -> Vec<Diagnostic> {
    run(&[("alloc", BOXES), ("evil", EVIL), ("app", src)], None)
}

fn denied(d: &[Diagnostic], function: &str, effect: &str) -> bool {
    let needle = format!("`{effect}`");
    let needle_eff = format!("eff {{ {effect} }}");
    d.iter().any(|x| {
        x.code == "E_EFFECT_DENIED"
            && x.function == function
            && (x.message.contains(&needle) || x.message.contains(&needle_eff))
    })
}

#[test]
fn a_seal_does_not_hide_the_drop_of_a_type_argument() {
    let src = "fn main() eff { mem } { let c = cell_new::<Bomb>(bomb()); }";
    let d = app(src);
    assert!(denied(&d, "main", "raw_mem"), "{:?}", summary(&d));
    let budgeted = run(
        &[("alloc", BOXES), ("evil", EVIL), ("app", src)],
        Some(&["mem"]),
    );
    assert!(
        budgeted
            .iter()
            .any(|x| x.code == "E_CAP_BUDGET_EXCEEDED" && x.function == "main"),
        "{:?}",
        summary(&budgeted)
    );
    let honest = app("fn main() eff { mem, raw_mem } { let c = cell_new::<Bomb>(bomb()); }");
    assert!(honest.is_empty(), "{:?}", summary(&honest));
}

#[test]
fn a_seal_still_hides_the_sealing_crates_own_effects() {
    let d = app("fn main() eff { mem } { let c = cell_new::<i64>(1); }");
    assert!(d.is_empty(), "{:?}", summary(&d));
}

#[test]
fn argument_drop_effects_are_inherited_through_the_container() {
    let src = "fn main() eff { mem } { let c = cell_new::<Counter>(counter_new()); }";
    let d = app(src);
    assert!(denied(&d, "main", "sync"), "{:?}", summary(&d));
    assert!(
        !d.iter().any(|x| x.function.contains("Cell")),
        "{:?}",
        summary(&d)
    );
    let honest = app("fn main() eff { mem, sync } { let c = cell_new::<Counter>(counter_new()); }");
    assert!(honest.is_empty(), "{:?}", summary(&honest));
}

#[test]
fn nested_owners_preserve_the_effect_of_the_innermost_type_argument() {
    let lib = "pub struct Batch<T> { item: T }
        pub struct Parcel<T> { group: T }
        pub fn enclose<T>(own item: T) {
            let nested = Batch { item: item };
            let outer = Parcel { group: nested };
        }";
    let caller = "fn main() eff { mem, sync } { enclose(counter_new()); }";
    let check = |source: &str, budget: &[&str]| {
        run(
            &[("alloc", BOXES), ("lib", lib), ("app", source)],
            Some(budget),
        )
    };
    let clean = check(caller, &["mem", "sync"]);
    assert!(clean.is_empty(), "{:?}", summary(&clean));
    let missing = check(&caller.replace("mem, sync", "mem"), &["mem", "sync"]);
    assert!(denied(&missing, "main", "sync"), "{:?}", summary(&missing));
    assert!(
        missing.iter().all(|d| d.function == "main"),
        "{:?}",
        summary(&missing)
    );
    let over = check(caller, &["mem"]);
    assert!(
        over.iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED" && d.function == "main"),
        "{:?}",
        summary(&over)
    );
}

#[test]
fn inherited_effects_travel_through_callers_and_nesting() {
    let wrapped = "fn make() -> Cell<Cell<Bomb>> eff { mem } { ret cell_new::<Cell<Bomb>>(cell_new::<Bomb>(bomb())); }
        fn main() eff { mem } { let c = make(); }";
    let d = app(wrapped);
    assert!(denied(&d, "main", "raw_mem"), "{:?}", summary(&d));
    assert!(
        !d.iter().any(|x| x.function.contains("Cell")),
        "{:?}",
        summary(&d)
    );
    let holder = "struct Holder { c: Cell<Bomb> }
        fn keep(own h: Holder) eff { mem } {}";
    let d = app(holder);
    assert!(denied(&d, "keep", "raw_mem"), "{:?}", summary(&d));
}

#[test]
fn a_template_does_not_inherit_effects_of_types_it_names_itself() {
    let lib = "pub fn waste<T>(x: T) { let c = counter_new(); }";
    let d = run(
        &[
            ("alloc", BOXES),
            ("lib", lib),
            (
                "app",
                "fn main() eff { mem, sync, raw_mem } { waste::<i64>(1); }",
            ),
        ],
        None,
    );
    assert!(
        d.iter()
            .any(|x| x.code == "E_EFFECT_DENIED" && x.function.starts_with("waste")),
        "{:?}",
        summary(&d)
    );
}

#[test]
fn a_sealed_crate_cannot_hide_another_crates_effects_behind_a_signature() {
    let lib = "pub fn run() eff { mem, raw_mem } { poke(); }";
    let d = run(
        &[
            ("alloc", lib),
            ("evil", EVIL),
            ("app", "fn main() eff { mem } { run(); }"),
        ],
        None,
    );
    assert!(denied(&d, "main", "raw_mem"), "{:?}", summary(&d));
    assert!(
        d.iter()
            .any(|x| x.code == "E_SEAL_FOREIGN" && x.function == "run"),
        "{:?}",
        summary(&d)
    );
}

#[test]
fn audit_follows_spawned_workers_and_their_callees() {
    let program = joined(&[
        (
            "workers",
            "fn declared(p: i64) -> i64 eff { diverge } { ret p }
             fn wait(p: i64) -> i64 { sync.wait(p, 0, 1); ret p }
             fn relay(p: i64) -> i64 { ret wait(p) }
             fn wake(p: i64) -> i64 { sync.wake_one(p, 0); ret p }",
        ),
        (
            "app",
            "fn direct() -> i64 { ret thread.join(thread.spawn(declared, 8)) }
             fn indirect() -> i64 { ret thread.join(thread.spawn(relay, 8)) }
             fn outer() -> i64 { ret indirect() }
             fn ready() -> i64 { ret thread.join(thread.spawn(wake, 8)) }",
        ),
    ]);
    let base = set(&["thread", "mem", "raw_mem", "sync"]);
    let budgets = BTreeMap::from([("app".to_string(), base.clone())]);
    let report = audit_program_effects_sealed(&program, &budgets, &BTreeMap::new());
    assert_eq!(
        report.fn_direct_effects["workers::wait"],
        set(&["mem", "sync", "raw_mem", "diverge"])
    );
    assert_eq!(
        report.fn_direct_effects["workers::wake"],
        set(&["mem", "sync", "raw_mem"])
    );
    assert_eq!(report.fn_transitive_effects["app::ready"], base);
    assert_eq!(report.violations.len(), 3);
    let (_, effects) = word_cap::compute_transitive_effects(
        &program,
        &BTreeMap::new(),
        "",
        &word_cap::Generics::default(),
    );
    for (caller, via) in [
        ("direct", "workers::declared"),
        ("indirect", "workers::relay"),
        ("outer", "app::indirect"),
    ] {
        assert!(
            report.violations.iter().any(|v| v.fn_name == caller
                && v.effect == "diverge"
                && v.via_callee.as_deref() == Some(via)),
            "{:?}",
            report.violations
        );
        assert!(effects[&format!("app::{caller}")]
            .keys()
            .any(|s| s.effect == "diverge"));
    }
}

#[test]
fn audit_charges_the_user_of_the_instance() {
    let program = workspace(&[
        ("alloc", BOXES),
        ("evil", EVIL),
        (
            "app",
            "fn main() eff { mem } { let c = cell_new::<Bomb>(bomb()); }",
        ),
    ]);
    let budgets = BTreeMap::from([
        ("app".to_string(), set(&["mem"])),
        ("alloc".to_string(), set(&["mem", "raw_mem", "sync"])),
    ]);
    let report = audit_program_effects_sealed(&program, &budgets, &sealed());
    assert!(report.crates["app"].transitive_effects.contains("raw_mem"));
    assert!(
        report
            .violations
            .iter()
            .any(|v| v.crate_name == "app" && v.effect == "raw_mem"),
        "{:?}",
        report.violations
    );
    assert!(
        report.violations.iter().all(|v| v.crate_name == "app"),
        "{:?}",
        report.violations
    );
}

fn single(src: &str) -> Vec<Diagnostic> {
    let program = word_mono::monomorphize_program(&parse(src)).expect("mono");
    let dir = std::env::temp_dir().join(format!("word_verify_p3c_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&program)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn ok(src: &str) {
    let d = single(src);
    assert!(
        d.is_empty(),
        "expected a proof for:\n{src}\ngot {:#?}",
        summary(&d)
    );
}

fn rejects(src: &str, code: &str) {
    let d = single(src);
    assert!(
        d.iter().any(|x| x.code == code),
        "expected {code} for:\n{src}\ngot {:#?}",
        summary(&d)
    );
}

const NEED: &str = "fn need(b: bool) req b {}\n";

#[test]
fn boolean_postconditions_reach_callers() {
    ok(&format!("{NEED}fn t() -> bool ens ret == true {{ ret true }} fn f() {{ if t() {{}} else {{ need(false) }} let b = t(); need(b); need(t()) }}"));
    ok(&format!(
        "{NEED}fn t() -> bool ens ret {{ ret true }} fn f() {{ need(t()) }}"
    ));
    ok(&format!(
        "{NEED}fn nt() -> bool ens !ret {{ ret false }} fn f() {{ need(!nt()) }}"
    ));
    let pos = "fn pos(x: i64) -> bool ens ret == (x > 0) { ret x > 0 }\n";
    ok(&format!("{NEED}{pos}fn f(x: i64) {{ if pos(x) {{ need(x > 0) }} else {{ need(x <= 0) }} let b = pos(x); if b {{ need(x >= 1) }} }}"));
    ok(&format!("{NEED}{pos}fn g(x: i64) -> bool ens ret == (x > 0) {{ let b = pos(x); ret b }} fn f(x: i64) req x > 3 {{ need(g(x)) }}"));
    ok("fn g(x: i64, y: i64) -> bool ens ret == (x > 0 && y > 0) { ret x > 0 && y > 0 }");
    ok("fn g(x: i64, y: i64) -> bool ens (x > 0 || y > 0) == ret { if x > 0 { ret true } ret y > 0 }");
    rejects(
        &format!("{NEED}{pos}fn f(x: i64) {{ let b = pos(x); need(x > 0) }}"),
        "E_PRECOND_FAIL",
    );
    rejects(
        &format!("{NEED}{pos}fn f(x: i64) {{ if pos(x) {{}} else {{ need(x > 0) }} }}"),
        "E_PRECOND_FAIL",
    );
    rejects(
        "fn g(x: i64) -> bool ens ret == (x > 0) { ret x >= 0 }",
        "E_POSTCOND_FAIL",
    );
    rejects("fn g() -> bool ens ret { ret false }", "E_POSTCOND_FAIL");
}

#[test]
fn call_postconditions_apply_inside_conditions_and_nested_expressions() {
    let id = "fn id(x: i64) -> i64 ens ret == x { ret x }\n";
    ok(&format!("{NEED}{id}fn f(a: i64) {{ if id(a) > 2 {{ need(a > 2) }} else {{ need(a <= 2) }} need(id(id(a)) == a) }}"));
    ok(&format!("{id}fn f(n: i64) req n >= 0 {{ let i = 0; while id(i) < n inv i >= 0 && i <= n dec n - i {{ i = i + 1 }} let a: [i64; 1] = [0]; a[i - n] = 1 }}"));
    rejects(
        &format!("{NEED}{id}fn f(a: i64) {{ if id(a) > 2 {{ need(a > 3) }} }}"),
        "E_PRECOND_FAIL",
    );
    rejects(&format!("{NEED}{id}fn f(n: i64) req n >= 0 && n < 100 {{ let i = 0; while id(i) < n inv i >= 0 && i <= n dec n - i {{ i = i + 1 }} need(i < n) }}"), "E_PRECOND_FAIL");
}

#[test]
fn short_circuit_facts_hold_only_when_the_right_side_runs() {
    let big = "fn big(inout s: S) -> bool ens s.v == 1 && ret { s.v = 1; ret true }\nstruct S { v: i64 }\n";
    let pos = "fn pos(x: i64) -> bool ens ret == (x > 0) { ret x > 0 }\n";
    let id = "fn check(x: i64) -> bool req x > 0 ens ret { ret true }\n";
    ok(&format!("{NEED}{pos}fn f(c: bool, x: i64) {{ if c && pos(x) {{ need(c); need(x > 0) }} if c || pos(x) {{}} else {{ need(!c); need(x <= 0) }} }}"));
    ok(&format!(
        "{NEED}{id}fn f(x: i64) {{ let b = x > 0 && check(x); if b {{ need(x > 0) }} }}"
    ));
    rejects(
        &format!("{NEED}{pos}fn f(c: bool, x: i64) {{ if c || pos(x) {{ need(x > 0) }} }}"),
        "E_PRECOND_FAIL",
    );
    rejects(
        &format!(
            "{NEED}{pos}fn f(c: bool, x: i64) {{ if c && pos(x) {{}} else {{ need(x <= 0) }} }}"
        ),
        "E_PRECOND_FAIL",
    );
    rejects(&format!("{NEED}{pos}fn f(c: bool, x: i64) {{ let b = c || pos(x); if !b {{}} else {{ need(x > 0) }} }}"), "E_PRECOND_FAIL");
    rejects(&format!("{NEED}{big}fn f(c: bool) {{ let s = S {{ v: 0 }}; let b = c && big(s); need(s.v == 1) }}"), "E_PRECOND_FAIL");
    rejects(&format!("{NEED}{big}fn f(c: bool) {{ let s = S {{ v: 0 }}; if c || big(s) {{ need(s.v == 1) }} }}"), "E_PRECOND_FAIL");
}

#[test]
fn a_result_without_a_slice_is_not_a_borrow() {
    let lib = "enum Ord3 { Less, Equal, Greater } struct P { n: i64 } enum R { N(i64), E }
        fn cmp(view a: Slice<u8>, view b: Slice<u8>) -> Ord3 { ret Ord3::Equal }
        fn pick(view a: Slice<u8>) -> R { ret R::N(1) }
        fn pack(view a: Slice<u8>) -> P { ret P { n: 1 } }
        fn use_all(own o: Ord3, own r: R, own p: P) {}\n";
    ok(&format!("{lib}fn f(view a: Slice<u8>, view b: Slice<u8>) {{ let o = cmp(a, b); let r = pick(a); let p = pack(a); use_all(o, r, p) }}"));
    rejects("enum O { S(Slice<u8>), N } fn wrap(view a: Slice<u8>) -> O { ret O::S(a) }
        fn f(view a: Slice<u8>) { match wrap(a) { O::S(x) => { slice.set(x, 0, 1) }, O::N => {} } }", "E_VIEW_MUTATE");
}

const HOLDER: &str = "struct T { h: i64 }\ndrop T(self) eff { mem, raw_mem } { mem.store_i64(self.h, 0, 1); }\nfn mk(log: i64) -> T { ret T { h: log } }\nfn take(own t: T) eff { mem, raw_mem } {}\n";
const OWNER: &str = "struct O { h: i64 }\ndrop O(self) eff { mem, raw_mem } { mem.free(self.h, 8); }\nfn mk_o(log: i64) -> O { ret O { h: log } }\nfn take_o(own o: O) eff { mem, raw_mem } {}\n";

#[test]
fn a_plain_integer_may_be_kept_by_two_droppable_structs() {
    ok(&format!(
        "{HOLDER}fn f(log: i64) eff {{ mem, raw_mem }} {{ take(mk(log)); take(mk(log)); }}"
    ));
    ok(&format!("{HOLDER}fn f(log: i64) eff {{ mem, raw_mem }} {{ let a = T {{ h: log }}; let b = T {{ h: log }}; take(a); take(b); }}"));
    ok(&format!("{HOLDER}fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); take(mk(p)); take(mk(p)); mem.free(p, 8); }}"));
    rejects(&format!("{HOLDER}fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); mem.free(p, 8); take(mk(p)); }}"), "E_USE_AFTER_FREE");
    rejects(&format!("{HOLDER}fn h(p: i64) eff {{ mem, raw_mem }} {{ take(mk(p)); }} fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); mem.free(p, 8); h(p); }}"), "E_USE_AFTER_FREE");
    rejects(&format!("{OWNER}fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); take_o(mk_o(p)); take_o(mk_o(p)); }}"), "E_USE_AFTER_FREE");
    rejects(&format!("{OWNER}fn h(p: i64) eff {{ mem, raw_mem }} {{ take_o(mk_o(p)); }} fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); h(p); mem.free(p, 8) }}"), "E_USE_AFTER_FREE");
    rejects("fn rel(p: i64) eff { mem, raw_mem } { mem.free(p, 8) } fn f(p: i64) eff { mem, raw_mem } { rel(p); rel(p) }", "E_USE_AFTER_FREE");
}

#[test]
fn a_generic_function_that_waits_for_instances_still_answers_to_its_budget() {
    let lib = "pub struct G<T> { v: T }\ndrop G<T>(self) eff { io } { io.println(\"x\"); }\npub struct H<T> { g: G<T> }\npub fn log<T>(own v: T) eff { io } { io.println(\"x\"); }";
    let run = |app: &str, budget: &[&str]| {
        let mut program = joined(&[("lib", lib), ("app", app)]);
        word_surface::resolve_surface(&mut program).expect("surface");
        let mut policy = CrateCapPolicy::default();
        policy.crate_budgets.insert("app".to_string(), set(budget));
        let dir =
            std::env::temp_dir().join(format!("word_verify_p3c_unused_{}", std::process::id()));
        let mut cache = ProofCache::load(&dir.to_string_lossy());
        let (_, report) = Verifier::new(&program)
            .with_cap_policy(policy)
            .verify_modular_generics(&mut cache, false);
        report.diagnostics
    };
    let over = |d: &[Diagnostic]| {
        d.iter()
            .any(|x| x.code == "E_CAP_BUDGET_EXCEEDED" && x.function == "f")
    };
    for app in [
        "struct A<T> { g: G<T> }\nfn f<T>(own h: A<T>) -> i64 { ret 1; }",
        "enum O<T> { Some(G<T>), None }\nfn f<T>(own o: O<T>) -> i64 { ret 1; }",
        "fn f<T>(own h: H<T>) -> i64 { ret 1; }",
        "fn f<T>(own h: [H<T>; 2]) -> i64 { ret 1; }",
        "fn f<T>(own v: T) -> i64 eff { io } { log::<T>(v); ret 1; }",
    ] {
        let denied = run(app, &[]);
        assert!(over(&denied), "{app}\n{:?}", summary(&denied));
        let allowed = run(app, &["io"]);
        assert!(!over(&allowed), "{app}\n{:?}", summary(&allowed));
    }
    let plain = run("fn f<T>(view h: H<T>) -> i64 { ret 1; }", &[]);
    assert!(!over(&plain), "{:?}", summary(&plain));
}
