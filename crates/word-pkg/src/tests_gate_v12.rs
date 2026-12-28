use std::fmt::Write;
use std::path::Path;
use std::time::{Duration, Instant};

use word_ast::ast::Program;
use word_ast::sourcemap::SourceMap;
use word_hir::{canonical_key, compute_summaries, FnSummary, MemorySource, SummaryStore};
use word_parse::lexer::tokenize_with_file;
use word_parse::parser::Parser;

use crate::resolve::alias_budget::{MAX_ALIAS_NODES, MAX_CRATE_ALIAS_NODES};
use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::tests_gate::load;
use crate::{reject_builtin_names, PkgError, PkgErrorCode};

const RESERVED: [&str; 7] = [
    "min",
    "max",
    "sat_sub",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "old",
];
const FAST: Duration = Duration::from_secs(5);

fn assert_reserved(
    result: Result<ResolvedWorkspace, PkgError>,
    name: &str,
    label: &str,
) -> PkgError {
    let err = result
        .err()
        .unwrap_or_else(|| panic!("{label}: `{name}` was accepted"));
    assert_eq!(err.code, PkgErrorCode::DuplicateSymbol, "{label}: {err}");
    assert!(
        err.message
            .contains(&format!("'{name}' is reserved by WORD")),
        "{label}: {}",
        err.message
    );
    assert!(err.line.is_some(), "{label}: no location");
    err
}

#[test]
fn builtin_names_cannot_be_declared_by_any_kind_of_free_function() {
    for name in RESERVED {
        let locals = [
            ("fn", format!("fn {name}(x: i64, y: i64) -> i64 {{ ret 42; }}\nfn main() -> i64 {{ ret 0; }}")),
            ("called", format!("fn {name}(x: i64) -> i64 {{ ret x; }}\nfn main() -> i64 {{ ret {name}(3); }}")),
            ("generic", format!("fn {name}<T>(x: T) -> T {{ ret x; }}\nfn main() -> i64 {{ ret 0; }}")),
            ("extern", format!("extern \"C\" fn {name}(x: i64) -> i64 eff {{ ffi }};\nfn main() -> i64 {{ ret 0; }}")),
            ("export", format!("pub extern \"C\" fn {name}(x: i64) -> i64 {{ ret x; }}\nfn main() -> i64 {{ ret 0; }}")),
        ];
        for (label, app) in locals {
            assert_reserved(load("builtin_local", &[("app", "", &app)]), name, label);
        }
        let dep = format!("pub fn {name}(x: i64, y: i64) -> i64 {{ ret 42; }}");
        let uses = [
            (
                "import",
                format!("use a::{name}\nfn main() -> i64 {{ ret {name}(3, 4); }}"),
            ),
            (
                "wildcard",
                format!("use a::*\nfn main() -> i64 {{ ret {name}(3, 4); }}"),
            ),
            (
                "qualified",
                format!("fn main() -> i64 {{ ret a::{name}(3, 4); }}"),
            ),
            ("unused", "fn main() -> i64 { ret 0; }".to_string()),
        ];
        for (label, app) in uses {
            let err = assert_reserved(
                load("builtin_dep", &[("a", "", &dep), ("app", "\"a\"", &app)]),
                name,
                label,
            );
            assert_eq!(err.crate_name.as_deref(), Some("a"), "{label}");
        }
    }
}

#[test]
fn importing_a_function_named_like_a_builtin_is_rejected_at_the_use() {
    let app = "use app::min\nfn min(x: i64, y: i64) -> i64 { ret 42; }\nfn main() -> i64 { ret min(3, 4); }";
    let err = assert_reserved(
        load("builtin_use", &[("app", "", app)]),
        "min",
        "self import",
    );
    assert!(
        err.message.starts_with("imported function"),
        "{}",
        err.message
    );
    assert_eq!(err.line, Some(1));
}

#[test]
fn builtin_names_stay_available_where_no_free_function_is_declared() {
    let dep = "pub struct Tok { v: i64 }
impl Tok { pub fn min(view self, y: i64) -> i64 { ret 42; } pub fn max() -> i64 { ret 7; } }
pub iface Clamp { fn sat_sub(view self, y: i64) -> i64; }
impl Clamp for Tok { fn sat_sub(view self, y: i64) -> i64 { ret self.v; } }
pub struct wrapping_add { v: i64 }";
    let app = "use a::{Tok, wrapping_add}
fn f(max: i64) -> i64 { let min = max; ret min(min, 3); }
fn main() -> i64 { let t = Tok { v: 1 }; let w = wrapping_add { v: 2 }; ret t.min(4) + Tok::max() + f(1) + w.v; }";
    let ws = load("builtin_ok", &[("a", "", dep), ("app", "\"a\"", app)]).unwrap();
    let names: Vec<&str> = ws.crates["a"]
        .own_program
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect();
    assert_eq!(names.len(), 3);
    for name in names {
        assert!(!word_hash::is_builtin_callee(name), "{name}");
    }
}

#[test]
fn a_local_receiver_can_share_a_name_with_an_intrinsic_namespace() {
    let dependency = "pub struct Buffer { n: i64 }
        impl Buffer { pub fn read(view self) -> i64 { ret self.n; } }";
    let source = "use a::Buffer
        fn main() -> i64 {
            let bits = Buffer { n: 42 };
            ret bits.read();
        }";
    load(
        "local_method",
        &[("a", "", dependency), ("app", "\"a\"", source)],
    )
    .unwrap();
    let bad = source.replace("bits.read()", "time.read()");
    let err = load(
        "missing_method",
        &[("a", "", dependency), ("app", "\"a\"", &bad)],
    )
    .unwrap_err();
    assert_eq!(err.code, PkgErrorCode::UnresolvedSymbol);
}

#[test]
fn dotted_builtin_names_cannot_be_written_as_declarations() {
    for name in ["mem.alloc", "io.println", "thread.spawn", "rt.trap"] {
        let app = format!("fn {name}(x: i64) -> i64 {{ ret x; }}\nfn main() -> i64 {{ ret 0; }}");
        let err = load("builtin_dotted", &[("app", "", &app)]).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ParseError, "{name}");
    }
}

#[test]
fn the_reserved_name_check_accepts_a_single_parsed_program() {
    let check = |src: &str| {
        let mut map = SourceMap::new();
        let file = map.add_file("", "one.word");
        let program = Parser::new_with_file(tokenize_with_file(src, file).unwrap(), file)
            .parse_program()
            .unwrap();
        reject_builtin_names(&program, "", &map)
    };
    let err = check("fn ok() -> i64 { ret 1; }\nfn max(x: i64) -> i64 { ret x; }").unwrap_err();
    assert_eq!(
        (err.code, err.line),
        (PkgErrorCode::DuplicateSymbol, Some(2))
    );
    assert_eq!(err.file.as_deref(), Some("one.word"));
    check("fn maxi(x: i64) -> i64 { ret max(x, 1); }").unwrap();
}

const BOX: &str = "pub struct Box<T> { v: T }\npub enum Opt<T> { Some(T), None }";
const GENERIC_IMPL: &str = "use k::*
impl<T> Box<T> { pub fn mk() -> i64 { ret 11; } pub fn s(view self) -> i64 { ret 11; } }
impl<T> Opt<T> { pub fn mk() -> i64 { ret 11; } }
pub fn go<T>() -> i64 { ret Box<T>::mk(); }
pub fn goi() -> i64 { ret Box<i64>::mk(); }";
const EXACT_IMPL: &str = "use k::*
impl Box<i64> { pub fn mk() -> i64 { ret 22; } pub fn s(view self) -> i64 { ret 22; } }
impl Opt<i64> { pub fn mk() -> i64 { ret 22; } }";

fn overlap(app: &str, deps: &str, y: &str) -> Result<ResolvedWorkspace, PkgError> {
    let app = format!("use k::*\n{app}");
    load(
        "overlap",
        &[
            ("k", "", BOX),
            ("x", "\"k\"", GENERIC_IMPL),
            ("y", "\"k\"", y),
            ("app", deps, &app),
        ],
    )
}

fn main_body(ws: &ResolvedWorkspace) -> String {
    let program = &ws.crates["app"].resolved_program;
    format!(
        "{:?}",
        program
            .functions
            .iter()
            .find(|f| f.name == "main")
            .unwrap()
            .body
    )
}

const ALL_DEPS: &str = "\"k\", \"x\", \"y\"";

#[test]
fn overlapping_associated_functions_of_two_crates_are_ambiguous_in_every_call_syntax() {
    let bind = "let b: Box<i64> = Box { v: 1 };";
    let calls = [
        (
            "path",
            "fn main() -> i64 { ret Box<i64>::mk(); }".to_string(),
        ),
        (
            "typed ufcs",
            format!("fn main() -> i64 {{ {bind} ret Box<i64>::s(b); }}"),
        ),
        (
            "bare ufcs",
            format!("fn main() -> i64 {{ {bind} ret Box::s(b); }}"),
        ),
        (
            "method",
            format!("fn main() -> i64 {{ {bind} ret b.s(); }}"),
        ),
        (
            "enum owner",
            "fn main() -> i64 { ret Opt<i64>::mk(); }".to_string(),
        ),
        (
            "contract",
            "fn f(x: i64) -> i64 req x == Box<i64>::mk() { ret x; }\nfn main() -> i64 { ret 0; }"
                .to_string(),
        ),
        (
            "nested",
            "fn main() -> i64 { if Box<i64>::mk() > 0 { ret 1; } ret 0; }".to_string(),
        ),
    ];
    for (label, app) in &calls {
        let err = overlap(app, ALL_DEPS, EXACT_IMPL)
            .err()
            .unwrap_or_else(|| panic!("{label}: resolved silently"));
        assert_eq!(err.code, PkgErrorCode::UnresolvedSymbol, "{label}: {err}");
        assert!(
            err.message.contains("ambiguous"),
            "{label}: {}",
            err.message
        );
        assert!(
            err.message.contains("x__") && err.message.contains("y__"),
            "{label}: {}",
            err.message
        );
    }
}

#[test]
fn two_exact_implementations_from_two_crates_are_ambiguous() {
    let exact = |v: i64| format!("use k::*\nimpl Box<i64> {{ pub fn mk() -> i64 {{ ret {v}; }} }}");
    let err = load(
        "overlap_exact",
        &[
            ("k", "", BOX),
            ("x", "\"k\"", &exact(11)),
            ("y", "\"k\"", &exact(22)),
            (
                "app",
                ALL_DEPS,
                "use k::*\nfn main() -> i64 { ret Box<i64>::mk(); }",
            ),
        ],
    )
    .unwrap_err();
    assert!(err.message.contains("ambiguous"), "{}", err.message);
}

#[test]
fn a_single_visible_implementation_keeps_resolving_to_its_own_crate() {
    let call = "fn main() -> i64 { ret Box<i64>::mk(); }";
    let x_only = overlap(call, "\"k\", \"x\"", EXACT_IMPL).unwrap();
    assert!(main_body(&x_only).contains("x__Box__m_mk"));
    let y_only = overlap(call, "\"k\", \"y\"", EXACT_IMPL).unwrap();
    assert!(main_body(&y_only).contains("\"y__"));

    let other_type = "use k::*\nimpl Box<bool> { pub fn mk() -> i64 { ret 22; } }";
    let disjoint = overlap(call, ALL_DEPS, other_type).unwrap();
    assert!(main_body(&disjoint).contains("x__Box__m_mk"));

    let private = "use k::*\nimpl Box<i64> { fn mk() -> i64 { ret 22; } }\npub fn use_it() -> i64 { ret Box<i64>::mk(); }";
    let hidden = overlap(call, ALL_DEPS, private).unwrap();
    assert!(main_body(&hidden).contains("x__Box__m_mk"));

    for call in [
        "fn main() -> i64 { ret x::go<i64>(); }",
        "fn main() -> i64 { ret x::goi(); }",
    ] {
        let ws = overlap(call, ALL_DEPS, EXACT_IMPL).unwrap();
        for f in ws.crates["x"]
            .resolved_program
            .functions
            .iter()
            .filter(|f| f.name.starts_with("x__go"))
        {
            assert!(
                format!("{:?}", f.body).contains("x__Box__m_mk"),
                "{}",
                f.name
            );
        }
        let linked = ws.linked_program("app", "linux-x64").unwrap();
        let goi = linked
            .functions
            .iter()
            .find(|f| f.name == "x__goi")
            .unwrap();
        assert!(!format!("{:?}", goi.body).contains("y__"));
    }
}

fn doubling(prefix: &str, levels: usize, leaf: &str, body: impl Fn(&str) -> String) -> String {
    let mut out = String::new();
    for i in 0..levels {
        writeln!(
            out,
            "pub type {prefix}{i} = {}",
            body(&format!("{prefix}{}", i + 1))
        )
        .unwrap();
    }
    writeln!(out, "pub type {prefix}{levels} = {leaf}").unwrap();
    out
}

fn pair(next: &str) -> String {
    format!("P<{next}, {next}>")
}

const PAIR: &str = "pub struct P<T, U> { a: T, b: U }\npub enum E<T, U> { L(T), R(U) }\npub struct Q<A, B, C, D> { a: A, b: B, c: C, d: D }\n";
const MAIN: &str = "fn main() -> i64 { ret 0; }\n";

fn assert_over_budget(label: &str, crates: &[(&str, &str, &str)], limit: usize) -> PkgError {
    let start = Instant::now();
    let err = load("alias_budget", crates)
        .err()
        .unwrap_or_else(|| panic!("{label}: accepted"));
    let took = start.elapsed();
    assert_eq!(err.code, PkgErrorCode::ParseError, "{label}: {err}");
    assert!(
        err.message.contains(&format!("({limit})")),
        "{label}: {}",
        err.message
    );
    assert!(
        err.line.is_some_and(|line| line > 0),
        "{label}: no location"
    );
    assert!(took < FAST, "{label}: {took:?}");
    err
}

#[test]
fn doubling_aliases_are_rejected_before_they_are_expanded() {
    let reversed = |src: String| src.lines().rev().collect::<Vec<_>>().join("\n") + "\n";
    let cases = [
        ("pair", doubling("A", 40, "i64", pair)),
        ("deep", doubling("A", 3000, "i64", pair)),
        ("reversed", reversed(doubling("A", 40, "i64", pair))),
        (
            "enum",
            doubling("A", 40, "bool", |n| format!("E<{n}, {n}>")),
        ),
        (
            "fan of four",
            doubling("A", 20, "i64", |n| format!("Q<{n}, {n}, {n}, {n}>")),
        ),
        (
            "array element",
            doubling("A", 40, "i64", |n| format!("P<[{n}; 2], Slice<{n}>>")),
        ),
        (
            "own crate path",
            doubling("A", 40, "i64", |n| format!("P<app::{n}, {n}>")),
        ),
        ("refined leaf", doubling("A", 40, "i64{v < 5}", pair)),
    ];
    for (label, aliases) in cases {
        let app = format!("{aliases}{PAIR}{MAIN}");
        assert_over_budget(label, &[("app", "", &app)], MAX_ALIAS_NODES);
    }
}

#[test]
fn doubling_that_continues_across_crates_is_counted_once_per_definition() {
    let base = format!("{}{PAIR}", doubling("A", 12, "i64", pair));
    for (label, import, leaf) in [
        ("explicit", "use a::{A0, P}\n", "A0"),
        ("wildcard", "use a::*\n", "A0"),
        ("qualified", "use a::P\n", "a::A0"),
    ] {
        let app = format!("{import}{}{MAIN}", doubling("B", 12, leaf, pair));
        let err = assert_over_budget(
            label,
            &[("a", "", &base), ("app", "\"a\"", &app)],
            MAX_ALIAS_NODES,
        );
        assert_eq!(err.crate_name.as_deref(), Some("app"), "{label}");
    }
}

#[test]
fn repeated_uses_of_a_large_alias_share_one_crate_budget() {
    let mut app = format!("{}{PAIR}{MAIN}", doubling("A", 14, "i64", pair));
    for i in 0..200 {
        writeln!(app, "fn f{i}(view x: A0) -> i64 {{ ret 0; }}").unwrap();
    }
    let err = assert_over_budget("uses", &[("app", "", &app)], MAX_CRATE_ALIAS_NODES);
    assert!(err.message.contains("'A0'"), "{}", err.message);
}

#[test]
fn ordinary_alias_graphs_keep_resolving() {
    let shared = format!(
        "{}{PAIR}fn f(view x: A0) -> i64 {{ ret 0; }}\n{MAIN}",
        doubling("A", 8, "i64", pair)
    );
    let chain = format!(
        "{}fn f(x: A0) -> i64 {{ ret x; }}\n{MAIN}",
        doubling("A", 3000, "i64{v < 5}", str::to_string)
    );
    let refined = format!(
        "{}{MAIN}",
        doubling("A", 30, "i64", |n| format!("{n}{{v < 9}}"))
    );
    let shadowing =
        format!("type A = i64\nfn g(A0: i64) -> i64 {{ let A1 = A0; ret A1; }}\n{MAIN}");
    for (label, app) in [
        ("shared", shared),
        ("chain", chain),
        ("refined", refined),
        ("values", shadowing),
    ] {
        load("alias_ok", &[("app", "", &app)]).unwrap_or_else(|e| panic!("{label}: {e}"));
    }
    let cycle = format!("type A = P<B, B>\ntype B = P<A, A>\n{PAIR}{MAIN}");
    let err = load("alias_cycle", &[("app", "", &cycle)]).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ParseError);
}

#[test]
fn files_that_do_not_mention_a_large_alias_do_not_pay_for_it() {
    let td = TempDir::new("alias_files");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/a/Word.toml",
        "[package]\nname = \"a\"\nkind = \"lib\"\n",
    );
    td.write(
        "crates/a/src/lib.word",
        &format!("{}{PAIR}", doubling("A", 15, "i64", pair)),
    );
    td.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"a\"]\n",
    );
    td.write("crates/app/src/main.word", MAIN);
    for i in 0..900 {
        td.write(
            &format!("crates/app/src/f{i}.word"),
            &format!("use a::*\nfn f{i}() -> i64 {{ ret {i}; }}\n"),
        );
    }
    let start = Instant::now();
    ResolvedWorkspace::load(td.path()).unwrap();
    assert!(start.elapsed() < FAST, "{:?}", start.elapsed());
}

fn summaries(ws: &ResolvedWorkspace, crate_name: &str) -> SummaryStore {
    compute_summaries(&ws.crates[crate_name].verify_program)
}

fn assert_dependents_see_upstream_summaries(ws: &ResolvedWorkspace) -> usize {
    let mut compared = 0;
    for (name, rc) in &ws.crates {
        let seen = summaries(ws, name);
        for dep in rc
            .verify_program
            .functions
            .iter()
            .map(|f| &f.crate_name)
            .filter(|c| *c != name)
        {
            assert!(ws.crates.contains_key(dep), "{dep}");
        }
        for upstream in ws.crates.keys().filter(|c| *c != name) {
            let own = summaries(ws, upstream);
            for f in rc
                .verify_program
                .functions
                .iter()
                .filter(|f| f.crate_name == *upstream)
            {
                let key = canonical_key(&f.crate_name, &f.name);
                assert_eq!(
                    seen.by_key[&key], own.by_key[&key],
                    "{key} as seen by {name}"
                );
                compared += 1;
            }
            for d in rc
                .verify_program
                .drops
                .iter()
                .filter(|d| d.crate_name == *upstream)
            {
                let suffix = format!("${}${}", d.crate_name, d.type_name);
                let of = |s: &SummaryStore| -> Vec<FnSummary> {
                    s.by_key
                        .iter()
                        .filter(|(k, _)| k.ends_with(&suffix))
                        .map(|(_, v)| v.clone())
                        .collect()
                };
                assert!(!of(&own).is_empty(), "{suffix}");
                assert_eq!(of(&seen), of(&own), "drop {suffix} as seen by {name}");
                compared += 1;
            }
        }
    }
    compared
}

const POINTERS: &str = "pub struct B { ptr: i64, cap: i64 }
pub struct D { p: i64 }
drop D(own self) eff { mem, raw_mem } { mem.free(self.p, 16); }
fn hidden(p: i64) -> i64 { ret p; }
pub fn id(p: i64) -> i64 { ret p; }
pub fn deep_id(n: i64, p: i64) -> i64 { if n > 0 { ret hidden(p + 0); } ret 0; }
pub fn fresh(p: i64) -> i64 { ret 7; }
pub fn st(inout b: B, p: i64) -> i64 { b.ptr = p; ret 0; }
pub fn wrap(p: i64) -> B { ret B { ptr: p, cap: 16 }; }
pub fn put(q: i64, p: i64) -> i64 eff { mem, raw_mem } { mem.store_i64(q, 0, p); ret 0; }
pub fn peek(p: i64) -> i64 eff { mem, raw_mem } { ret mem.load_i64(p, 0); }
pub fn kill(p: i64) -> i64 eff { mem, raw_mem } { mem.free(p, 16); ret 0; }
pub fn rec(n: i64, p: i64) -> i64 eff { diverge } { if n > 0 { ret rec(n - 1, p); } ret p; }";

const POINTER_CALLS: &str = "fn call_id(p: i64) -> i64 { ret id(p); }
fn call_deep(p: i64) -> i64 { ret deep_id(1, p); }
fn call_fresh(p: i64) -> i64 { ret fresh(p); }
fn call_st(inout b: B, p: i64) -> i64 { ret st(b, p); }
fn call_wrap(p: i64) -> B { ret wrap(p); }
fn call_put(q: i64, p: i64) -> i64 eff { mem, raw_mem } { ret put(q, p); }
fn call_peek(p: i64) -> i64 eff { mem, raw_mem } { ret peek(p); }
fn call_kill(p: i64) -> i64 eff { mem, raw_mem } { ret kill(p); }
fn call_rec(p: i64) -> i64 eff { diverge } { ret rec(3, p); }
fn free_returned(p: i64) -> i64 eff { mem, raw_mem } { let q = id(p); mem.free(q, 16); ret 0; }
fn free_stored(inout b: B, p: i64) -> i64 eff { mem, raw_mem } { let z = st(b, p); mem.free(b.ptr, 16); ret 0; }
fn take(own d: D) -> i64 eff { mem, raw_mem } { ret 0; }";

fn find<'a>(store: &'a SummaryStore, crate_name: &str, name: &str) -> &'a FnSummary {
    &store.by_key[&canonical_key(crate_name, name)]
}

#[test]
fn a_dependent_crate_sees_the_facts_of_the_real_upstream_body() {
    let app = format!("use lib::*\n{POINTER_CALLS}\n{MAIN}");
    let ws = load("prov", &[("lib", "", POINTERS), ("app", "\"lib\"", &app)]).unwrap();
    assert_eq!(assert_dependents_see_upstream_summaries(&ws), 11);

    let seen = summaries(&ws, "app");
    let lib = |name: &str| find(&seen, "lib", &format!("lib__{name}"));
    assert_eq!(lib("id").returns_params, [0].into());
    assert_eq!(lib("deep_id").returns_params, [1].into());
    assert!(lib("fresh").returns_params.is_empty());
    assert_eq!(lib("rec").returns_params, [1].into());
    assert_eq!(lib("st").param_stores[&(0, "ptr".to_string())], [1].into());
    assert!(lib("put").memory.stores[&0].contains(&MemorySource::Param(1)));
    assert!(lib("peek").frees_params.is_empty());
    assert_eq!(lib("kill").frees_params, [0].into());

    let own = |name: &str| find(&seen, "app", &format!("app__{name}"));
    assert_eq!(own("call_id").returns_params, [0].into());
    assert_eq!(own("call_deep").returns_params, [0].into());
    assert!(own("call_fresh").returns_params.is_empty());
    assert_eq!(own("call_rec").returns_params, [0].into());
    assert_eq!(
        own("call_st").param_stores[&(0, "ptr".to_string())],
        [1].into()
    );
    assert!(own("call_put").memory.stores[&0].contains(&MemorySource::Param(1)));
    assert!(own("call_peek").frees_params.is_empty());
    assert_eq!(own("call_kill").frees_params, [0].into());
    assert!(own("free_returned").frees_params.contains(&0));
    assert!(own("free_stored").frees_params.contains(&1));
}

#[test]
fn cross_crate_summaries_equal_the_single_crate_ones() {
    let app = format!("use lib::*\n{POINTER_CALLS}\n{MAIN}");
    let split = load(
        "prov_split",
        &[("lib", "", POINTERS), ("app", "\"lib\"", &app)],
    )
    .unwrap();
    let joined = format!("{POINTERS}\n{POINTER_CALLS}\n{MAIN}");
    let single = load("prov_single", &[("app", "", &joined)]).unwrap();
    let (split, single) = (summaries(&split, "app"), summaries(&single, "app"));
    for name in POINTER_CALLS
        .lines()
        .filter_map(|l| l.strip_prefix("fn ")?.split('(').next())
    {
        let a = find(&split, "app", &format!("app__{name}"));
        let b = find(&single, "app", &format!("app__{name}"));
        assert_eq!(a, b, "{name}");
    }
}

#[test]
fn summaries_survive_a_chain_of_crates() {
    let ws = load(
        "prov_chain",
        &[
            (
                "low",
                "",
                "fn raw(p: i64) -> i64 { ret p; }\npub fn a(p: i64) -> i64 { ret raw(p); }",
            ),
            (
                "mid",
                "\"low\"",
                "pub fn b(p: i64) -> i64 { ret low::a(p) + 0; }",
            ),
            (
                "app",
                "\"mid\"",
                "fn c(p: i64) -> i64 { ret mid::b(p); }\nfn main() -> i64 { ret 0; }",
            ),
        ],
    )
    .unwrap();
    assert!(assert_dependents_see_upstream_summaries(&ws) >= 5);
    assert_eq!(
        find(&summaries(&ws, "app"), "app", "app__c").returns_params,
        [0].into()
    );
}

#[test]
fn carried_private_methods_never_become_candidates_of_the_dependent_crate() {
    let lib = "pub struct Tok { v: i64 }
impl Tok { fn size(view self) -> i64 { ret 1; } }
pub fn go(view t: Tok) -> i64 { ret t.size(); }";
    let call =
        "use lib::{Tok, go}\nfn main() -> i64 { let t = Tok { v: 5 }; ret t.size() + go(t); }";
    let err = load(
        "private_method",
        &[("lib", "", lib), ("app", "\"lib\"", call)],
    )
    .unwrap_err();
    assert_eq!(err.code, PkgErrorCode::UnresolvedSymbol, "{err}");

    let own = format!("{call}\nfn size(view t: Tok) -> i64 {{ ret 2; }}");
    let ws = load(
        "own_function",
        &[("lib", "", lib), ("app", "\"lib\"", &own)],
    )
    .unwrap();
    assert!(main_body(&ws).contains("app__size"));
}

fn std_workspace() -> ResolvedWorkspace {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    ResolvedWorkspace::load(&root).unwrap()
}

#[test]
fn every_std_crate_sees_the_upstream_summaries_of_its_dependencies() {
    let ws = std_workspace();
    assert!(assert_dependents_see_upstream_summaries(&ws) > 50);
    let bodiless: Vec<&str> = ws
        .crates
        .values()
        .flat_map(|rc| foreign_bodiless(&rc.verify_program, &rc.name, &ws))
        .collect();
    assert!(bodiless.is_empty(), "{bodiless:?}");
}

fn foreign_bodiless<'a>(program: &'a Program, own: &str, ws: &ResolvedWorkspace) -> Vec<&'a str> {
    program
        .functions
        .iter()
        .filter(|f| f.crate_name != own && f.body.is_empty())
        .filter(|f| {
            ws.crates[&f.crate_name]
                .resolved_program
                .functions
                .iter()
                .any(|o| o.name == f.name && !o.body.is_empty())
        })
        .map(|f| f.name.as_str())
        .collect()
}
