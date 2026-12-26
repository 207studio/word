use std::fs;
use std::path::Path;

use word_ast::ast::{ExprKind, StmtKind};

use crate::dce::eliminate_dead_code;
use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::{find_std_root, PkgError, PkgErrorCode};

fn package(name: &str, extra: &str) -> String {
    format!("[package]\nname = \"{name}\"\n{extra}")
}

const DEF: &str = r#"
pub opaque struct Inner { cap: i64, len: i64 }
inv len >= 0 && len <= cap

pub struct Res { id: i64 }
drop Res(own self) { }

pub opaque struct Vecish { buf: Inner, res: Res }
pub opaque struct Gen<T> { item: T, cap: i64 }
pub struct Holder { inner: Inner }
pub enum Maybe<T> { Nothing, Just(T) }

pub fn inner_new() -> Inner { ret Inner { cap: 4, len: 0 } }
pub fn vecish_new() -> Vecish { ret Vecish { buf: inner_new(), res: Res { id: 1 } } }
pub fn gen_new<T>(own v: T) -> Gen<T> { ret Gen<T> { item: v, cap: 1 } }
pub fn cap_of(view x: Inner) -> i64 { ret x.cap }
pub fn res_id(view r: Res) -> i64 { ret r.id }
pub fn take_res(own r: Res) -> i64 { ret r.id }
pub fn grow(inout x: Inner) { x.cap = x.cap + 1; }
pub fn bump(inout n: i64) { n = n + 1; }
pub fn maybe_inner() -> Maybe<Inner> { ret Maybe<Inner>::Just(inner_new()) }
"#;

fn opaque_workspace(label: &str, app: &str) -> Result<ResolvedWorkspace, PkgError> {
    let td = TempDir::new(label);
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/def/Word.toml", &package("def", ""));
    td.write("crates/def/src/lib.word", DEF);
    td.write(
        "crates/app/Word.toml",
        &package("app", "deps = [\"def\"]\n"),
    );
    let src = format!("use def::*;\n{app}\nfn main() -> i64 {{ ret 0 }}\n");
    td.write("crates/app/src/main.word", &src);
    ResolvedWorkspace::load(td.path())
}

#[test]
fn opaque_reads_and_public_operations_are_allowed() {
    let ws = opaque_workspace(
        "opaque_ok",
        r#"
struct Mine { inner: Inner, n: i64 }
fn read(view v: Vecish) -> i64 { ret v.buf.cap + cap_of(v.buf) + res_id(v.res) }
fn own_wrapper(inout m: Mine) {
    m.n = m.inner.cap;
    m.inner = inner_new();
    grow(m.inner);
}
fn copy_out(view v: Vecish) -> i64 {
    let copy: Inner = v.buf;
    ret copy.len
}
fn through_generic(view g: Gen<i64>) -> i64 { ret g.cap + g.item }
"#,
    );
    ws.unwrap();
}

#[test]
fn opaque_mutation_outside_the_defining_crate_is_rejected() {
    let cases = [
        (
            "literal",
            "fn f() -> Inner { ret Inner { cap: 1, len: 9 } }",
        ),
        (
            "generic_literal",
            "fn f() -> i64 { let g = Gen<i64> { item: 1, cap: 1 }; ret g.cap }",
        ),
        ("field_assign", "fn f(inout x: Inner) { x.cap = 0; }"),
        ("nested_assign", "fn f(inout v: Vecish) { v.buf.cap = 1; }"),
        (
            "through_wrapper",
            "fn f(inout h: Holder) { h.inner.len = 9; }",
        ),
        ("generic_assign", "fn f(inout g: Gen<i64>) { g.cap = 1; }"),
        ("type_param_assign", "fn f<T>(inout x: T) { x.cap = 1; }"),
        ("inout_field", "fn f(inout x: Inner) { bump(x.cap); }"),
        ("inout_nested", "fn f(inout v: Vecish) { grow(v.buf); }"),
        ("move_let", "fn f(own v: Vecish) { let r = v.res; }"),
        (
            "move_arg",
            "fn f(own v: Vecish) -> i64 { ret take_res(v.res) }",
        ),
        ("move_ret", "fn f(own v: Vecish) -> Res { ret v.res }"),
        (
            "inferred_local",
            "fn f() { let x = inner_new(); x.cap = 0; }",
        ),
        (
            "match_binding",
            "fn f() { match maybe_inner() { Maybe::Just(x) => { x.cap = 0; }, _ => { } } }",
        ),
        (
            "default_value",
            "struct D { inner: Inner = Inner { cap: 0, len: 1 } }",
        ),
        (
            "extern_forge",
            "extern \"C\" fn forge() -> Inner eff {ffi};",
        ),
    ];
    for (label, body) in cases {
        let err = opaque_workspace(label, body).map(|_| ()).expect_err(label);
        assert_eq!(err.code, PkgErrorCode::OpaqueViolation, "{label}: {err}");
        assert_eq!(err.crate_name.as_deref(), Some("app"), "{label}");
        assert!(err.line.is_some(), "{label}");
        assert!(err.to_string().contains("E_OPAQUE"), "{label}: {err}");
    }
}

fn write_std(td: &TempDir) {
    td.write(
        "std/word-std/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    td.write(
        "std/word-std/crates/std-core/Word.toml",
        &package("std-core", ""),
    );
    td.write(
        "std/word-std/crates/std-core/src/lib.word",
        "pub fn one() -> i64 { ret 1 }\n",
    );
    td.write(
        "std/word-std/crates/std-alloc/Word.toml",
        &package(
            "std-alloc",
            "deps = [\"std-core\"]\nallowed_effects = [\"mem\", \"raw_mem\"]\nsealed_effects = [\"raw_mem\"]\n",
        ),
    );
    td.write(
        "std/word-std/crates/std-alloc/src/lib.word",
        "use std_core::one;\npub fn two() -> i64 { ret one() + one() }\n",
    );
}

#[test]
fn std_dependencies_are_loaded_transitively_and_their_seals_trusted() {
    let td = TempDir::new("std_lookup");
    write_std(&td);
    td.write("app/Word.toml", &package("app", "deps = [\"std-alloc\"]\n"));
    td.write(
        "app/src/main.word",
        "fn main() -> i64 { ret std_alloc::two() }\n",
    );
    let app = td.path().join("app");
    let std_root = td.path().join("std/word-std");

    let err = ResolvedWorkspace::load(&app).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::DepMissing);

    let ws = ResolvedWorkspace::load_for_target(&app, "linux-x64", Some(&std_root)).unwrap();
    assert_eq!(ws.graph.topo_order, ["std-core", "std-alloc", "app"]);
    assert!(ws.graph.crates["std-alloc"]
        .sealed_effects
        .contains("raw_mem"));
    let paths: Vec<&str> = (0..)
        .map_while(|id| ws.source_map.get(id).map(|(_, p)| p))
        .collect();
    assert!(paths
        .iter()
        .any(|p| p.ends_with("std/word-std/crates/std-core/src/lib.word")));
    ws.linked_program_with_dce("app", "linux-x64").unwrap();

    ResolvedWorkspace::load_for_target(&std_root, "linux-x64", Some(&std_root)).unwrap();
}

#[test]
fn workspace_seals_require_the_root_manifest_to_trust_them() {
    let td = TempDir::new("seal_untrusted");
    let sealed = "allowed_effects = [\"raw_mem\"]\nsealed_effects = [\"raw_mem\"]\n";
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/evil/Word.toml", &package("evil", sealed));
    td.write("crates/evil/src/lib.word", "pub fn f() -> i64 { ret 0 }\n");
    let std_root = td.path().join("elsewhere");
    fs::create_dir_all(std_root.join("crates")).unwrap();

    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::SealUntrusted);
    assert_eq!(err.crate_name.as_deref(), Some("evil"));
    let err =
        ResolvedWorkspace::load_for_target(td.path(), "linux-x64", Some(&std_root)).unwrap_err();
    assert_eq!(err.code.as_str(), "E_SEAL_UNTRUSTED");

    td.write(
        "crates/evil/Word.toml",
        &format!(
            "[workspace]\nmembers = []\ntrusted_seals = [\"evil\"]\n{}",
            package("evil", sealed)
        ),
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::SealUntrusted);

    td.write(
        "Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\ntrusted_seals = [\"evil\"]\n",
    );
    ResolvedWorkspace::load(td.path()).unwrap();
}

#[test]
fn invalid_seal_lists_are_manifest_errors() {
    for (label, extra) in [
        (
            "seal_io",
            "allowed_effects = [\"io\"]\nsealed_effects = [\"io\"]\n",
        ),
        (
            "seal_diverge",
            "allowed_effects = [\"diverge\"]\nsealed_effects = [\"diverge\"]\n",
        ),
        (
            "seal_block",
            "allowed_effects = [\"block\"]\nsealed_effects = [\"block\"]\n",
        ),
        (
            "seal_unbudgeted",
            "allowed_effects = []\nsealed_effects = [\"ffi\"]\n",
        ),
        ("seal_no_budget", "sealed_effects = [\"sync\"]\n"),
    ] {
        let td = TempDir::new(label);
        td.write("Word.toml", &package("p", extra));
        td.write("src/lib.word", "pub fn f() -> i64 { ret 0 }\n");
        let err = ResolvedWorkspace::load(td.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestParse, "{label}");
    }
}

#[test]
fn a_workspace_crate_cannot_shadow_a_dependency_of_a_std_crate() {
    let td = TempDir::new("std_shadow");
    write_std(&td);
    td.write("ws/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("ws/crates/std-core/Word.toml", &package("std-core", ""));
    td.write(
        "ws/crates/std-core/src/lib.word",
        "pub fn one() -> i64 { ret 9 }\n",
    );
    td.write(
        "ws/crates/app/Word.toml",
        &package("app", "deps = [\"std-alloc\"]\n"),
    );
    td.write(
        "ws/crates/app/src/main.word",
        "fn main() -> i64 { ret 0 }\n",
    );
    let err = ResolvedWorkspace::load_for_target(
        &td.path().join("ws"),
        "linux-x64",
        Some(&td.path().join("std/word-std")),
    )
    .unwrap_err();
    assert_eq!(err.code, PkgErrorCode::DepMissing, "{err}");
}

#[test]
fn single_file_programs_use_std_crates() {
    let td = TempDir::new("single_file");
    write_std(&td);
    let std_root = td.path().join("std/word-std");
    td.write(
        "prog/main.word",
        "use std_alloc::two;\nfn main() -> i64 { ret two() }\n",
    );
    td.write("prog/neighbour.word", "this is not parsed\n");
    let entry = td.path().join("prog/main.word");
    let ws = ResolvedWorkspace::from_single_file(&entry, "macos-arm64", &std_root).unwrap();
    assert_eq!(ws.graph.topo_order, ["std-core", "std-alloc", "root"]);
    assert_eq!(ws.crates["root"].kind, crate::CrateKind::Bin);
    assert_eq!(ws.crates["root"].allowed_effects, None);
    assert_eq!(ws.crates["root"].source_files.len(), 1);
    let linked = ws.linked_program("root", "macos-arm64").unwrap();
    assert!(linked.functions.iter().any(|f| f.name == "main"));

    td.write(
        "lib.word",
        "use std_core::one;\npub fn f() -> i64 { ret one() }\n",
    );
    let ws =
        ResolvedWorkspace::from_single_file(&td.path().join("lib.word"), "linux-x64", &std_root)
            .unwrap();
    assert_eq!(ws.crates["root"].kind, crate::CrateKind::Lib);

    for (label, src, code) in [
        (
            "import",
            "import \"other.word\"\nuse std_core::one;\nfn main() -> i64 { ret one() }\n",
            PkgErrorCode::InvalidEntry,
        ),
        (
            "unknown",
            "use std_nothing::one;\nfn main() -> i64 { ret one() }\n",
            PkgErrorCode::DepMissing,
        ),
    ] {
        td.write("bad.word", src);
        let err = ResolvedWorkspace::from_single_file(
            &td.path().join("bad.word"),
            "linux-x64",
            &std_root,
        )
        .unwrap_err();
        assert_eq!(err.code, code, "{label}: {err}");
    }
    let err = ResolvedWorkspace::from_single_file(&entry, "amiga", &std_root).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::TargetUnsupported);
}

#[test]
fn std_root_lookup_prefers_explicit_then_env_then_ancestors() {
    let td = TempDir::new("std_root");
    write_std(&td);
    fs::create_dir_all(td.path().join("a/b")).unwrap();
    let nested = td.path().join("a/b");
    let std_root = td.path().join("std/word-std");
    let canon = fs::canonicalize(&std_root).unwrap();
    std::env::remove_var("WORD_STD");
    assert_eq!(find_std_root(&nested, None), Some(canon));
    assert_eq!(
        find_std_root(&nested, Some(&std_root)),
        Some(std_root.clone())
    );
    assert_eq!(
        find_std_root(&nested, Some(Path::new("/nonexistent"))),
        None
    );
    std::env::set_var("WORD_STD", &std_root);
    assert_eq!(find_std_root(&nested, None), Some(std_root));
    std::env::set_var("WORD_STD", &nested);
    assert_eq!(find_std_root(&nested, None), None);
    std::env::remove_var("WORD_STD");
}

fn function_names(ws: &ResolvedWorkspace) -> Vec<String> {
    ws.crates["p"]
        .own_program
        .functions
        .iter()
        .map(|f| f.name.clone())
        .collect()
}

#[test]
fn per_target_entries_are_merged_for_their_target_only() {
    for common in ["entry = \"src/lib.word\"\n", ""] {
        let td = TempDir::new("per_target");
        let manifest = format!(
            "{}[target.linux-x64]\nentry = \"src/linux.word\"\n[target.macos-arm64]\nentry = \"src/mac.word\"\n",
            package("p", common)
        );
        td.write("Word.toml", &manifest);
        td.write("src/lib.word", "pub fn common() -> i64 { ret 0 }\n");
        td.write("src/linux.word", "pub fn os_flag() -> i64 { ret 64 }\n");
        td.write("src/mac.word", "pub fn os_flag() -> i64 { ret 512 }\n");

        let linux = ResolvedWorkspace::load(td.path()).unwrap();
        let mac = ResolvedWorkspace::load_for_target(td.path(), "macos-arm64", None).unwrap();
        let wasm = ResolvedWorkspace::load_for_target(td.path(), "wasm32", None).unwrap();
        assert_eq!(function_names(&linux).len(), 2);
        assert_eq!(function_names(&mac).len(), 2);
        assert_eq!(function_names(&wasm).len(), 1);
        assert_ne!(
            linux.crates["p"].crate_abi_hash,
            wasm.crates["p"].crate_abi_hash
        );
        assert!(mac.crates["p"].source_files[1].1.ends_with("src/mac.word"));
        let err = linux.linked_program("p", "macos-arm64").unwrap_err();
        assert_eq!(err.code, PkgErrorCode::TargetUnsupported);
    }
}

#[test]
fn bad_target_sections_are_rejected() {
    for (label, section) in [
        ("unknown", "[target.amiga]\nentry = \"src/a.word\"\n"),
        ("parent", "[target.linux-x64]\nentry = \"../a.word\"\n"),
        ("absolute", "[target.linux-x64]\nentry = \"/tmp/a.word\"\n"),
        (
            "key",
            "[target.linux-x64]\nentry = \"src/a.word\"\nflags = \"x\"\n",
        ),
        ("empty", "[target.linux-x64]\n"),
    ] {
        let td = TempDir::new(label);
        td.write("Word.toml", &format!("{}{section}", package("p", "")));
        td.write("src/lib.word", "pub fn f() -> i64 { ret 0 }\n");
        let err = ResolvedWorkspace::load(td.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestParse, "{label}: {err}");
    }
}

#[test]
fn invariants_intrinsic_type_args_and_spawn_targets_are_resolved_and_kept() {
    let td = TempDir::new("resolve_p3");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", &package("dep", ""));
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub const LIMIT: i64 = 8
pub opaque struct Bounded { n: i64 }
inv n <= LIMIT
pub struct Guard { id: i64 }
drop Guard(own self) { }
pub fn worker(x: i64) -> i64 { ret x }
pub fn unused() -> i64 { ret 0 }
"#,
    );
    td.write(
        "crates/app/Word.toml",
        &package("app", "deps = [\"dep\"]\n"),
    );
    td.write(
        "crates/app/src/main.word",
        r#"
use dep::{Bounded, Guard, worker};
fn size(view b: Bounded) -> i64 { ret b.n + mem.size_of::<Guard>() }
fn keep(inout n: i64) eff {thread, mem} ens n == old(n) {
    let a = thread.spawn(worker, 1);
    let b = thread.spawn(dep::worker, 2);
    let x: i64 = thread.join(a);
    let y: i64 = thread.join(b);
}
fn main() -> i64 eff {thread, mem} {
    let n: i64 = 0;
    keep(n);
    ret mem.size_of::<Guard>()
}
"#,
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let bounded = &ws.crates["dep"].own_program.structs[0];
    let inv = format!("{:?}", bounded.invariants);
    assert!(inv.contains("dep") && inv.contains("LIMIT"), "{inv}");

    let worker = ws.crates["dep"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name.ends_with("worker"))
        .unwrap()
        .name
        .clone();
    let app = &ws.crates["app"].own_program;
    let keep = app
        .functions
        .iter()
        .find(|f| f.name.ends_with("keep"))
        .unwrap();
    let spawned: Vec<String> = keep
        .body
        .iter()
        .filter_map(|s| match &s.kind {
            StmtKind::Let { value, .. } => match &value.kind {
                ExprKind::Call { callee, args, .. } if callee == "thread.spawn" => {
                    match &args[0].kind {
                        ExprKind::Var(name) => Some(name.clone()),
                        _ => None,
                    }
                }
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(spawned, [worker.clone(), worker.clone()]);

    let mut linked = ws.linked_program("app", "linux-x64").unwrap();
    eliminate_dead_code(&mut linked, &["main"]);
    assert!(linked.functions.iter().any(|f| f.name == worker));
    assert!(!linked.functions.iter().any(|f| f.name.ends_with("unused")));
    assert_eq!(linked.drops.len(), 1);
    assert!(linked.structs.iter().any(|s| s.name.ends_with("Guard")));
}

#[test]
fn projections_resolve_across_crates() {
    let td = TempDir::new("projection");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", &package("dep", ""));
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub struct Cell { v: i64 }
pub struct Pair { a: Cell }
pub fn first(view p: Pair) -> view Cell { ret p.a }
"#,
    );
    td.write(
        "crates/app/Word.toml",
        &package("app", "deps = [\"dep\"]\n"),
    );
    td.write(
        "crates/app/src/main.word",
        "use dep::{Pair, first};\nfn read(view p: Pair) -> i64 { ret first(p).v }\nfn main() -> i64 { ret 0 }\n",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let stub = ws.crates["app"]
        .verify_program
        .functions
        .iter()
        .find(|f| f.name.ends_with("first"))
        .unwrap();
    assert_eq!(stub.ret_ownership, word_ast::ast::Ownership::View);
}
