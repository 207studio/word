use word_ast::ast::Program;

use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::{PkgError, PkgErrorCode};

pub(crate) fn load(
    label: &str,
    crates: &[(&str, &str, &str)],
) -> Result<ResolvedWorkspace, PkgError> {
    let td = workspace(label, crates);
    ResolvedWorkspace::load(td.path())
}

pub(crate) fn workspace(label: &str, crates: &[(&str, &str, &str)]) -> TempDir {
    let td = TempDir::new(label);
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    for (name, deps, src) in crates {
        let kind = if name.starts_with("app") {
            "bin"
        } else {
            "lib"
        };
        let file = if kind == "bin" { "main" } else { "lib" };
        td.write(
            &format!("crates/{name}/Word.toml"),
            &format!("[package]\nname = \"{name}\"\nkind = \"{kind}\"\ndeps = [{deps}]\n"),
        );
        td.write(&format!("crates/{name}/src/{file}.word"), src);
    }
    td
}

fn body(program: &Program, name: &str) -> String {
    let f = program
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    format!("{:?}", f.body)
}

fn assert_linked_matches_verified(ws: &ResolvedWorkspace, bin: &str) -> Program {
    let linked = ws.linked_program(bin, "linux-x64").unwrap();
    for rc in ws.crates.values() {
        for own in &rc.own_program.functions {
            if own.name == "main" || !linked.functions.iter().any(|f| f.name == own.name) {
                continue;
            }
            assert_eq!(
                body(&linked, &own.name),
                body(&rc.verify_program, &own.name),
                "{} differs between verification and linking",
                own.name
            );
        }
    }
    linked
}

const TOK: &str = "pub struct Tok { v: i64 }";
const PRIVATE_SIZE: &str = "use core::Tok\nfn size(view t: Tok) -> i64 ens ret == 1 { ret 1; }\npub fn go(view t: Tok) -> i64 ens ret == 1 { ret t.size(); }";
const USE_GO: &str =
    "use core::Tok\nuse lib::go\nfn main() -> i64 { let t = Tok { v: 5 }; ret go(t); }";

#[test]
fn linking_never_redispatches_to_methods_the_callee_crate_cannot_see() {
    let intruders = [
        ("inherent", "use core::Tok\nimpl Tok { pub fn size(view self) -> i64 { ret 42; } }"),
        (
            "iface",
            "use core::Tok\npub iface Sized2 { fn size(view self) -> i64; }\nimpl Sized2 for Tok { fn size(view self) -> i64 { ret 42; } }",
        ),
        (
            "effect",
            "use core::Tok\nimpl Tok { pub fn size(view self) -> i64 eff {io} { io.println(777); ret 42; } }",
        ),
    ];
    for (label, ext) in intruders {
        let ws = load(
            label,
            &[
                ("core", "", TOK),
                ("lib", "\"core\"", PRIVATE_SIZE),
                ("ext", "\"core\"", ext),
                ("app", "\"core\", \"lib\", \"ext\"", USE_GO),
            ],
        )
        .unwrap();
        let linked = assert_linked_matches_verified(&ws, "app");
        let go = body(&linked, "lib__go");
        assert!(
            go.contains("lib__size") && !go.contains("ext__"),
            "{label}: {go}"
        );
    }
}

#[test]
fn linking_keeps_primitive_method_resolution_of_the_defining_crate() {
    let ws = load(
        "prim",
        &[
            ("l", "", "fn bump(x: i64) -> i64 req x < 100 { ret x + 1; }\npub fn go(x: i64) -> i64 req x < 100 { ret x.bump(); }"),
            ("e", "", "impl i64 { pub fn bump(view self) -> i64 { ret 99; } }"),
            ("app", "\"l\", \"e\"", "use l::go\nfn main() -> i64 { ret go(1); }"),
        ],
    )
    .unwrap();
    let linked = assert_linked_matches_verified(&ws, "app");
    let go = body(&linked, "l__go");
    assert!(go.contains("l__bump") && !go.contains("e__"), "{go}");
}

#[test]
fn a_later_second_candidate_does_not_break_linking_of_verified_calls() {
    let ws = load(
        "link_ambig",
        &[
            ("core", "", "pub struct Tok { v: i64 }\nimpl Tok { pub fn size(view self) -> i64 { ret 1; } }"),
            ("lib", "\"core\"", "use core::Tok\npub fn go(view t: Tok) -> i64 { ret t.size(); }"),
            ("ext", "\"core\"", "use core::Tok\npub iface S { fn size(view self) -> i64; }\nimpl S for Tok { fn size(view self) -> i64 { ret 2; } }"),
            ("app", "\"core\", \"lib\", \"ext\"", USE_GO),
        ],
    )
    .unwrap();
    let linked = assert_linked_matches_verified(&ws, "app");
    let go = body(&linked, "lib__go");
    assert!(go.contains("core__") && !go.contains("ext__"), "{go}");
    ws.linked_program_with_dce("app", "linux-x64").unwrap();
}

#[test]
fn struct_default_constants_survive_per_crate_resolution_and_linking() {
    let ws = load(
        "defaults",
        &[
            ("k", "", "pub const N: i64 = 3;"),
            ("a", "\"k\"", "use k::N\npub struct A { x: i64 = N }\npub fn a() -> i64 { let v = A { }; ret v.x; }"),
            ("b", "\"k\"", "use k::N\npub struct B { x: i64 = N }\npub fn b() -> i64 { let v = B { }; ret v.x; }"),
            ("app", "\"a\", \"b\"", "use a::a\nuse b::b\nuse a::A\nfn main() -> i64 { let v = A { }; ret a() + b() + v.x; }"),
        ],
    )
    .unwrap();
    let linked = assert_linked_matches_verified(&ws, "app");
    let mut names: Vec<&str> = linked.consts.iter().map(|c| c.name.as_str()).collect();
    names.sort();
    let total = names.len();
    names.dedup();
    assert_eq!(
        total,
        names.len(),
        "duplicate consts after linking: {names:?}"
    );
}

#[test]
fn exported_c_functions_cannot_expose_foreign_opaque_structs() {
    const DEF: &str = "pub opaque struct Tok { lvl: i64 }\npub struct Wrap { tok: Tok }\npub fn mk() -> Tok { ret Tok { lvl: 0 }; }";
    let cases = [
        "pub extern \"C\" fn f(view t: Tok) -> i64 { ret t.lvl; }",
        "pub extern \"C\" fn f(inout t: Tok) -> i64 { ret 0; }",
        "pub extern \"C\" fn f(own t: Tok) -> i64 { ret 0; }",
        "pub extern \"C\" fn f() -> Tok { ret mk(); }",
        "pub extern \"C\" fn f(view t: Wrap) -> i64 { ret 0; }",
        "extern \"C\" fn f(view t: Tok) -> i64 eff { io };",
    ];
    for (i, case) in cases.iter().enumerate() {
        let src = format!("use def::*;\n{case}\nfn main() -> i64 {{ ret 0; }}");
        let err = load(
            &format!("ffi_opaque_{i}"),
            &[("def", "", DEF), ("app", "\"def\"", &src)],
        )
        .expect_err(case);
        assert_eq!(err.code, PkgErrorCode::OpaqueViolation, "{case}: {err:?}");
    }
    load(
        "ffi_opaque_local",
        &[(
            "app",
            "",
            "pub opaque struct Tok { lvl: i64 }\npub extern \"C\" fn f(view t: Tok) -> i64 { ret t.lvl; }\nfn main() -> i64 { ret 0; }",
        )],
    )
    .unwrap();
}

const SMALL: &str = "pub struct Token { v: i64 }\npub type Al = Token\npub const LIMIT: i64 = 10\npub type Small = i64{v < LIMIT}";

fn with_alias_dep(label: &str, app: &str) -> Result<ResolvedWorkspace, PkgError> {
    load(label, &[("a", "", SMALL), ("app", "\"a\"", app)])
}

#[test]
fn imported_refined_aliases_are_bound_in_the_defining_crate() {
    for (i, app) in [
        "use a::Small\nfn g(x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(5); }",
        "use a::*\nfn g(x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(5); }",
        "fn g(x: a::Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(5); }",
        "use a::Small\npub type Mine = Small\nfn main() -> i64 { let x: Mine = 5; ret x; }",
    ]
    .into_iter()
    .enumerate()
    {
        let ws = with_alias_dep(&format!("alias_ok_{i}"), app).unwrap();
        let linked = ws.linked_program("app", "linux-x64").unwrap();
        let checked = linked
            .functions
            .iter()
            .flat_map(|f| {
                f.params
                    .iter()
                    .filter_map(|p| p.refinement.as_ref())
                    .map(|r| r.to_source())
            })
            .chain([body(&linked, "main")])
            .collect::<Vec<_>>()
            .join(" ");
        assert!(!checked.contains("LIMIT"), "{app}: {checked}");
    }
}

#[test]
fn local_names_cannot_rebind_imported_aliases() {
    let cases = [
        "use a::Al\nstruct a__Token { v: i64, w: i64 }\nfn f(view x: Al) -> i64 { ret x.w; }\nfn main() -> i64 { ret 0; }",
        "use a::Small\nfn main() -> i64 { let a__LIMIT = 1000; let x: Small = 500; ret x; }",
        "use a::Small\nfn g(a__LIMIT: i64, x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret 0; }",
        "use a::Small\nconst a__LIMIT: i64 = 1000\nfn main() -> i64 { ret 0; }",
    ];
    for (i, app) in cases.into_iter().enumerate() {
        let err = with_alias_dep(&format!("alias_capture_{i}"), app).expect_err(app);
        assert_eq!(err.code, PkgErrorCode::DuplicateSymbol, "{app}: {err:?}");
        assert!(err.message.contains("is reserved"), "{err:?}");
    }
}

#[test]
fn reverse_ordered_alias_chains_resolve_quickly_across_files() {
    let count = 1500;
    let chain: String = (1..=count)
        .rev()
        .map(|i| format!("type A{i} = A{}\n", i - 1))
        .collect();
    let td = workspace(
        "alias_chain",
        &[(
            "app",
            "",
            &format!("{chain}fn main() -> i64 {{ let x: A{count} = 1; ret x; }}"),
        )],
    );
    td.write("crates/app/src/base.word", "type A0 = i64\n");
    let started = std::time::Instant::now();
    ResolvedWorkspace::load(td.path()).unwrap();
    assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
}

#[test]
fn alias_cycles_are_still_rejected() {
    let err = load(
        "alias_cycle",
        &[(
            "app",
            "",
            "type A = B\ntype B = A\nfn main() -> i64 { let x: A = 1; ret x; }",
        )],
    )
    .expect_err("cycle");
    assert_eq!(err.code, PkgErrorCode::ParseError, "{err:?}");
}

#[test]
fn deeply_nested_impl_targets_are_diagnosed_without_recursing() {
    let depth = 200_000;
    let src = format!(
        "impl {}i64{} {{ fn f(view self) -> i64 {{ ret 0; }} }}\nfn main() -> i64 {{ ret 0; }}",
        "[".repeat(depth),
        "]".repeat(depth)
    );
    let generic = format!(
        "impl {}i64{} {{ fn f(view self) -> i64 {{ ret 0; }} }}\nfn main() -> i64 {{ ret 0; }}",
        "Box<".repeat(depth),
        "> ".repeat(depth)
    );
    for (label, src) in [("nest_array", src), ("nest_generic", generic)] {
        let err = load(label, &[("app", "", &src)]).expect_err(label);
        assert_eq!(err.code, PkgErrorCode::ParseError, "{label}: {err:?}");
    }
}

#[cfg(unix)]
#[test]
fn symlinked_source_directories_are_walked_once() {
    let td = workspace(
        "symlink_bomb",
        &[("app", "", "fn main() -> i64 { ret 0; }")],
    );
    td.write(
        "crates/app/src/sub/extra.word",
        "fn extra() -> i64 { ret 1; }",
    );
    let src = td.path().join("crates/app/src");
    std::os::unix::fs::symlink(".", src.join("a")).unwrap();
    std::os::unix::fs::symlink(".", src.join("b")).unwrap();
    std::os::unix::fs::symlink("sub", src.join("again")).unwrap();
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    assert_eq!(ws.crates["app"].source_files.len(), 2);
}

#[test]
fn a_path_head_naming_both_a_crate_and_a_type_is_ambiguous() {
    const DEP: &str = "pub fn mk() -> i64 { ret 99; }\npub const Unit2: i64 = 7;";
    let cases = [
        "struct Tok { v: i64 }\nimpl Tok { fn mk() -> i64 { ret 1; } }\nfn main() -> i64 { ret Tok::mk(); }",
        "enum Tok { Unit2 }\nfn main() -> i64 { let x = Tok::Unit2; ret 0; }",
        "use other::Tok\nfn main() -> i64 { ret Tok::mk(); }",
    ];
    for (i, app) in cases.into_iter().enumerate() {
        let err = load(
            &format!("name_clash_{i}"),
            &[
                ("Tok", "", DEP),
                (
                    "other",
                    "",
                    "pub struct Tok { v: i64 }\nimpl Tok { pub fn mk() -> i64 { ret 1; } }",
                ),
                ("app", "\"Tok\", \"other\"", app),
            ],
        )
        .expect_err(app);
        assert_eq!(err.code, PkgErrorCode::DuplicateSymbol, "{app}: {err:?}");
        assert!(
            err.message.contains("crate 'Tok'") && err.message.contains("type 'Tok'"),
            "{err:?}"
        );
    }
    load(
        "crate_path_without_clash",
        &[
            ("Tok", "", DEP),
            (
                "app",
                "\"Tok\"",
                "fn main() -> i64 { ret Tok::mk() + Tok::Unit2; }",
            ),
        ],
    )
    .unwrap();
}

const LIMIT_LIB: &[(&str, &str)] = &[
    ("consts.word", "pub const LIMIT: i64 = 10\n"),
    ("lib.word", "pub type Small = i64{v < LIMIT}\n"),
];

fn files(label: &str, a: &[(&str, &str)], app: &str) -> Result<ResolvedWorkspace, PkgError> {
    let td = workspace(label, &[("a", "", ""), ("app", "\"a\"", app)]);
    for (name, src) in a {
        td.write(&format!("crates/a/src/{name}"), src);
    }
    ResolvedWorkspace::load(td.path())
}

fn param_refinement(ws: &ResolvedWorkspace, krate: &str, suffix: &str) -> String {
    let f = ws.crates[krate]
        .own_program
        .functions
        .iter()
        .find(|f| f.name.ends_with(suffix))
        .unwrap();
    f.params[0].refinement.as_ref().unwrap().to_source()
}

#[test]
fn alias_refinement_binds_const_declared_in_another_file_of_a_dependency() {
    for arg in [5, 500] {
        let app = format!(
            "use a::Small\nfn g(x: Small) -> i64 {{ ret x; }}\nfn main() -> i64 {{ ret g({arg}); }}"
        );
        let ws = files(&format!("xfile_alias_{arg}"), LIMIT_LIB, &app).unwrap();
        assert_eq!(param_refinement(&ws, "app", "g"), "(v < 10)");
    }
}

#[test]
fn alias_refinement_binds_imported_const() {
    for (i, import) in ["use a::LIMIT", "use a::*"].into_iter().enumerate() {
        let app = format!(
            "{import}\ntype Small = i64{{v < LIMIT}}\nfn g(x: Small) -> i64 {{ ret x; }}\nfn main() -> i64 {{ ret g(5); }}"
        );
        let ws = files(&format!("xfile_import_{i}"), LIMIT_LIB, &app).unwrap();
        assert_eq!(param_refinement(&ws, "app", "g"), "(v < 10)");
    }
    let ws = files(
        "xfile_qualified",
        LIMIT_LIB,
        "type Small = i64{v < a::LIMIT}\nfn g(x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(5); }",
    )
    .unwrap();
    assert!(param_refinement(&ws, "app", "g").starts_with("(v < "));
}

#[test]
fn const_chains_fold_across_files_in_reverse_order() {
    let ws = files(
        "xfile_chain",
        &[
            ("a1.word", "pub type Small = i64{v < TOP}\n"),
            ("b.word", "pub const TOP: i64 = MID + 1\n"),
            ("c.word", "const MID: i64 = a::LOW + 1\n"),
            ("d.word", "const LOW: i64 = 5\n"),
        ],
        "use a::Small\nfn g(x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(5); }",
    )
    .unwrap();
    assert_eq!(param_refinement(&ws, "app", "g"), "(v < 7)");
}

#[test]
fn const_depending_on_a_dependency_const_binds_in_refinements() {
    let td = workspace(
        "xfile_dep_const",
        &[
            ("a", "", "pub const BASE: i64 = 4"),
            ("b", "\"a\"", "pub type Small = i64{v < TOP}"),
            (
                "app",
                "\"b\"",
                "use b::Small\nfn g(x: Small) -> i64 { ret x; }\nfn main() -> i64 { ret g(1); }",
            ),
        ],
    );
    td.write(
        "crates/b/src/top.word",
        "use a::BASE\npub const TOP: i64 = BASE * 2\n",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    assert_eq!(param_refinement(&ws, "app", "g"), "(v < 8)");
}

#[test]
fn each_file_folds_consts_under_its_own_imports() {
    let td = workspace(
        "xfile_scopes",
        &[
            ("a", "", "pub const N: i64 = 1"),
            ("b", "", "pub const N: i64 = 2"),
            (
                "app",
                "\"a\", \"b\"",
                "use a::N\nconst FROM_A: i64 = N\ntype Ta = i64{v < FROM_A}\nfn fa(x: Ta) -> i64 { ret x; }\nfn fb(x: Tb) -> i64 { ret x; }\nfn main() -> i64 { ret 0; }",
            ),
        ],
    );
    td.write(
        "crates/app/src/other.word",
        "use b::N\nconst FROM_B: i64 = N\ntype Tb = i64{v < FROM_B}\n",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    assert_eq!(param_refinement(&ws, "app", "fa"), "(v < 1)");
    assert_eq!(param_refinement(&ws, "app", "fb"), "(v < 2)");
}

#[test]
fn private_dependency_const_in_refinement_reports_visibility() {
    let cases = [
        "use a::LIMIT\ntype S = i64{v < LIMIT}",
        "use a::*\ntype S = i64{v < LIMIT}",
        "type S = i64{v < a::LIMIT}\nfn g(x: S) {}",
        "use a::*\nconst M: i64 = LIMIT\ntype S = i64{v < M}",
        "const M: i64 = a::LIMIT\ntype S = i64{v < M}",
    ];
    for (i, decls) in cases.into_iter().enumerate() {
        let app = format!("{decls}\nfn main() -> i64 {{ ret 0; }}");
        let err = files(
            &format!("xfile_private_{i}"),
            &[("lib.word", "const LIMIT: i64 = 10\n")],
            &app,
        )
        .expect_err(decls);
        assert_eq!(err.code, PkgErrorCode::VisibilityDenied, "{decls}: {err:?}");
    }
}
