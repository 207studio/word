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
        "use a::*\ntype S = i64{0..LIMIT}",
        "type S = i64{0..a::LIMIT}",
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

#[test]
fn imported_range_alias_keeps_each_origin_through_linking() {
    use word_ast::{BinOp, ExprKind, RefinementLifetime, StmtKind, Subject, Type};

    let ws = load("range_reexport", &[
        ("limits", "", "pub const v: i64 = 42\npub type Small = i64{0..v}"),
        ("api", "\"limits\"", "use limits::Small\npub type Positive = Small{v > 0}"),
        ("app", "\"api\"", "use api::*\nfn check(v: i64, x: Positive{1..=v}) -> api::Positive { let y: Positive = x; ret y; }\nfn main() -> i64 { ret check(3, 1); }"),
    ]).unwrap();
    let (linked, _) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    let written = |key: &word_ast::NodeKey| {
        let file = key.source_item.0;
        let range = ws.source_map.origins(file).unwrap().range(key).unwrap();
        ws.source_map.snapshot(file).unwrap().slice(range).unwrap()
    };
    for program in [&ws.crates["app"].verify_program, &linked] {
        let f = program
            .functions
            .iter()
            .find(|f| f.name.ends_with("check"))
            .unwrap();
        assert_eq!(f.params[1].ty, Type::I64);
        let ExprKind::BinOp(BinOp::And, alias, local) =
            &f.params[1].refinement.as_ref().unwrap().kind
        else {
            panic!()
        };
        let direct = local.range_spec().unwrap();
        assert_eq!(direct.subject, Subject::Param(()));
        assert_eq!(direct.upper.to_source(), "v");
        assert_eq!(written(&direct.origin), "{1..=v}");
        let StmtKind::Let {
            refinement: Some(binding),
            ..
        } = &f.body[0].kind
        else {
            panic!()
        };
        for term in [alias.as_ref(), binding, f.ret_refinement.as_ref().unwrap()] {
            let ExprKind::BinOp(BinOp::And, range, predicate) = &term.kind else {
                panic!()
            };
            let spec = range.range_spec().unwrap();
            assert_eq!(spec.subject, Subject::AliasParam);
            assert_eq!(spec.upper.to_source(), "42");
            assert_eq!(written(&spec.origin), "{0..v}");
            assert_eq!(predicate.to_source(), "(v > 0)");
        }
    }
    let hir = word_hir::build_hir(&linked);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    let f = hir.fns.iter().find(|f| f.name.ends_with("check")).unwrap();
    let subject = Subject::Param(f.params[1].local);
    let key = hir.refinements.key(f.def_id, subject).unwrap();
    let sites = hir.refinements.get(key).unwrap();
    assert_eq!(sites.len(), 3);
    assert!(sites.iter().all(|site| site.subject == subject));
    use RefinementLifetime::{Once, Persistent};
    assert_eq!(
        sites.iter().map(|s| s.lifetime).collect::<Vec<_>>(),
        [Persistent, Once, Persistent]
    );
    assert_eq!(
        sites
            .iter()
            .flat_map(|s| &s.bound_nodes)
            .map(written)
            .collect::<Vec<_>>(),
        ["0", "v", "1", "v"]
    );
}

#[test]
fn imported_range_constants_and_local_v_do_not_capture_each_other() {
    let ws = load("range_const", &[
        ("bounds", "", "pub const v: i64 = 10"),
        ("app", "\"bounds\"", "use bounds::v\nfn a(x: i64{0..v}) {}\nfn b(view v: Slice<i64>, x: i64{0..v.len}, y: i64{0..bounds::v}) {}\nfn main() -> i64 { ret 0; }"),
    ]).unwrap();
    let funcs = &ws.crates["app"].own_program.functions;
    let upper = |name: &str, i: usize| {
        let f = funcs.iter().find(|f| f.name.ends_with(name)).unwrap();
        f.params[i]
            .refinement
            .as_ref()
            .unwrap()
            .range_spec()
            .unwrap()
            .upper
            .to_source()
    };
    assert_eq!(upper("a", 0), "bounds__v");
    assert_eq!(upper("b", 1), "v.len");
    assert_eq!(upper("b", 2), "bounds__v");
}

#[test]
fn imported_range_alias_cannot_be_erased_by_a_type_only_position() {
    let ws = load(
        "range_field_alias",
        &[
            ("a", "", "pub type Limit = u64{0..=18446744073709551615}"),
            (
                "app",
                "\"a\"",
                "use a::Limit\nstruct Boxed { value: Limit }\nfn main() -> i64 { ret 0; }",
            ),
        ],
    )
    .unwrap();
    let p = &ws.crates["app"].verify_program;
    let field = &p.structs[0];
    let range = field.field_ranges[0]
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap();
    assert_eq!(range.upper.to_source(), u64::MAX.to_string());
    assert!(range.upper_closed);
    let hir = word_hir::build_hir(p);
    hir.validate_structure(p).unwrap();
    hir.validate_complete().unwrap();
    for (i, decl) in [
        "fn g(x: [a::Limit; 2]) {}",
        "fn g(x: Slice<Limit>) {}",
        "struct Wrapper<T> { value: T } fn g(x: Wrapper<Limit>) {}",
    ]
    .iter()
    .enumerate()
    {
        let app = format!("use a::Limit\n{decl}\nfn main() -> i64 {{ ret 0; }}");
        let err = load(
            &format!("range_erasure_{i}"),
            &[
                ("a", "", "pub type Limit = u64{0..=18446744073709551615}"),
                ("app", "\"a\"", &app),
            ],
        )
        .unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ParseError, "{err:?}");
        assert_eq!(err.line, Some(2), "{err:?}");
        assert!(err.message.contains("refined type alias"), "{err:?}");
    }
}

#[test]
fn dce_distinguishes_a_range_dependency_from_the_predicate_subject() {
    use word_parse::{lexer::tokenize, parser::Parser};

    for (ty, kept) in [("i64{0..v}", 1), ("i64{v > 0}", 0)] {
        let src = format!("const v: i64 = 5\nfn main() -> i64 {{ let x: {ty} = 1; ret x; }}");
        let mut p = Parser::new(tokenize(&src).unwrap())
            .parse_program()
            .unwrap();
        crate::eliminate_dead_code(&mut p, &["main"]);
        assert_eq!(p.consts.len(), kept, "{ty}");
    }
}

#[test]
fn late_range_constants_bind_in_the_defining_file() {
    use word_ast::{BoundLit, ExprKind};
    let td = workspace("late_range", &[
        ("big", "", "pub const HALF: u64 = 1 << 63\npub const MAX: u64 = 9223372036854775807 * 2 + 1"),
        ("small", "", "pub const MAX: u64 = 3"),
        ("api", "\"big\", \"small\"", "use small::MAX\npub fn take(MAX: u64, n: Full) -> Full { ret n; }"),
        ("app", "\"api\"", "const MAX: u64 = 8\nfn f(x: api::Full) -> api::Full { ret x; }\nfn main() -> i64 { ret 0; }"),
    ]);
    td.write(
        "crates/api/src/types.word",
        "use big::MAX\npub type Full = u64{big::HALF..=MAX}",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let linked = ws.linked_program("app", "linux-x64").unwrap();
    let hir = word_hir::build_hir(&linked);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    for (suffix, i) in [("take", 1), ("__f", 0)] {
        let f = linked
            .functions
            .iter()
            .find(|f| f.name.ends_with(suffix))
            .unwrap();
        for r in [&f.params[i].refinement, &f.ret_refinement] {
            let spec = r.as_ref().unwrap().range_spec().unwrap();
            assert!(matches!(spec.lower.kind, ExprKind::SpecInt(BoundLit(n)) if n == 1_i128 << 63));
            assert!(
                matches!(spec.upper.kind, ExprKind::SpecInt(BoundLit(n)) if n == i128::from(u64::MAX)),
                "{spec:?}"
            );
        }
    }
    assert_eq!(
        hir.consts.get_i128("big", "big__MAX"),
        Some(i128::from(u64::MAX))
    );
}

#[test]
fn a_computed_bound_cannot_overflow_u64() {
    let error = load("wide_overflow", &[("app", "", "const END: u64 = 9223372036854775807 * 2 + 2\ntype Limit = u64{0..END}\nfn main() -> i64 { ret 0; }")]).unwrap_err();
    assert_eq!(error.code, PkgErrorCode::ConstEval, "{error:?}");
    assert_eq!(error.line, Some(1));
}

#[test]
fn indexed_field_store_checks_opaque_elements_and_nested_fields() {
    let lib = "pub opaque struct Key { n:i64 } pub struct Row { key: Key }";
    for (ty, target) in [("Key", "n"), ("Row", "key.n")] {
        let app = format!(
            "use a::*; fn set(inout rows: Slice<{ty}>) {{ rows[0].{target} = 0; }} fn main() {{}}"
        );
        let result = load("indexed_opaque", &[("a", "", lib), ("app", "\"a\"", &app)]);
        assert_eq!(
            result.err().map(|e| e.code),
            Some(PkgErrorCode::OpaqueViolation)
        );
    }
}

#[test]
fn package_linking_keeps_wide_tables_and_nested_store_dependencies() {
    let lib = "pub const TABLE: [u64; 2] = [0,18446744073709551615];
        pub fn offset() -> i64 {ret 1;}";
    let app="use a::*;
        struct Grid { data: [[u64; 2]; 1] }
        fn set(inout g: Grid) {g.data[0][offset()] = TABLE[1];}
        fn main() -> i64 { let g = Grid { data: [TABLE] }; set(g); ret bits_u64_to_i64(g.data[0][1]); }";
    let ws = load("wide_table", &[("a", "", lib), ("app", "\"a\"", app)]).unwrap();
    let linked = assert_linked_matches_verified(&ws, "app");
    assert!(linked.functions.iter().any(|f| f.name == "a__offset"));
    assert!(linked.consts.iter().any(|c|c.name=="a__TABLE" && matches!(&c.value.kind,word_ast::ExprKind::ArrayLit(elements) if matches!(elements[1].kind,word_ast::ExprKind::SpecInt(word_ast::BoundLit(n)) if n==i128::from(u64::MAX)))));
}

#[test]
fn opaque_fields_are_protected_through_nested_array_writes() {
    let lib = "pub opaque struct Key { bytes: [u8; 4] }";
    let app = "use a::*; fn set(inout keys: [Key; 2]) {keys[0].bytes[1] = 1;} fn main() {}";
    let err = load(
        "opaque_nested_array",
        &[("a", "", lib), ("app", "\"a\"", app)],
    )
    .unwrap_err();
    assert_eq!(err.code, PkgErrorCode::OpaqueViolation);
}
