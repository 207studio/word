use std::collections::BTreeSet;

use word_ast::ast::{ExprKind, StmtKind};

use crate::manifest::parse_manifest;
use crate::resolve::ResolvedWorkspace;
use crate::test_support::{fn_names, two_crate_ws, TempDir};
use crate::PkgErrorCode;

const GENERIC_LIB: &str = r#"
pub enum Option<T> { None, Some(T) }
pub struct Pair<A, B> { a: A, b: B }
struct Secret { v: i64 }
const HIDDEN: i64 = 3
fn helper(x: i64) -> i64 { let s = Secret { v: x }; ret s.v + HIDDEN }
fn inner<T>(x: T) -> T { ret x }
fn unused(x: i64) -> i64 { ret x }
pub fn id<T>(x: T) -> T { let n: i64 = helper(1); let s = Secret { v: n }; ret inner::<T>(x) }
pub fn plain(x: i64) -> i64 { ret helper(x) }
"#;

#[test]
fn test_cross_crate_generics_resolve_and_carry_private_helpers() {
    let td = TempDir::new("generic_ws");
    two_crate_ws(
        &td,
        GENERIC_LIB,
        r#"
use dep::{Option, Pair, id}
fn wrap(p: Pair<u8, Option<i64>>) -> u8 { ret p.a }
fn main() -> i64 {
    let a = id(1);
    let b = dep::id::<i64>(a);
    let o: Option<i64> = Option::<i64>::Some(b);
    let p = dep::Pair<u8, i64> { a: 1, b: a as i64 };
    ret a + b
}
"#,
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let app = &ws.crates["app"];
    let wrap = &app.own_program.functions[0];
    assert_eq!(
        wrap.params[0].ty.display(),
        "dep__Pair<u8, dep__Option<i64>>"
    );

    let verify = &app.verify_program;
    let body_len = |name: &str| {
        verify
            .functions
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.body.len())
    };
    assert!(body_len("dep__id").unwrap() > 0);
    assert!(body_len("dep__inner").unwrap() > 0);
    assert_eq!(body_len("dep__helper"), Some(2));
    assert_eq!(body_len("dep__plain"), Some(1));
    assert_eq!(body_len("dep__unused"), None);
    assert!(verify.structs.iter().any(|s| s.name == "dep__Secret"));
    assert_eq!(
        verify
            .consts
            .iter()
            .map(|c| c.name.as_str())
            .collect::<Vec<_>>(),
        ["dep__HIDDEN"]
    );

    let (linked, _) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    assert!(fn_names(&linked).contains(&"dep__inner"));
    assert!(!fn_names(&linked).contains(&"dep__unused"));
    assert!(linked.structs.iter().any(|s| s.name == "dep__Pair"));
    assert!(linked.enums.iter().any(|e| e.name == "dep__Option"));
}

#[test]
fn test_private_generic_and_helper_stay_unnameable() {
    for call in ["dep::inner::<i64>(1)", "dep::helper(1)", "dep__helper(1)"] {
        let td = TempDir::new("generic_private");
        two_crate_ws(
            &td,
            GENERIC_LIB,
            &format!("fn main() -> i64 {{ ret {call} }}\n"),
        );
        let err = ResolvedWorkspace::load(td.path()).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::VisibilityDenied, "{call}");
    }
}

#[test]
fn test_drop_merged_stripped_and_kept_by_dce() {
    let td = TempDir::new("drop_ws");
    two_crate_ws(
        &td,
        r#"
pub struct Guard { v: i64 }
pub struct Held<T> { v: T }
pub struct Dead { v: i64 }
fn on_drop(x: i64) -> i64 { ret x }
fn on_generic_drop(x: i64) -> i64 { ret x }
fn on_dead(x: i64) -> i64 { ret x }
drop Guard(self) { let a = on_drop(self.v); }
drop Held<T>(own self) { let a = on_generic_drop(1); }
drop Dead(self) { let a = on_dead(1); }
"#,
        r#"
use dep::{Guard, Held}
fn main() -> i64 {
    let g = Guard { v: 1 };
    let h = Held<i64> { v: 2 };
    ret 0
}
"#,
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let verify = &ws.crates["app"].verify_program;
    let drop_len = |name: &str| {
        verify
            .drops
            .iter()
            .find(|d| d.type_name == name)
            .map(|d| d.body.len())
    };
    assert_eq!(drop_len("dep__Guard"), Some(1));
    assert_eq!(drop_len("dep__Held"), Some(1));
    assert!(fn_names(verify).contains(&"dep__on_generic_drop"));
    assert!(fn_names(verify).contains(&"dep__on_drop"));

    let (linked, stats) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    let dropped: Vec<&str> = linked.drops.iter().map(|d| d.type_name.as_str()).collect();
    assert_eq!(dropped, ["dep__Guard", "dep__Held"]);
    assert_eq!((stats.drops_before, stats.drops_removed), (3, 1));
    assert!(fn_names(&linked).contains(&"dep__on_drop"));
    assert!(!fn_names(&linked).contains(&"dep__on_dead"));
}

#[test]
fn test_drop_must_be_owned_and_unique() {
    let cases = [
        (
            "pub struct G { v: i64 }\n",
            "use dep::G\ndrop G(self) { }\nfn main() -> i64 { ret 0 }\n",
            PkgErrorCode::UnresolvedSymbol,
        ),
        (
            "pub struct G<T> { v: T }\ndrop G(self) { }\n",
            "fn main() -> i64 { ret 0 }\n",
            PkgErrorCode::UnresolvedSymbol,
        ),
    ];
    for (lib, app, code) in cases {
        let td = TempDir::new("drop_bad");
        two_crate_ws(&td, lib, app);
        assert_eq!(ResolvedWorkspace::load(td.path()).unwrap_err().code, code);
    }
    let td = TempDir::new("drop_dup");
    two_crate_ws(
        &td,
        "pub struct G { v: i64 }\ndrop G(self) { }\n",
        "fn main() -> i64 { ret 0 }\n",
    );
    td.write("dep/src/more.word", "drop G(self) { }\n");
    assert_eq!(
        ResolvedWorkspace::load(td.path()).unwrap_err().code,
        PkgErrorCode::DuplicateSymbol
    );
}

#[test]
fn test_extern_import_dedup_and_unmangled_export() {
    let td = TempDir::new("ffi_ws");
    two_crate_ws(
        &td,
        r#"
pub extern "C" {
    fn abs(x: i32) -> i32;
    fn labs(x: i64) -> i64;
}
extern "C" fn getpid() -> i32 eff { io };
pub extern "C" fn word_cb(x: i32) -> i32 { ret x }
extern "C" fn word_hidden() -> i32 { ret 1 }
pub fn use_pid() -> i32 eff { ffi, io } { ret getpid() }
"#,
        r#"
use dep::{abs, word_cb}
extern "C" fn getpid() -> i32 eff { io };
fn main() -> i64 eff { ffi } {
    let a = abs(1);
    let b = word_cb(a);
    let c = dep::abs(b);
    ret 0
}
"#,
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let dep = &ws.crates["dep"].own_program;
    assert!(fn_names(dep).contains(&"word_cb"));
    let verify = &ws.crates["app"].verify_program;
    assert!(fn_names(verify).contains(&"word_cb"));
    assert!(!fn_names(verify).contains(&"word_hidden"));
    let main = verify.functions.iter().find(|f| f.name == "main").unwrap();
    assert!(main.body.iter().any(|s| matches!(
        &s.kind,
        StmtKind::Let { value, .. } if matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "abs")
    )));

    let linked = ws.linked_program("app", "linux-x64").unwrap();
    let externs: Vec<&str> = linked.extern_fns.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(externs, ["abs", "labs", "getpid"]);
    assert!(fn_names(&linked).contains(&"word_cb"));
    assert!(fn_names(&linked).contains(&"word_hidden"));

    let (pruned, stats) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    let externs: Vec<&str> = pruned.extern_fns.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(externs, ["abs"]);
    assert_eq!((stats.extern_fns_before, stats.extern_fns_removed), (3, 2));
    assert!(fn_names(&pruned).contains(&"word_hidden"));
}

#[test]
fn test_extern_conflicts_and_reserved_names_rejected() {
    let main = "fn main() -> i64 { ret 0 }\n";
    let cases = [
        (
            "pub extern \"C\" fn f(x: i32) -> i32 req x > 0;\n",
            "extern \"C\" fn f(x: i32) -> i32 req x >= 0;\n",
        ),
        (
            "pub extern \"C\" fn f(x: i32) -> i32 ens ret == x;\n",
            "extern \"C\" fn f(x: i32) -> i32 ens ret > x;\n",
        ),
        (
            "pub extern \"C\" fn f(x: i32) -> i32;\n",
            "extern \"C\" fn f(x: i64) -> i64;\n",
        ),
        (
            "pub extern \"C\" fn f(x: i32) -> i32 { ret x }\n",
            "extern \"C\" fn f(x: i64) -> i64;\n",
        ),
        (
            "pub extern \"C\" fn f(x: i32) -> i32 eff { io } { ret x }\n",
            "extern \"C\" fn f(x: i32) -> i32;\n",
        ),
        (
            "extern \"C\" fn f() -> i32 { ret 1 }\n",
            "extern \"C\" fn f() -> i32 { ret 2 }\n",
        ),
        (main, "extern \"C\" fn dep__secret() -> i64;\n"),
        (
            main,
            "extern \"C\" fn f() -> i64;\nextern \"C\" fn f() -> i32;\n",
        ),
    ];
    for (i, (lib, app)) in cases.iter().enumerate() {
        let lib = if *lib == main {
            "pub fn x() -> i64 { ret 0 }\n"
        } else {
            lib
        };
        let td = TempDir::new("ffi_bad");
        two_crate_ws(&td, lib, &format!("{app}{main}"));
        let err = ResolvedWorkspace::load(td.path())
            .and_then(|ws| ws.linked_program("app", "linux-x64"))
            .unwrap_err();
        assert_eq!(err.code, PkgErrorCode::DuplicateSymbol, "case {i}: {err}");
    }
}

#[test]
fn test_private_extern_not_importable_and_not_exposed_by_pub_contract() {
    let td = TempDir::new("ffi_private");
    two_crate_ws(
        &td,
        "extern \"C\" fn f() -> i64;\n",
        "use dep::f\nfn main() -> i64 { ret 0 }\n",
    );
    assert_eq!(
        ResolvedWorkspace::load(td.path()).unwrap_err().code,
        PkgErrorCode::VisibilityDenied
    );
    two_crate_ws(
        &td,
        "extern \"C\" fn f() -> i64;\npub fn g() -> i64 req f() > 0 { ret 0 }\n",
        "fn main() -> i64 { ret 0 }\n",
    );
    assert_eq!(
        ResolvedWorkspace::load(td.path()).unwrap_err().code,
        PkgErrorCode::PrivateInPublic
    );
}

#[test]
fn test_typed_consts_and_ffi_effect_budget() {
    let pkg = parse_manifest(
        "[package]\nname = \"a\"\nallowed_effects = [\"ffi\"]\n",
        None,
        None,
    )
    .unwrap()
    .package
    .unwrap();
    assert_eq!(
        pkg.allowed_effects,
        Some(BTreeSet::from(["ffi".to_string()]))
    );

    let td = TempDir::new("typed_const");
    td.write("Word.toml", "[package]\nname = \"app\"\nkind = \"bin\"\n");
    td.write(
        "src/main.word",
        "const N: u32 = 4\nfn main() -> i64 { let a = [0; N]; ret 0 }\n",
    );
    ResolvedWorkspace::load(td.path()).unwrap();
    td.write(
        "src/main.word",
        "const N: i8 = 200\nfn main() -> i64 { ret 0 }\n",
    );
    assert_eq!(
        ResolvedWorkspace::load(td.path()).unwrap_err().code,
        PkgErrorCode::ConstEval
    );
}

#[test]
fn test_aliases_before_contextual_items_and_private_generic_types() {
    let td = TempDir::new("alias_items");
    two_crate_ws(
        &td,
        r#"
pub struct Cell<T> { v: T }
struct Hidden<T> { v: T }
pub type Small = i32
drop Cell<T>(self) { }
pub type Wide = Cell<Small>
extern "C" fn f() -> i64;
"#,
        "use dep::*\nfn take(c: Wide) -> i64 { ret 0 }\nfn main() -> i64 { ret 0 }\n",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let take = &ws.crates["app"].own_program.functions[0];
    assert_eq!(take.params[0].ty.display(), "dep__Cell<i32>");

    td.write(
        "app/src/main.word",
        "fn take(c: dep::Hidden<i64>) -> i64 { ret 0 }\nfn main() -> i64 { ret 0 }\n",
    );
    assert_eq!(
        ResolvedWorkspace::load(td.path()).unwrap_err().code,
        PkgErrorCode::VisibilityDenied
    );
}

#[test]
fn test_m2a_cross_crate_impl_methods_and_contextual_variants() {
    let td = TempDir::new("m2a_cross_crate_methods");
    two_crate_ws(
        &td,
        r#"
pub enum Result<T, E> { Ok(T), Err(E) }
pub opaque struct Meter { n: i64 }
model val: i64 = n
inv val >= 0
impl Meter {
    pub fn new() -> Self ens ret.val == 0 { ret Self { n: 0 }; }
    pub fn inc(inout self) req self.val < 100 ens self.val == old(self.val) + 1 { self.n = self.n + 1; }
    pub fn get(view self) -> i64 ens ret == self.val { ret self.n; }
}
"#,
        r#"
use dep::*
fn step(inout m: Meter, ok: bool) -> Result<i64, i64>
    req m.val < 50
{
    if !ok { ret .Err(1); }
    m.inc();
    ret .Ok(m.get());
}
fn main() -> i64 {
    let m = Meter::new();
    let r = step(m, true);
    ret match r { .Ok(v) => v, .Err(_) => 0 };
}
"#,
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let linked = ws.linked_program("app", "linux-x64").unwrap();
    assert!(linked
        .functions
        .iter()
        .any(|f| f.name == "dep__Meter__m_inc"));
    assert!(linked.functions.iter().any(|f| f.name == "main"));
}

#[test]
fn tuple_definition_is_shared_across_crates_and_dce() {
    let td = TempDir::new("tuple_ws");
    two_crate_ws(
        &td,
        "pub fn pair(x:i64) -> (i64, bool) { ret (x, true); }",
        "use dep::pair\nfn main() -> i64 { let t: (i64,bool) = pair(42); ret t.0; }",
    );
    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let (linked, _) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    for p in [&ws.crates["app"].verify_program, &linked] {
        assert_eq!(p.structs.len(), 1);
        assert_eq!(p.structs[0].name, "__word_tuple2");
        assert!(p.structs[0].crate_name.is_empty());
        let h = word_hir::build_hir(p);
        h.validate_structure(p).unwrap();
        h.validate_complete().unwrap();
    }
}
