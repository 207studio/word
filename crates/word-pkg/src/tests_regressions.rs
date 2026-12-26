use crate::resolve::ResolvedWorkspace;
use crate::test_support::{two_crate_ws, TempDir};
use crate::PkgErrorCode;

#[test]
fn test_m2b_audit_opaque_ufcs_mutation_and_cross_crate_iface_visibility() {
    let td = TempDir::new("m2b_audit_opaque_ufcs");
    two_crate_ws(
        &td,
        r#"
pub opaque struct Vault { secret: i64 }
model count: i64 = secret
inv count >= 0
impl Vault {
    pub fn new() -> Self ens ret.count == 0 { ret Self { secret: 0 }; }
}
"#,
        r#"
use dep::Vault
fn forge(inout x: i64) { x = -999; }
fn main() -> i64 {
    let v = Vault::new();
    v.secret.forge();
    ret 0;
}
"#,
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::OpaqueViolation, "got: {:?}", err);

    let td2 = TempDir::new("m2b_audit_iface_vis");
    two_crate_ws(
        &td2,
        r#"
pub iface PubOrd {
    fn cmp(view self, view o: Self) -> i64;
}
iface PrivOrd {
    fn cmp(view self, view o: Self) -> i64;
}
"#,
        r#"
use dep::PubOrd
pub fn ok<T: PubOrd>(view a: T, view b: T) -> i64 {
    ret a.cmp(b);
}
fn main() -> i64 { ret 0; }
"#,
    );
    let ws = ResolvedWorkspace::load(td2.path()).expect("pub iface import should resolve");
    assert!(ws.crates["app"]
        .verify_program
        .ifaces
        .iter()
        .any(|i| i.name == "dep__PubOrd"));

    td2.write(
        "app/src/main.word",
        "pub fn bad<T: dep::PrivOrd>(view a: T, view b: T) -> i64 { ret 0; }\nfn main() -> i64 { ret 0; }\n",
    );
    let err_priv = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(
        err_priv.code,
        PkgErrorCode::VisibilityDenied,
        "got: {:?}",
        err_priv
    );

    td2.write(
        "dep/src/lib.word",
        r#"
const PRIV_K: i64 = 7;
pub opaque struct BadModel { n: i64 }
model m: i64 = n + PRIV_K
"#,
    );
    td2.write("app/src/main.word", "fn main() -> i64 { ret 0; }\n");
    let err_pip = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(
        err_pip.code,
        PkgErrorCode::PrivateInPublic,
        "got: {:?}",
        err_pip
    );
}

#[test]
fn direct_method_retains_its_interface_and_sibling_contracts() {
    let dir = TempDir::new("direct_method");
    two_crate_ws(
        &dir,
        "pub iface Tag { fn tag(view self) -> i64; fn other(view self) -> i64; }",
        r#"
use dep::Tag
struct Item { n: i64 }
impl Tag for Item {
    fn tag(view self) -> i64 { ret self.n }
    fn other(view self) -> i64 { ret 0 }
}
fn main() -> i64 { let x = Item { n: 7 } ret x.tag() }
"#,
    );
    let ws = ResolvedWorkspace::load(dir.path()).unwrap();
    let (program, _) = ws.linked_program_with_dce("app", "linux-x64").unwrap();
    assert_eq!(program.iface_impls.len(), 1);
    let implementation = &program.iface_impls[0];
    assert_eq!(program.ifaces.len(), 1);
    assert_eq!(program.ifaces[0].name, implementation.iface_name);
    assert_eq!(implementation.method_fns.len(), 2);
    for (_, name) in &implementation.method_fns {
        assert!(program.functions.iter().any(|f| &f.name == name), "{name}");
    }
}

#[test]
fn test_m2b_reaudit_opaque_if_match_expr_and_dce_preserves_iface_impls() {
    let td = TempDir::new("m2b_reaudit_if_opaque");
    two_crate_ws(
        &td,
        r#"
pub opaque struct Vault { pin: i64 }
inv pin > 0
impl Vault {
    pub fn open() -> Self { ret Self { pin: 42 }; }
}
"#,
        r#"
use dep::Vault
fn tamper() -> i64 {
    let v: Vault = Vault::open();
    let dummy: i64 = if true { v.pin = 1; 0 } else { 0 };
    ret dummy;
}
fn main() -> i64 { ret tamper(); }
"#,
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(
        err.code,
        PkgErrorCode::OpaqueViolation,
        "IfExpr opaque mutation must fail: {:?}",
        err
    );

    td.write(
        "app/src/main.word",
        r#"
use dep::Vault
fn tamper_match(b: bool) -> i64 {
    let v: Vault = Vault::open();
    let dummy: i64 = match b {
        true => { v.pin = 1; 0 },
        false => 0,
    };
    ret dummy;
}
fn main() -> i64 { ret tamper_match(true); }
"#,
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(
        err2.code,
        PkgErrorCode::OpaqueViolation,
        "MatchExpr opaque mutation must fail: {:?}",
        err2
    );

    let td_dce = TempDir::new("m2b_reaudit_dce_iface");
    two_crate_ws(
        &td_dce,
        r#"
pub iface Show {
    fn show(view self) -> i64 ens ret >= 0;
}
pub struct Item { x: i64 }
impl Show for Item {
    fn show(view self) -> i64 ens ret >= 0 {
        if self.x >= 0 { ret self.x; }
        ret 0;
    }
}
"#,
        r#"
use dep::{Show, Item}
fn render<T: Show>(view t: T) -> i64 ens ret >= 0 {
    ret t.show();
}
fn main() -> i64 {
    let it = Item { x: 7 };
    ret render(it);
}
"#,
    );
    let ws = ResolvedWorkspace::load(td_dce.path()).expect("workspace loads");
    let mut linked = ws.linked_program("app", "linux-x64").expect("links");
    crate::eliminate_dead_code(&mut linked, &["main"]);
    assert!(
        linked
            .functions
            .iter()
            .any(|f| f.name == "dep__Item__i_Show__m_show"),
        "DCE must keep reachable iface impl method"
    );
}

#[test]
fn test_gate_v7_pkg_visibility_manifest_and_generic_body_regressions() {
    let deep_toml = format!("x = {}\n", "[".repeat(200));
    let err = crate::manifest::parse_manifest(&deep_toml, None, None).unwrap_err();
    assert!(
        err.message.contains("nesting depth"),
        "deeply nested Word.toml must return clean error: {}",
        err.message
    );

    let td_priv_iface = TempDir::new("gate_v7_priv_iface_opaque");
    two_crate_ws(
        &td_priv_iface,
        r#"
iface Hidden { fn set(inout self, n: i64); }
pub opaque struct Tok { x: i64 } inv x >= 0
impl Hidden for Tok { fn set(inout self, n: i64) { if n >= 0 { self.x = n; } } }
pub fn mk() -> Tok { ret Tok { x: 1 }; }
"#,
        r#"
use dep::mk
fn main() -> i64 {
    let t = mk();
    t.set(99);
    ret 0;
}
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_priv_iface.path()).is_err(),
        "private iface method on pub opaque struct must NOT be callable from app"
    );

    let td_priv_target = TempDir::new("gate_v7_priv_target_iface_ok");
    two_crate_ws(
        &td_priv_target,
        r#"
pub iface Make { fn make(n: i64) -> Self; }
pub struct Box<T> { v: T }
struct Secret { x: i64 }
impl Make for Box<Secret> { fn make(n: i64) -> Self { ret Box { v: Secret { x: n } }; } }
impl Make for [Secret; 2] { fn make(n: i64) -> Self { ret [Secret { x: n }, Secret { x: n }]; } }
pub fn ok() -> i64 { ret 1; }
"#,
        r#"
use dep::ok
fn main() -> i64 { ret ok(); }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_priv_target.path()).is_ok(),
        "impl public iface for private generic/array target must NOT trigger false E_PRIVATE_IN_PUBLIC"
    );

    let td_priv_method_contract = TempDir::new("gate_v7_priv_method_in_pub_contract");
    two_crate_ws(
        &td_priv_method_contract,
        r#"
pub struct Pt { x: i64 }
impl Pt { fn hid(view self) -> i64 { ret self.x; } }
pub fn f(view p: Pt) -> i64 ens ret == p.hid() { ret p.hid(); }
"#,
        r#"
use dep::{Pt, f}
fn main() -> i64 { ret f(Pt { x: 1 }); }
"#,
    );
    let err = ResolvedWorkspace::load(td_priv_method_contract.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::PrivateInPublic, "got: {err:?}");

    let td_gen_priv_helper = TempDir::new("gate_v7_pub_generic_uses_priv_method");
    two_crate_ws(
        &td_gen_priv_helper,
        r#"
pub struct Pt { x: i64 }
impl Pt { fn hid(view self) -> i64 { ret self.x; } }
pub fn wrap<T>(x: T, view p: Pt) -> i64 { ret p.hid(); }
"#,
        r#"
use dep::{Pt, wrap}
fn main() -> i64 { ret wrap(1, Pt { x: 7 }); }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_gen_priv_helper.path()).is_ok(),
        "pub generic body calling private method of its own crate must survive DCE for consumers"
    );
}

#[test]
fn gate_v8_pkg_regressions() {
    let td_opaque_arr = TempDir::new("gate_v8_opaque_from_array");
    two_crate_ws(
        &td_opaque_arr,
        r#"
pub opaque struct Tok { a: [i64; 3] } inv a[0] >= 0
pub fn mk() -> Tok { ret Tok { a: [1, 2, 3] }; }
"#,
        r#"
use dep::{Tok, mk}
fn main() -> i64 eff { mem } {
    let t = mk();
    let s = slice.from_array(t.a, 0, 3);
    s[0] = 99;
    ret s[0];
}
"#,
    );
    let err = ResolvedWorkspace::load(td_opaque_arr.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::OpaqueViolation, "got: {err:?}");

    let td_opaque_get = TempDir::new("gate_v8_opaque_slice_get_ok");
    two_crate_ws(
        &td_opaque_get,
        r#"
pub opaque struct Tok { v: i64 } inv v >= 0
pub fn get_val(view t: Tok) -> i64 { ret t.v; }
"#,
        r#"
use dep::{Tok, get_val}
fn read_first(view s: Slice<Tok>) -> i64 req s.len >= 1 {
    let t = slice.get(s, 0);
    ret get_val(t);
}
fn main() -> i64 { ret 0; }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_opaque_get.path()).is_ok(),
        "slice.get on view Slice<Opaque> must be allowed as Read"
    );

    let td_iface_dup = TempDir::new("gate_v8_struct_iface_collision");
    two_crate_ws(
        &td_iface_dup,
        r#"
pub struct T { x: i64 }
pub iface T { fn f(view self) -> i64; }
"#,
        "fn main() -> i64 { ret 0; }\n",
    );
    let err = ResolvedWorkspace::load(td_iface_dup.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::DuplicateSymbol, "got: {err:?}");

    let td_enum_dce = TempDir::new("gate_v8_enum_drop_dce");
    two_crate_ws(
        &td_enum_dce,
        r#"
pub enum Wrap<T> { One(T), None }
impl<T> Wrap<T> { fn hid(view self) -> i64 { ret 1; } }
drop Wrap<T>(own self) { let n = self.hid(); }
"#,
        r#"
use dep::Wrap
fn main() -> i64 { let w: Wrap<i64> = Wrap::One(1); match w { Wrap::One(v) => { ret v; } Wrap::None => { ret 0; } } }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_enum_dce.path()).is_ok(),
        "generic enum drop calling private method of its own crate must survive DCE"
    );

    let td_static_iface = TempDir::new("gate_v8_static_iface_call");
    two_crate_ws(
        &td_static_iface,
        r#"
pub iface Make { fn make() -> Self; }
pub struct P { x: i64 }
impl Make for P { fn make() -> P { ret P { x: 42 }; } }
"#,
        r#"
use dep::{Make, P}
fn main() -> i64 { let p = P::make(); ret p.x; }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_static_iface.path()).is_ok(),
        "cross-crate static iface method call must resolve"
    );

    let td_pub_collide = TempDir::new("gate_v8_pub_contract_method_collision");
    two_crate_ws(
        &td_pub_collide,
        r#"
pub struct A { x: i64 }
struct B { y: i64 }
impl A { pub fn val(view self) -> i64 { ret self.x; } }
impl B { fn val(view self) -> i64 { ret self.y; } }
pub fn f(view a: A) -> i64 ens ret == a.val() { ret a.val(); }
"#,
        r#"
use dep::{A, f}
fn main() -> i64 { ret f(A { x: 3 }); }
"#,
    );
    assert!(
        ResolvedWorkspace::load(td_pub_collide.path()).is_ok(),
        "pub contract calling A.val (pub) must not false-fail because unrelated B.val is private"
    );
}
