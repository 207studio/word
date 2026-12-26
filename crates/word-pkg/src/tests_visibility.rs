use word_ast::ast::{ExprKind, StmtKind, Type};

use crate::graph::WorkspaceGraph;
use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::PkgErrorCode;

#[test]
fn test_visibility_denied_all_forms() {
    // 1. `use dep::secret_fn;`
    let td = TempDir::new("vis_use");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/lib-a/Word.toml", "[crate]\nname = \"lib-a\"\n");
    td.write(
        "crates/lib-a/src/lib.word",
        "fn secret_fn() -> i64 { ret 1 }\nstruct SecretStruct { x: i64 }\nconst SECRET_C: i64 = 7;\npub fn ok() -> i64 { ret 0 }\n",
    );
    td.write(
        "crates/app-b/Word.toml",
        "[crate]\nname = \"app-b\"\ndeps = [\"lib-a\"]\n",
    );
    td.write(
        "crates/app-b/src/main.word",
        "use lib_a::secret_fn;\nfn main() -> i64 { ret secret_fn() }\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::VisibilityDenied);
    assert!(err.file.is_some());
    assert!(err.line.is_some());
    assert!(err.col.is_some());
    assert!(err.fix_hint.as_deref().unwrap_or("").contains("pub"));

    // 2. Qualified call `lib_a::secret_fn()`
    td.write(
        "crates/app-b/src/main.word",
        "fn main() -> i64 { ret lib_a::secret_fn() }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::VisibilityDenied);
    assert!(err2.line.is_some() && err2.col.is_some());

    // 3. Qualified private struct `lib_a::SecretStruct`
    td.write(
        "crates/app-b/src/main.word",
        "fn take(s: lib_a::SecretStruct) -> i64 { ret s.x }\nfn main() -> i64 { ret 0 }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::VisibilityDenied);

    // 4. Qualified private const `lib_a::SECRET_C`
    td.write(
        "crates/app-b/src/main.word",
        "fn main() -> i64 { ret lib_a::SECRET_C }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::VisibilityDenied);

    // 5. Wildcard `use lib_a::*;` must NOT expose private `secret_fn`
    td.write(
        "crates/app-b/src/main.word",
        "use lib_a::*;\nfn main() -> i64 { ret secret_fn() }\n",
    );
    let err5 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err5.code, PkgErrorCode::VisibilityDenied);
}

#[test]
fn test_private_in_public_rejected() {
    let td = TempDir::new("priv_in_pub");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/core/Word.toml", "[crate]\nname = \"core\"\n");

    // Case 1: pub fn param exposes private struct
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\npub fn leak(s: Secret) -> i64 { ret s.x }\n",
    );
    let err1 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err1.code, PkgErrorCode::PrivateInPublic);
    assert!(err1.fix_hint.is_some());

    // Case 2: pub fn return exposes private enum nested inside Slice<...>
    td.write(
        "crates/core/src/lib.word",
        "enum PrivKind { A, B }\npub fn leak(s: Slice<PrivKind>) -> i64 { ret 0 }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::PrivateInPublic);

    // Case 3: pub struct field exposes private struct inside fixed array
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\npub struct Outer { items: [Secret; 2] }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::PrivateInPublic);

    // Case 4: private type alias smuggling private struct into pub fn
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\ntype Hidden = Secret;\npub fn leak(h: Hidden) -> i64 { ret h.x }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::PrivateInPublic);

    // Case 5: pub fn calling private helper inside body is ALLOWED!
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\nfn internal() -> i64 { let s: Secret = Secret { x: 42 }; ret s.x }\npub fn ok() -> i64 { ret internal() }\n",
    );
    assert!(ResolvedWorkspace::load(td.path()).is_ok());
}

#[test]
fn test_anti_spoofing_and_duplicate_ident_and_effects_abi() {
    // 1. Anti-spoofing: calling mangled private symbol `lib_a__secret()` directly is rejected.
    let td = TempDir::new("anti_spoof");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/lib-a/Word.toml", "[crate]\nname = \"lib-a\"\n");
    td.write(
        "crates/lib-a/src/lib.word",
        "fn secret() -> i64 { ret 42 }\npub fn ok() -> i64 { ret 1 }\n",
    );
    td.write(
        "crates/app/Word.toml",
        "[crate]\nname = \"app\"\ndeps = [\"lib-a\"]\n",
    );
    td.write(
        "crates/app/src/main.word",
        "fn main() -> i64 { ret lib_a__secret() }\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::VisibilityDenied);

    // 2. Duplicate normalized crate identifier (`foo-bar` vs `foo_bar`) -> E_DUPLICATE_CRATE.
    let td2 = TempDir::new("dup_ident");
    td2.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td2.write("crates/one/Word.toml", "[crate]\nname = \"foo-bar\"\n");
    td2.write("crates/one/src/lib.word", "pub fn a() -> i64 { ret 1 }\n");
    td2.write("crates/two/Word.toml", "[crate]\nname = \"foo_bar\"\n");
    td2.write("crates/two/src/lib.word", "pub fn b() -> i64 { ret 2 }\n");
    let err2 = WorkspaceGraph::load(td2.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::DuplicateCrate);

    // 3. Changing `allowed_effects` in Word.toml changes `crate_abi_hash`!
    let td3 = TempDir::new("effects_abi");
    td3.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td3.write(
        "crates/pure/Word.toml",
        "[package]\nname = \"pure\"\nallowed_effects = []\nentry = \"src/custom.word\"\n",
    );
    td3.write(
        "crates/pure/src/custom.word",
        "pub fn id(x: i64) -> i64 { ret x }\n",
    );
    // Ignored sibling file when `entry` is explicit:
    td3.write("crates/pure/src/ignored.word", "NOT VALID WORD SYNTAX $$$");
    let ws_a = ResolvedWorkspace::load(td3.path()).unwrap();

    td3.write(
        "crates/pure/Word.toml",
        "[package]\nname = \"pure\"\nallowed_effects = [\"mem\"]\nentry = \"src/custom.word\"\n",
    );
    let ws_b = ResolvedWorkspace::load(td3.path()).unwrap();
    assert_ne!(
        ws_a.crates["pure"].crate_abi_hash,
        ws_b.crates["pure"].crate_abi_hash
    );
}

#[test]
fn test_mangled_const_theft_and_spoofing_rejected() {
    // 1. Undeclared crate: `const STOLEN: i64 = victim__SECRET;` -> E_DEP_MISSING
    let td = TempDir::new("const_theft_undeclared");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/victim/Word.toml", "[crate]\nname = \"victim\"\n");
    td.write(
        "crates/victim/src/lib.word",
        "const SECRET: i64 = 42;\npub const PUB_VAL: i64 = 7;\n",
    );
    td.write(
        "crates/attacker/Word.toml",
        "[crate]\nname = \"attacker\"\n",
    );
    td.write(
        "crates/attacker/src/lib.word",
        "const STOLEN: i64 = victim__SECRET;\npub fn f() -> i64 { ret STOLEN }\n",
    );
    let err1 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err1.code, PkgErrorCode::DepMissing);

    // 2. Undeclared crate even for `pub const`: `const STOLEN: i64 = victim__PUB_VAL;` -> E_DEP_MISSING
    td.write(
        "crates/attacker/src/lib.word",
        "const STOLEN: i64 = victim__PUB_VAL;\npub fn f() -> i64 { ret STOLEN }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::DepMissing);

    // 3. Undeclared crate in function body: `ret victim__SECRET` -> E_DEP_MISSING
    td.write(
        "crates/attacker/src/lib.word",
        "pub fn steal() -> i64 { ret victim__SECRET }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::DepMissing);

    // 4. Declared dep, private const theft: `const STOLEN: i64 = victim__SECRET;` -> E_VISIBILITY_DENIED
    td.write(
        "crates/attacker/Word.toml",
        "[crate]\nname = \"attacker\"\ndeps = [\"victim\"]\n",
    );
    td.write(
        "crates/attacker/src/lib.word",
        "const STOLEN: i64 = victim__SECRET;\npub fn f() -> i64 { ret STOLEN }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::VisibilityDenied);
    assert!(err4.fix_hint.as_deref().unwrap_or("").contains("pub"));

    // 5. Declared dep, private const theft inside function body -> E_VISIBILITY_DENIED
    td.write(
        "crates/attacker/src/lib.word",
        "pub fn steal() -> i64 { ret victim__SECRET }\n",
    );
    let err5 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err5.code, PkgErrorCode::VisibilityDenied);

    // 6. Declared dep, direct mangled spoofing of pub const -> E_VISIBILITY_DENIED
    td.write(
        "crates/attacker/src/lib.word",
        "const SPOOF: i64 = victim__PUB_VAL;\npub fn f() -> i64 { ret SPOOF }\n",
    );
    let err6 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err6.code, PkgErrorCode::VisibilityDenied);

    // 7. Legitimate qualified access `victim::PUB_VAL` succeeds cleanly!
    td.write(
        "crates/attacker/src/lib.word",
        "const OK: i64 = victim::PUB_VAL + 1;\npub fn f() -> i64 { ret OK }\n",
    );
    assert!(ResolvedWorkspace::load(td.path()).is_ok());
}

#[test]
fn test_mangled_resource_spoofing_and_state_validation() {
    let td = TempDir::new("res_spoof");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/undeclared/Word.toml",
        "[crate]\nname = \"undeclared\"\n",
    );
    td.write(
        "crates/undeclared/src/lib.word",
        "pub resource Res [Open, Closed]\nresource PrivRes [Locked]\npub type OpenRes = Res@Open;\n",
    );
    td.write("crates/caller/Word.toml", "[crate]\nname = \"caller\"\n");

    // 1. Undeclared crate mangled resource with invalid state -> E_DEP_MISSING
    td.write(
        "crates/caller/src/lib.word",
        "fn bad(own r: undeclared__Res@Invalid) -> i64 { consume r; ret 0 }\n",
    );
    let err1 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err1.code, PkgErrorCode::DepMissing);

    // 2. Undeclared crate mangled resource even with valid state -> E_DEP_MISSING
    td.write(
        "crates/caller/src/lib.word",
        "fn bad(own r: undeclared__Res@Open) -> i64 { consume r; ret 0 }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::DepMissing);

    // 3. Declared dep, private mangled resource -> E_VISIBILITY_DENIED
    td.write(
        "crates/caller/Word.toml",
        "[crate]\nname = \"caller\"\ndeps = [\"undeclared\"]\n",
    );
    td.write(
        "crates/caller/src/lib.word",
        "fn bad(own r: undeclared__PrivRes@Locked) -> i64 { consume r; ret 0 }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::VisibilityDenied);

    // 4. Declared dep, public mangled resource with INVALID state -> E_UNRESOLVED_SYMBOL
    td.write(
        "crates/caller/src/lib.word",
        "fn bad(own r: undeclared__Res@Invalid) -> i64 { consume r; ret 0 }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::UnresolvedSymbol);
    assert!(err4.message.contains("Invalid"));

    // 5. Legitimate `pub type OpenRes = Res@Open;` imported from declared dep succeeds!
    td.write(
        "crates/caller/src/lib.word",
        "use undeclared::OpenRes;\npub fn ok(own r: OpenRes) -> i64 { consume r; ret 0 }\n",
    );
    assert!(ResolvedWorkspace::load(td.path()).is_ok());
}

#[test]
fn test_private_in_public_expressions_rejected() {
    let td = TempDir::new("priv_in_pub_expr");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/core/Word.toml", "[crate]\nname = \"core\"\n");

    // 1. `pub fn` `req` referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const LIMIT: i64 = 100;\npub fn check(x: i64) -> i64 req x < LIMIT { ret x }\n",
    );
    let err1 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err1.code, PkgErrorCode::PrivateInPublic);
    assert!(err1.fix_hint.as_deref().unwrap_or("").contains("pub"));

    // 2. `pub fn` `ens` referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const LIMIT: i64 = 100;\npub fn check(x: i64) -> i64 ens ret <= LIMIT { ret 0 }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::PrivateInPublic);

    // 3. `pub fn` param refinement referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const LIMIT: i64 = 100;\npub fn check(x: i64 { v < LIMIT }) -> i64 { ret x }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::PrivateInPublic);

    // 4. `pub fn` return refinement referencing private `fn` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "fn is_ok(v: i64) -> bool { ret v >= 0 }\npub fn check(x: i64) -> i64 { is_ok(v) } { ret x }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::PrivateInPublic);

    // 5. `pub fn` `req` referencing private `enum` variant -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "enum PrivKind { A = 1, B = 2 }\npub fn check(x: i64) -> i64 req x != PrivKind::A { ret x }\n",
    );
    let err5 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err5.code, PkgErrorCode::PrivateInPublic);

    // 6. `pub struct` default referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const DEF_X: i64 = 7;\npub struct Cfg { x: i64 = DEF_X }\n",
    );
    let err6 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err6.code, PkgErrorCode::PrivateInPublic);

    // 7. `pub struct` default referencing private `fn` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "fn make_default() -> i64 { ret 7 }\npub struct Cfg { x: i64 = make_default() }\n",
    );
    let err7 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err7.code, PkgErrorCode::PrivateInPublic);

    // 8. `pub type` refinement referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const MAX_PORT: i64 = 65535;\npub type Port = i64 { v <= MAX_PORT };\n",
    );
    let err8 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err8.code, PkgErrorCode::PrivateInPublic);

    // 9. `pub const` (non-integer unfolded value) referencing private `const` -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const PRIV_FLAG: bool = true;\npub const PUB_FLAG: bool = PRIV_FLAG;\n",
    );
    let err9 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err9.code, PkgErrorCode::PrivateInPublic);

    // 10. Marking the referenced `const` as `pub` makes it succeed!
    td.write(
        "crates/core/src/lib.word",
        "pub const LIMIT: i64 = 100;\npub fn check(x: i64) -> i64 req x < LIMIT { ret x }\n",
    );
    assert!(ResolvedWorkspace::load(td.path()).is_ok());
}

#[test]
fn test_qualified_struct_literals_resolution_and_visibility() {
    let td = TempDir::new("qual_struct_lit");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", "[crate]\nname = \"dep\"\n");
    td.write(
        "crates/dep/src/lib.word",
        "pub struct MyStruct { a: i64, b: i64 }\nstruct PrivStruct { secret: i64 }\n",
    );
    td.write("crates/other/Word.toml", "[crate]\nname = \"other\"\n");
    td.write(
        "crates/other/src/lib.word",
        "pub struct Foreign { x: i64 }\n",
    );
    td.write(
        "crates/app/Word.toml",
        "[crate]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );

    // 1. Qualified `dep::MyStruct { .. }` resolves cleanly WITHOUT `use`!
    td.write(
        "crates/app/src/main.word",
        "fn main() -> i64 {\n    let s = dep::MyStruct { a: 10, b: 32 };\n    ret s.a + s.b\n}\n",
    );
    let ws =
        ResolvedWorkspace::load(td.path()).expect("qualified pub struct literal should resolve");
    let main_fn = ws.crates["app"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap();
    match &main_fn.body[0].kind {
        StmtKind::Let { ty, value, .. } => {
            assert_eq!(*ty, Type::Struct("dep__MyStruct".to_string()));
            match &value.kind {
                ExprKind::StructLit { name, .. } => assert_eq!(name, "dep__MyStruct"),
                other => panic!("expected StructLit, got {:?}", other),
            }
        }
        other => panic!("expected Let, got {:?}", other),
    }

    // 2. Qualified private `dep::PrivStruct { .. }` -> E_VISIBILITY_DENIED
    td.write(
        "crates/app/src/main.word",
        "fn main() -> i64 {\n    let s = dep::PrivStruct { secret: 1 };\n    ret s.secret\n}\n",
    );
    let err_priv = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err_priv.code, PkgErrorCode::VisibilityDenied);

    // 3. Qualified undeclared `other::Foreign { .. }` -> E_DEP_MISSING
    td.write(
        "crates/app/src/main.word",
        "fn main() -> i64 {\n    let s = other::Foreign { x: 1 };\n    ret s.x\n}\n",
    );
    let err_dep = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err_dep.code, PkgErrorCode::DepMissing);
}

#[test]
fn test_payload_enum_private_in_public_rejected() {
    let td = TempDir::new("payload_enum_priv_in_pub");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/core/Word.toml", "[crate]\nname = \"core\"\n");

    // 1. Direct private struct in `pub enum` variant payload -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\npub enum Event { None, Data(Secret) }\n",
    );
    let err1 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err1.code, PkgErrorCode::PrivateInPublic);
    assert!(err1.fix_hint.is_some());

    // 2. Private enum nested inside Slice<...> in `pub enum` variant payload -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "enum PrivTag { A, B }\npub enum Event { Batch(Slice<PrivTag>) }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::PrivateInPublic);

    // 3. Private struct inside fixed array in `pub enum` variant payload -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\npub enum Event { Pair([Secret; 2]) }\n",
    );
    let err3 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::PrivateInPublic);

    // 4. Private type alias smuggling private struct into `pub enum` payload -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\ntype Hidden = Secret;\npub enum Event { Leak(Hidden) }\n",
    );
    let err4 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err4.code, PkgErrorCode::PrivateInPublic);

    // 5. Private const inside EnumVariant payload expression of `pub fn` contract -> E_PRIVATE_IN_PUBLIC
    td.write(
        "crates/core/src/lib.word",
        "const SECRET_N: i64 = 7;\npub enum Event { Val(i64) }\npub fn check(e: Event) -> i64 req e != Event::Val(SECRET_N) { ret 0 }\n",
    );
    let err5 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err5.code, PkgErrorCode::PrivateInPublic);

    // 6. Private enum with private struct payload is ALLOWED!
    td.write(
        "crates/core/src/lib.word",
        "struct Secret { x: i64 }\nenum InternalEvent { Data(Secret) }\npub fn ok() -> i64 { ret 0 }\n",
    );
    assert!(ResolvedWorkspace::load(td.path()).is_ok());
}
