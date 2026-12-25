use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use word_ast::ast::{ExprKind, Program, StmtKind, Type};

use crate::dce::eliminate_dead_code;
use crate::graph::WorkspaceGraph;
use crate::manifest::{parse_manifest, CrateKind};
use crate::resolve::ResolvedWorkspace;
use crate::{normalize_crate_ident, PkgErrorCode};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) struct TempDir {
    path: PathBuf,
}

impl TempDir {
    pub(crate) fn new(label: &str) -> Self {
        let id = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("word_pkg_test_{}_{}_{}", label, pid, id));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn write(&self, rel: &str, content: &str) {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write test file");
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn test_manifest_cargo_and_compact_styles() {
    // Cargo style with [package] + [dependencies]
    let cargo_toml = r#"
        # comment
        [package]
        name = "aether-http"
        kind = "lib"
        entry = "src/lib.word"
        targets = ["linux-x64", "wasm32", "baremetal-x64"]
        allowed_effects = []
        deps = ["aether-core"]

        [dependencies]
        aether-net = { path = "../aether-net" }
        aether-buf = "../aether-buf"
    "#;
    let m = parse_manifest(cargo_toml, None, None).unwrap();
    let pkg = m.package.unwrap();
    assert_eq!(pkg.name, "aether-http");
    assert_eq!(pkg.kind, CrateKind::Lib);
    assert_eq!(pkg.entry, Some(PathBuf::from("src/lib.word")));
    assert_eq!(
        pkg.targets,
        Some(BTreeSet::from([
            "baremetal-x64".to_string(),
            "linux-x64".to_string(),
            "wasm32".to_string(),
        ]))
    );
    assert_eq!(pkg.allowed_effects, Some(BTreeSet::new()));
    assert!(pkg.deps.contains_key("aether-core"));
    assert_eq!(
        pkg.deps["aether-net"].path,
        Some(PathBuf::from("../aether-net"))
    );
    assert_eq!(
        pkg.deps["aether-buf"].path,
        Some(PathBuf::from("../aether-buf"))
    );

    // Compact Opus 3-line style with [crate]
    let compact_toml = r#"
        [crate]
        name = "aether-os"
        allowed_effects = ["mem", "io", "os"]
        deps = ["aether-core"]
    "#;
    let m2 = parse_manifest(compact_toml, None, None).unwrap();
    let pkg2 = m2.package.unwrap();
    assert_eq!(pkg2.name, "aether-os");
    assert_eq!(pkg2.kind, CrateKind::Lib);
    assert_eq!(pkg2.entry, None);
    assert_eq!(pkg2.targets, None);
    assert_eq!(
        pkg2.allowed_effects,
        Some(BTreeSet::from([
            "io".to_string(),
            "mem".to_string(),
            "os".to_string(),
        ]))
    );

    // Headerless compact 3-line style + auto-detect Bin from src/main.word
    let td = TempDir::new("kind_detect");
    td.write("src/main.word", "fn main() -> i64 { ret 0 }\n");
    let headerless = r#"
        name = "tiny-app"
        deps = ["aether-core"]
    "#;
    let m3 = parse_manifest(headerless, Some(td.path()), None).unwrap();
    let pkg3 = m3.package.unwrap();
    assert_eq!(pkg3.name, "tiny-app");
    assert_eq!(pkg3.kind, CrateKind::Bin);
    assert_eq!(pkg3.allowed_effects, None);
    assert_eq!(normalize_crate_ident("aether-core"), "aether_core");
}

fn build_ten_crate_aether_workspace(td: &TempDir, core_private_ret: i64, core_req: &str) {
    td.write(
        "Word.toml",
        r#"
[workspace]
members = ["crates/*", "apps/aether-app"]
"#,
    );

    // 1. aether-core (pure, multi-file auto-scan without `entry`)
    td.write(
        "crates/aether-core/Word.toml",
        r#"
[package]
name = "aether-core"
allowed_effects = []
"#,
    );
    td.write(
        "crates/aether-core/src/a_consts.word",
        r#"
pub const MAX_HDR: i64 = 16;
const PRIV_OFFSET: i64 = 4;
pub const EFFECTIVE_HDR: i64 = MAX_HDR + PRIV_OFFSET;
"#,
    );
    td.write(
        "crates/aether-core/src/b_types.word",
        r#"
pub struct Header { code: i64, len: i64 }
pub enum Status { Ok = 200, Denied = 403 }
pub resource Conn [Open, Closed]
pub type Byte = u8;
struct Error { code: i64 }
"#,
    );
    td.write(
        "crates/aether-core/src/c_ops.word",
        &format!(
            r#"
fn helper() -> i64 {{
    let e: Error = Error {{ code: {ret_val} }};
    ret e.code
}}

pub fn score(x: i64) -> i64
    req {req}
    ens ret >= 0
{{
    ret x + helper()
}}
"#,
            ret_val = core_private_ret,
            req = core_req
        ),
    );

    // 2. aether-buf (cross-crate NamedArray, ArrayRepeatConst, qualified const)
    td.write(
        "crates/aether-buf/Word.toml",
        r#"
[crate]
name = "aether-buf"
allowed_effects = []
deps = ["aether-core"]
"#,
    );
    td.write(
        "crates/aether-buf/src/lib.word",
        r#"
use aether_core::MAX_HDR;
pub const DOUBLE_HDR: i64 = aether_core::MAX_HDR * 2;
pub struct FrameBuf { data: [u8; MAX_HDR], wide: [u8; DOUBLE_HDR] }
struct Error { id: i64 }
fn helper() -> i64 { ret 2 }
pub fn buf_size() -> i64 {
    let a: [u8; MAX_HDR] = [0; MAX_HDR];
    let b: [u8; DOUBLE_HDR] = [1; DOUBLE_HDR];
    let x: i64 = a[0] + b[0];
    ret DOUBLE_HDR + helper() + x - x
}
"#,
    );

    // 3. aether-crypto (wildcard use `aether_core::*`)
    td.write(
        "crates/aether-crypto/Word.toml",
        r#"
[package]
name = "aether-crypto"
allowed_effects = []
[dependencies]
aether-core = { path = "../aether-core" }
"#,
    );
    td.write(
        "crates/aether-crypto/src/lib.word",
        r#"
use aether_core::*;
struct Error { tag: i64 }
fn helper() -> i64 { ret 3 }
pub fn digest(v: i64) -> i64 {
    let b: Byte = 7;
    ret score(v) + helper() + b - b
}
"#,
    );

    // 4. aether-net (selective use + qualified calls)
    td.write(
        "crates/aether-net/Word.toml",
        r#"
[package]
name = "aether-net"
deps = ["aether-core", "aether-buf"]
"#,
    );
    td.write(
        "crates/aether-net/src/lib.word",
        r#"
use aether_core::{Header, Status};
struct Error { fd: i64 }
fn helper() -> i64 { ret 4 }
pub fn check_hdr(h: Header) -> Status {
    let sz: i64 = aether_buf::buf_size();
    if h.len <= sz + helper() {
        ret Status::Ok
    }
    ret Status::Denied
}
"#,
    );

    // 5. aether-http
    td.write(
        "crates/aether-http/Word.toml",
        r#"
[crate]
name = "aether-http"
deps = ["aether-core", "aether-buf", "aether-net"]
"#,
    );
    td.write(
        "crates/aether-http/src/lib.word",
        r#"
use aether_core::Header;
struct Error { status: i64 }
fn helper() -> i64 { ret 5 }
pub fn handle_req(code: i64) -> i64 {
    let h: Header = Header { code: code, len: aether_buf::DOUBLE_HDR };
    let st: aether_core::Status = aether_net::check_hdr(h);
    match st {
        aether_core::Status::Ok => { ret 200 + helper() }
        _ => { ret 403 }
    }
}
"#,
    );

    // 6. aether-auth
    td.write(
        "crates/aether-auth/Word.toml",
        r#"
[crate]
name = "aether-auth"
deps = ["aether-core", "aether-crypto", "aether-http"]
"#,
    );
    td.write(
        "crates/aether-auth/src/lib.word",
        r#"
struct Error { reason: i64 }
fn helper() -> i64 { ret 6 }
pub fn authorize(token: i64) -> i64 {
    let d: i64 = aether_crypto::digest(token);
    ret aether_http::handle_req(d) + helper()
}
"#,
    );

    // 7. aether-router
    td.write(
        "crates/aether-router/Word.toml",
        r#"
[package]
name = "aether-router"
[dependencies]
aether-http = "../aether-http"
aether-auth = { path = "../aether-auth" }
"#,
    );
    td.write(
        "crates/aether-router/src/lib.word",
        r#"
struct Error { route: i64 }
fn helper() -> i64 { ret 7 }
pub fn dispatch(token: i64) -> i64 {
    ret aether_auth::authorize(token) + aether_http::handle_req(1) + helper()
}
"#,
    );

    // 8. aether-metrics
    td.write(
        "crates/aether-metrics/Word.toml",
        r#"
[crate]
name = "aether-metrics"
deps = ["aether-core"]
"#,
    );
    td.write(
        "crates/aether-metrics/src/lib.word",
        r#"
struct Error { metric: i64 }
fn helper() -> i64 { ret 8 }
pub fn record(x: i64) -> i64 {
    ret aether_core::score(x) + helper()
}
"#,
    );

    // 9. aether-linux-io (linux-x64 only!)
    td.write(
        "crates/aether-linux-io/Word.toml",
        r#"
[package]
name = "aether-linux-io"
targets = ["linux-x64"]
allowed_effects = ["mem", "io", "os"]
deps = ["aether-core"]
"#,
    );
    td.write(
        "crates/aether-linux-io/src/lib.word",
        r#"
struct Error { errno: i64 }
fn helper() -> i64 { ret 9 }
pub fn linux_ping(x: i64) -> i64 eff { io } {
    ret aether_core::score(x) + helper()
}
"#,
    );

    // 10. aether-app (explicit workspace member in apps/aether-app, bin crate)
    td.write(
        "apps/aether-app/Word.toml",
        r#"
[package]
name = "aether-app"
kind = "bin"
deps = ["aether-router", "aether-metrics", "aether-core"]
"#,
    );
    td.write(
        "apps/aether-app/src/main.word",
        r#"
use aether_core::Conn;
struct Error { exit: i64 }
fn helper() -> i64 { ret 10 }
fn main() -> i64 {
    let c: Conn@Open = new Conn@Open;
    transition c -> Closed;
    consume c;
    ret aether_router::dispatch(5) + aether_metrics::record(2) + helper()
}
"#,
    );
}

#[test]
fn test_ten_crate_aether_workspace_full_pipeline() {
    let td = TempDir::new("aether_10_crates");
    build_ten_crate_aether_workspace(&td, 1, "x >= 0");

    let ws = ResolvedWorkspace::load(td.path()).expect("10-crate workspace should resolve");
    assert_eq!(ws.crates.len(), 10);

    // Verify Kahn's topological order: dependencies strictly before dependents + deterministic tie-breaking.
    let order = &ws.graph.topo_order;
    assert_eq!(order.len(), 10);
    let pos: BTreeMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    for (cname, spec) in &ws.graph.crates {
        for dep in &spec.deps {
            assert!(
                pos[dep.as_str()] < pos[cname.as_str()],
                "dep '{}' must precede dependent '{}' in topo order {:?}",
                dep,
                cname,
                order
            );
        }
    }
    // Exact deterministic tie-breaking check: aether-core is sole root; next ready set is
    // {aether-buf, aether-crypto, aether-linux-io, aether-metrics}, so aether-buf comes 2nd!
    assert_eq!(order[0], "aether-core");
    assert_eq!(order[1], "aether-buf");

    // Target filtering: wasm32 excludes linux-x64-only `aether-linux-io`.
    let wasm_crates = ws
        .graph
        .filter_for_target("wasm32")
        .expect("wasm32 filter should succeed");
    assert_eq!(wasm_crates.len(), 9);
    assert!(!wasm_crates.iter().any(|c| c == "aether-linux-io"));

    let linux_crates = ws
        .graph
        .filter_for_target("linux-x64")
        .expect("linux-x64 filter should succeed");
    assert_eq!(linux_crates.len(), 10);

    // Check cross-crate NamedArray & ArrayRepeatConst resolution in aether-buf.
    let buf_crate = &ws.crates["aether-buf"];
    let frame_struct = buf_crate
        .own_program
        .structs
        .iter()
        .find(|s| s.name == "aether_buf__FrameBuf")
        .expect("FrameBuf struct");
    assert_eq!(frame_struct.fields[0].1, Type::Array(Box::new(Type::U8), 16));
    assert_eq!(frame_struct.fields[1].1, Type::Array(Box::new(Type::U8), 32));
    let buf_fn = buf_crate
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "aether_buf__buf_size")
        .expect("buf_size fn");
    match &buf_fn.body[0].kind {
        StmtKind::Let { ty, value, .. } => {
            assert_eq!(*ty, Type::Array(Box::new(Type::U8), 16));
            assert!(matches!(value.kind, ExprKind::ArrayRepeat(_, 16)));
        }
        other => panic!("expected Let, got {:?}", other),
    }
    match &buf_fn.body[1].kind {
        StmtKind::Let { ty, value, .. } => {
            assert_eq!(*ty, Type::Array(Box::new(Type::U8), 32));
            assert!(matches!(value.kind, ExprKind::ArrayRepeat(_, 32)));
        }
        other => panic!("expected Let, got {:?}", other),
    }

    // Check SourceMap tracks exact (crate_name, file_path) for every AST span!
    let core_ops_fn = ws.crates["aether-core"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "aether_core__score")
        .unwrap();
    let (mapped_crate, mapped_path) = ws
        .source_map
        .get(core_ops_fn.span.file_id)
        .expect("span file_id in SourceMap");
    assert_eq!(mapped_crate, "aether-core");
    assert!(mapped_path.ends_with("c_ops.word"));

    let body_of = |program: &Program, name: &str| {
        let f = program.functions.iter().find(|f| f.name == name);
        format!("{:?}", f.unwrap_or_else(|| panic!("no function {name}")).body)
    };
    let app_verify = &ws.crates["aether-app"].verify_program;
    let router = &ws.crates["aether-router"].resolved_program;
    assert_eq!(
        body_of(app_verify, "aether_router__dispatch"),
        body_of(router, "aether_router__dispatch")
    );
    assert!(app_verify
        .functions
        .iter()
        .any(|f| f.name == "aether_router__dispatch" && !f.body.is_empty()));
    assert!(app_verify
        .functions
        .iter()
        .any(|f| f.name == "main" && !f.body.is_empty()));

    // Link aether-app for wasm32 (succeeds, excludes aether-linux-io) and check 0 collisions across all helpers & Error structs!
    let linked = ws
        .linked_program("aether-app", "wasm32")
        .expect("linked_program for wasm32");
    assert!(linked.functions.iter().any(|f| f.name == "main"));
    // Every surviving crate in aether-app's closure (9 crates) has its own mangled `helper` and `Error` with 0 collisions.
    let fn_names: BTreeSet<&str> = linked.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fn_names.len(), linked.functions.len());
    let helper_count = linked
        .functions
        .iter()
        .filter(|f| f.name.ends_with("__helper"))
        .count();
    assert_eq!(helper_count, 9);
    let error_struct_count = linked
        .structs
        .iter()
        .filter(|s| s.name.ends_with("__Error"))
        .count();
    assert_eq!(error_struct_count, 9);
    // Confirm all 10 crates individually resolved their own private helper too:
    assert!(ws.crates["aether-linux-io"]
        .own_program
        .functions
        .iter()
        .any(|f| f.name == "aether_linux_io__helper"));
}

#[test]
fn test_crate_abi_hash_invariance_and_contract_sensitivity() {
    let td1 = TempDir::new("abi_base");
    build_ten_crate_aether_workspace(&td1, 1, "x >= 0");
    let ws1 = ResolvedWorkspace::load(td1.path()).unwrap();

    // Edit ONLY a private function body in aether-core (1 -> 99):
    // aether-core's AND downstream crates' crate_abi_hash MUST stay IDENTICAL!
    let td2 = TempDir::new("abi_priv_edit");
    build_ten_crate_aether_workspace(&td2, 99, "x >= 0");
    let ws2 = ResolvedWorkspace::load(td2.path()).unwrap();

    assert_eq!(
        ws1.crates["aether-core"].crate_abi_hash,
        ws2.crates["aether-core"].crate_abi_hash,
        "editing a private body must NOT change crate_abi_hash"
    );
    assert_eq!(
        ws1.crates["aether-app"].crate_abi_hash,
        ws2.crates["aether-app"].crate_abi_hash,
        "downstream crate_abi_hash must remain unchanged when upstream private body changes"
    );

    // Edit `pub fn score`'s `req` contract (`x >= 0` -> `x >= 10`):
    // aether-core's AND downstream crates' crate_abi_hash MUST CHANGE!
    let td3 = TempDir::new("abi_pub_edit");
    build_ten_crate_aether_workspace(&td3, 1, "x >= 10");
    let ws3 = ResolvedWorkspace::load(td3.path()).unwrap();

    assert_ne!(
        ws1.crates["aether-core"].crate_abi_hash,
        ws3.crates["aether-core"].crate_abi_hash,
        "editing a pub fn contract MUST change crate_abi_hash"
    );
    assert_ne!(
        ws1.crates["aether-app"].crate_abi_hash,
        ws3.crates["aether-app"].crate_abi_hash,
        "changing upstream ABI hash MUST propagate into downstream crate_abi_hash"
    );
}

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
fn test_missing_dependency_manifest_and_source() {
    // 1. Missing dep in Word.toml
    let td = TempDir::new("dep_missing_manifest");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/a/Word.toml",
        "[crate]\nname = \"a\"\ndeps = [\"nonexistent\"]\n",
    );
    td.write("crates/a/src/lib.word", "pub fn f() -> i64 { ret 1 }\n");
    let err = WorkspaceGraph::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::DepMissing);
    assert!(err.fix_hint.is_some());

    // 2. Phantom transitive dep referenced in source without declaring direct dep in Word.toml
    let td2 = TempDir::new("dep_missing_source");
    td2.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td2.write("crates/base/Word.toml", "[crate]\nname = \"base\"\n");
    td2.write("crates/base/src/lib.word", "pub fn base_fn() -> i64 { ret 1 }\n");
    td2.write(
        "crates/mid/Word.toml",
        "[crate]\nname = \"mid\"\ndeps = [\"base\"]\n",
    );
    td2.write(
        "crates/mid/src/lib.word",
        "pub fn mid_fn() -> i64 { ret base::base_fn() }\n",
    );
    td2.write(
        "crates/top/Word.toml",
        "[crate]\nname = \"top\"\ndeps = [\"mid\"]\n",
    );
    td2.write(
        "crates/top/src/main.word",
        "fn main() -> i64 { ret base::base_fn() }\n",
    );
    let err2 = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::DepMissing);
    assert!(err2.fix_hint.as_deref().unwrap_or("").contains("base"));
}

#[test]
fn test_cycle_detection_reports_cycle_path() {
    let td = TempDir::new("cycle_3");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/alpha/Word.toml", "[crate]\nname = \"alpha\"\ndeps = [\"beta\"]\n");
    td.write("crates/alpha/src/lib.word", "pub fn a() -> i64 { ret 1 }\n");
    td.write("crates/beta/Word.toml", "[crate]\nname = \"beta\"\ndeps = [\"gamma\"]\n");
    td.write("crates/beta/src/lib.word", "pub fn b() -> i64 { ret 2 }\n");
    td.write("crates/gamma/Word.toml", "[crate]\nname = \"gamma\"\ndeps = [\"alpha\"]\n");
    td.write("crates/gamma/src/lib.word", "pub fn c() -> i64 { ret 3 }\n");

    let err = WorkspaceGraph::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::Cycle);
    assert!(err.message.contains("alpha"));
    assert!(err.message.contains("beta"));
    assert!(err.message.contains("gamma"));
    assert!(err.message.contains("->"));
}

#[test]
fn test_target_filtering_rejects_incompatible_dependency() {
    let td = TempDir::new("target_err");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/os-only/Word.toml",
        "[package]\nname = \"os-only\"\ntargets = [\"linux-x64\"]\n",
    );
    td.write("crates/os-only/src/lib.word", "pub fn sys() -> i64 { ret 1 }\n");
    td.write(
        "crates/wasm-app/Word.toml",
        "[package]\nname = \"wasm-app\"\nkind = \"bin\"\ntargets = [\"wasm32\", \"linux-x64\"]\ndeps = [\"os-only\"]\n",
    );
    td.write(
        "crates/wasm-app/src/main.word",
        "fn main() -> i64 { ret os_only::sys() }\n",
    );

    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let err = ws.graph.filter_for_target("wasm32").unwrap_err();
    assert_eq!(err.code, PkgErrorCode::TargetUnsupported);
    let err_link = ws.linked_program("wasm-app", "wasm32").unwrap_err();
    assert_eq!(err_link.code, PkgErrorCode::TargetUnsupported);
    // linux-x64 succeeds!
    assert!(ws.linked_program("wasm-app", "linux-x64").is_ok());
}

#[test]
fn test_dce_strips_100_unused_functions_and_types() {
    let td = TempDir::new("dce_100");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/big-lib/Word.toml", "[crate]\nname = \"big-lib\"\n");

    let mut lib_src = String::new();
    lib_src.push_str("pub const USED_C: i64 = 7;\n");
    lib_src.push_str("pub const DEAD_C: i64 = 999;\n");
    lib_src.push_str("pub struct UsedStruct { v: i64 }\n");
    lib_src.push_str("pub struct DeadStruct { v: i64 }\n");
    lib_src.push_str("pub enum UsedEnum { Ok = 1 }\n");
    lib_src.push_str("pub enum DeadEnum { Never = 2 }\n");
    lib_src.push_str("fn used_leaf(u: UsedStruct) -> i64 { ret u.v + USED_C }\n");
    lib_src.push_str(
        "pub fn used_entry() -> i64 { let e: UsedEnum = UsedEnum::Ok; let s: UsedStruct = UsedStruct { v: 3 }; match e { UsedEnum::Ok => { ret used_leaf(s) } _ => { ret 0 } } }\n",
    );
    for i in 0..100 {
        lib_src.push_str(&format!(
            "pub fn unused_fn_{i}(x: i64) -> i64 {{ let d: DeadStruct = DeadStruct {{ v: x + DEAD_C }}; let de: DeadEnum = DeadEnum::Never; match de {{ DeadEnum::Never => {{ ret d.v }} _ => {{ ret 0 }} }} }}\n",
            i = i
        ));
    }
    td.write("crates/big-lib/src/lib.word", &lib_src);

    td.write(
        "crates/tiny-bin/Word.toml",
        "[package]\nname = \"tiny-bin\"\nkind = \"bin\"\ndeps = [\"big-lib\"]\n",
    );
    td.write(
        "crates/tiny-bin/src/main.word",
        "fn main() -> i64 { ret big_lib::used_entry() }\n",
    );

    let ws = ResolvedWorkspace::load(td.path()).unwrap();
    let mut linked = ws.linked_program("tiny-bin", "linux-x64").unwrap();
    assert_eq!(linked.functions.len(), 103); // main + used_entry + used_leaf + 100 unused

    let stats = eliminate_dead_code(&mut linked, &["main"]);
    assert_eq!(stats.functions_before, 103);
    assert_eq!(stats.functions_after, 3);
    assert_eq!(stats.functions_removed, 100);
    assert_eq!(stats.structs_after, 1);
    assert_eq!(stats.structs_removed, 1);
    assert_eq!(stats.enums_after, 1);
    assert_eq!(stats.enums_removed, 1);
    assert_eq!(stats.consts_after, 1);
    assert_eq!(stats.consts_removed, 1);

    let surviving_fns: Vec<&str> = linked.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(
        surviving_fns,
        vec!["big_lib__used_leaf", "big_lib__used_entry", "main"]
    );
}

#[test]
fn test_checked_const_eval_rejects_overflow_and_cycles() {
    let td = TempDir::new("const_overflow");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/c/Word.toml", "[crate]\nname = \"c\"\n");
    td.write(
        "crates/c/src/lib.word",
        "pub const BOOM: i64 = 9223372036854775807 + 1;\npub fn f() -> i64 { ret 0 }\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ConstEval);

    td.write(
        "crates/c/src/lib.word",
        "const A: i64 = B + 1;\nconst B: i64 = A + 1;\npub fn f() -> i64 { ret 0 }\n",
    );
    let err2 = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err2.code, PkgErrorCode::ConstEval);

    // Negative cross-crate array length constant must fail closed with E_CONST_EVAL.
    let td2 = TempDir::new("const_neg_cross");
    td2.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td2.write("crates/a/Word.toml", "[crate]\nname = \"a\"\n");
    td2.write("crates/a/src/lib.word", "pub const NEG: i64 = -4;\n");
    td2.write(
        "crates/b/Word.toml",
        "[crate]\nname = \"b\"\ndeps = [\"a\"]\n",
    );
    td2.write(
        "crates/b/src/lib.word",
        "use a::NEG;\npub fn f() -> i64 { let x: [u8; NEG] = [0; NEG]; ret 0 }\n",
    );
    let err3 = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(err3.code, PkgErrorCode::ConstEval);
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
    td.write("crates/attacker/Word.toml", "[crate]\nname = \"attacker\"\n");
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
    let ws = ResolvedWorkspace::load(td.path()).expect("qualified pub struct literal should resolve");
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
fn test_lexer_and_parser_errors_populate_line_col_and_fix_hint() {
    // 1. Parser error on line 3, col 18 (`let y: i64 = ;`)
    let td = TempDir::new("parse_err_loc");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/bad/Word.toml", "[crate]\nname = \"bad\"\n");
    td.write(
        "crates/bad/src/lib.word",
        "pub fn ok() -> i64 {\n    let x: i64 = 1;\n    let y: i64 = ;\n    ret x\n}\n",
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ParseError);
    assert!(err.file.is_some());
    assert_eq!(err.line, Some(3));
    assert_eq!(err.col, Some(18));
    assert!(
        err.fix_hint.as_deref().map(|s| !s.is_empty()).unwrap_or(false),
        "parser error must populate actionable fix_hint"
    );

    // 2. Lexer error on line 2, col 5 (unexpected character `$`)
    td.write(
        "crates/bad/src/lib.word",
        "pub fn ok() -> i64 {\n    $bad\n}\n",
    );
    let lex_err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(lex_err.code, PkgErrorCode::ParseError);
    assert_eq!(lex_err.line, Some(2));
    assert_eq!(lex_err.col, Some(5));
    assert!(
        lex_err
            .fix_hint
            .as_deref()
            .map(|s| !s.is_empty())
            .unwrap_or(false),
        "lexer error must populate actionable fix_hint"
    );
}

#[test]
fn test_let_match_resolution_and_dce() {
    let td = TempDir::new("let_match_dce");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/lib-m/Word.toml", "[crate]\nname = \"lib-m\"\n");
    td.write(
        "crates/lib-m/src/lib.word",
        r#"
pub enum Kind { A = 1, B = 2 }
pub enum DeadEnum { X = 9 }
pub const BONUS: i64 = 10;
pub const UNUSED_C: i64 = 99;
pub fn live_arm(v: i64) -> i64 { ret v + BONUS }
pub fn dead_fn(v: i64) -> i64 { ret v + UNUSED_C }
"#,
    );
    td.write(
        "crates/app-m/Word.toml",
        "[package]\nname = \"app-m\"\nkind = \"bin\"\ndeps = [\"lib-m\"]\n",
    );
    td.write(
        "crates/app-m/src/main.word",
        r#"
use lib_m::Kind;
fn main() -> i64 {
    let k: Kind = Kind::A;
    let out: i64 = match k {
        Kind::A => lib_m::live_arm(5),
        _ => 0,
    };
    ret out
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path()).expect("LetMatch workspace should resolve");
    let main_fn = ws.crates["app-m"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap();
    assert!(
        matches!(main_fn.body[1].kind, StmtKind::LetMatch { .. }),
        "expected StmtKind::LetMatch in main body"
    );

    let (linked, stats) = ws
        .linked_program_with_dce("app-m", "linux-x64")
        .expect("linked_program_with_dce should succeed");

    // DCE MUST retain `lib_m__live_arm`, `lib_m__Kind`, `lib_m__BONUS` referenced inside LetMatch,
    // and strip `lib_m__dead_fn`, `lib_m__DeadEnum`, `lib_m__UNUSED_C`!
    assert_eq!(stats.functions_after, 2);
    assert_eq!(stats.functions_removed, 1);
    assert!(linked.functions.iter().any(|f| f.name == "lib_m__live_arm"));
    assert!(!linked.functions.iter().any(|f| f.name == "lib_m__dead_fn"));
    assert!(linked.enums.iter().any(|e| e.name == "lib_m__Kind"));
    assert!(!linked.enums.iter().any(|e| e.name == "lib_m__DeadEnum"));
    assert!(linked.consts.iter().any(|c| c.name == "lib_m__BONUS"));
    assert!(!linked.consts.iter().any(|c| c.name == "lib_m__UNUSED_C"));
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

#[test]
fn test_cross_crate_payload_enum_resolution_match_binding_and_fs_net_builtins() {
    let td = TempDir::new("cross_crate_payload_enum");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", "[crate]\nname = \"dep\"\n");
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub struct Payload { dx: i64, dy: i64 }
pub enum Event {
    Tick = 0,
    Delta(Payload) = 1,
    Code(i64) = 2,
}
pub fn make_code(n: i64) -> Event {
    ret Event::Code(n)
}
"#,
    );
    td.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\ndeps = [\"dep\"]\n",
    );
    // Test 3-segment `dep::Event::Delta(expr)`, 2-segment `Event::Code(expr)` via `use`,
    // MatchArm.binding shadowing a crate-local const `SHADOW`, and `fs.`/`net.` builtins!
    td.write(
        "crates/app/src/main.word",
        r#"
use dep::Event;
const SHADOW: i64 = 999;
fn main() -> i64 {
    let p: dep::Payload = dep::Payload { dx: 10, dy: 32 };
    let e1: dep::Event = dep::Event::Delta(p);
    let e2: Event = Event::Code(7);
    let fd: i64 = fs.open(0);
    let sock: i64 = net.socket(2);
    let a: i64 = match e1 {
        dep::Event::Delta(SHADOW) => SHADOW.dx + SHADOW.dy,
        dep::Event::Code(v) => v,
        dep::Event::Tick => 0,
    };
    match e2 {
        Event::Code(c) => { ret a + c + fd + sock }
        _ => { ret 0 }
    }
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("cross-crate payload enum and fs/net builtins should resolve");

    // Verify `dep::Event` variant payload type was mangled to `dep__Payload`.
    let dep_enum = ws.crates["dep"]
        .own_program
        .enums
        .iter()
        .find(|e| e.name == "dep__Event")
        .expect("dep__Event");
    assert_eq!(dep_enum.variants[0].payload, None);
    assert_eq!(
        dep_enum.variants[1].payload,
        Some(Type::Struct("dep__Payload".to_string()))
    );
    assert_eq!(dep_enum.variants[2].payload, Some(Type::I64));

    // Verify 3-segment `dep::Event::Delta(p)` resolved `enum_name` to `dep__Event` with `payload: Some(Var("p"))`.
    let main_fn = ws.crates["app"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main fn");
    match &main_fn.body[1].kind {
        StmtKind::Let { ty, value, .. } => {
            assert_eq!(*ty, Type::Enum("dep__Event".to_string()));
            match &value.kind {
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    payload,
                    ..
                } => {
                    assert_eq!(enum_name, "dep__Event");
                    assert_eq!(variant, "Delta");
                    assert!(payload.is_some());
                }
                other => panic!("expected EnumVariant, got {:?}", other),
            }
        }
        other => panic!("expected Let, got {:?}", other),
    }

    // Verify MatchArm.binding `SHADOW` was NOT mangled into `app__SHADOW`!
    match &main_fn.body[5].kind {
        StmtKind::LetMatch { arms, .. } => {
            assert_eq!(arms[0].binding.as_deref(), Some("SHADOW"));
            // Body should reference local `SHADOW.dx + SHADOW.dy`, NOT `app__SHADOW`.
            let body_src = match &arms[0].body[0].kind {
                StmtKind::Expr(e) => e.to_source(),
                other => panic!("expected Expr stmt in LetMatch arm, got {:?}", other),
            };
            assert!(
                !body_src.contains("app__SHADOW"),
                "MatchArm binding SHADOW must NOT be rewritten to global const: {}",
                body_src
            );
            assert!(body_src.contains("SHADOW.dx"));
        }
        other => panic!("expected LetMatch, got {:?}", other),
    }

    // Verify DCE does NOT falsely retain dead `app__SHADOW` const (since SHADOW was shadowed by MatchArm.binding)
    // and succeeds cleanly with `fs.open` / `net.socket` builtins!
    let (linked, _stats) = ws
        .linked_program_with_dce("app", "linux-x64")
        .expect("linked_program_with_dce should succeed");
    assert!(
        !linked.consts.iter().any(|c| c.name == "app__SHADOW"),
        "dead const shadowed by MatchArm.binding must be stripped by DCE"
    );
}

#[test]
fn test_payload_enum_abi_hash_sensitivity_and_dce_preservation() {
    let make_ws = |td: &TempDir, payload_ty: &str| {
        td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        td.write("crates/ev/Word.toml", "[crate]\nname = \"ev\"\n");
        td.write(
            "crates/ev/src/lib.word",
            &format!(
                r#"
pub struct PayloadStruct {{ v: {payload_ty} }}
pub struct DeadStruct {{ unused: i64 }}
pub enum LiveEnum {{
    Empty = 0,
    Data(PayloadStruct) = 1,
}}
pub enum DeadEnum {{
    Unused(DeadStruct) = 0,
}}
pub const PAYLOAD_SEED: i64 = 42;
pub const DEAD_SEED: i64 = 99;
pub fn seed_val() -> i64 {{ ret PAYLOAD_SEED }}
pub fn make_empty() -> LiveEnum {{ ret LiveEnum::Empty }}
pub fn make_tagged() -> LiveEnum {{
    let p: PayloadStruct = PayloadStruct {{ v: 1 }};
    ret LiveEnum::Data(p)
}}
"#,
                payload_ty = payload_ty
            ),
        );
        td.write(
            "crates/bin-app/Word.toml",
            "[package]\nname = \"bin-app\"\nkind = \"bin\"\ndeps = [\"ev\"]\n",
        );
        // Note: `main` NEVER mentions `PayloadStruct` directly — ONLY `ev::LiveEnum` via `ev::make_empty()`!
        td.write(
            "crates/bin-app/src/main.word",
            r#"
fn main() -> i64 {
    let e: ev::LiveEnum = ev::make_empty();
    match e {
        ev::LiveEnum::Empty => { ret 0 }
        ev::LiveEnum::Data(p) => { ret p.v }
    }
}
"#,
        );
    };

    let td1 = TempDir::new("payload_abi_1");
    make_ws(&td1, "i64");
    let ws1 = ResolvedWorkspace::load(td1.path()).expect("ws1 load");

    // 1. Changing PayloadStruct field type (transitively inside `pub enum LiveEnum`) MUST change
    // BOTH `ev`'s AND `bin-app`'s `crate_abi_hash`!
    let td2 = TempDir::new("payload_abi_2");
    make_ws(&td2, "u8");
    let ws2 = ResolvedWorkspace::load(td2.path()).expect("ws2 load");
    assert_ne!(
        ws1.crates["ev"].crate_abi_hash,
        ws2.crates["ev"].crate_abi_hash,
        "changing struct type inside pub enum payload must change crate_abi_hash"
    );
    assert_ne!(
        ws1.crates["bin-app"].crate_abi_hash,
        ws2.crates["bin-app"].crate_abi_hash,
        "downstream crate_abi_hash must reflect upstream payload enum ABI change"
    );

    // 2. DCE MUST preserve `ev__PayloadStruct` ONLY because `ev__LiveEnum` references it in a variant payload,
    // while stripping `ev__DeadStruct`, `ev__DeadEnum`, `ev__DEAD_SEED`, and `ev__make_tagged`!
    let (linked, stats) = ws1
        .linked_program_with_dce("bin-app", "linux-x64")
        .expect("dce should succeed");
    assert!(
        linked.enums.iter().any(|e| e.name == "ev__LiveEnum"),
        "LiveEnum must survive DCE"
    );
    assert!(
        linked.structs.iter().any(|s| s.name == "ev__PayloadStruct"),
        "PayloadStruct referenced via LiveEnum variant payload must survive DCE"
    );
    assert!(
        !linked.structs.iter().any(|s| s.name == "ev__DeadStruct"),
        "DeadStruct must be stripped by DCE"
    );
    assert!(
        !linked.enums.iter().any(|e| e.name == "ev__DeadEnum"),
        "DeadEnum must be stripped by DCE"
    );
    assert_eq!(stats.structs_after, 1);
    assert_eq!(stats.structs_removed, 1);
    assert_eq!(stats.enums_after, 1);
    assert_eq!(stats.enums_removed, 1);

    // 3. Also verify DCE visits `ExprKind::EnumVariant.payload` expressions (retaining callees/consts inside payload).
    td1.write(
        "crates/bin-app/src/main.word",
        r#"
fn main() -> i64 {
    let e: ev::LiveEnum = ev::LiveEnum::Data(ev::PayloadStruct { v: ev::seed_val() });
    match e {
        ev::LiveEnum::Data(p) => { ret p.v }
        _ => { ret 0 }
    }
}
"#,
    );
    let ws3 = ResolvedWorkspace::load(td1.path()).expect("ws3 load");
    let (linked3, _) = ws3
        .linked_program_with_dce("bin-app", "linux-x64")
        .expect("dce ws3 should succeed");
    assert!(
        linked3.functions.iter().any(|f| f.name == "ev__seed_val"),
        "callee inside EnumVariant.payload must be preserved by DCE"
    );
    assert!(
        linked3.consts.iter().any(|c| c.name == "ev__PAYLOAD_SEED"),
        "const transitively used by callee inside EnumVariant.payload must be preserved by DCE"
    );
    assert!(!linked3.consts.iter().any(|c| c.name == "ev__DEAD_SEED"));
}

#[test]
fn test_manifest_path_traversal_rejected() {
    // 1. `entry = "../other/src/lib.word"` rejected
    let td = TempDir::new("traversal_entry");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/other/Word.toml", "[package]\nname = \"other\"\n");
    td.write("crates/other/src/lib.word", "pub fn ok() -> i64 { ret 1 }\n");
    td.write(
        "crates/evil/Word.toml",
        "[package]\nname = \"evil\"\nentry = \"../other/src/lib.word\"\n",
    );
    let err = WorkspaceGraph::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ManifestParse);

    // 2. Absolute `entry` rejected
    let err_abs = parse_manifest(
        "[package]\nname = \"evil\"\nentry = \"/etc/passwd\"\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_abs.code, PkgErrorCode::ManifestParse);

    // 3. `workspace.members` with `..` or absolute path rejected
    let err_mem = parse_manifest(
        "[workspace]\nmembers = [\"../outside\"]\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_mem.code, PkgErrorCode::ManifestParse);

    let err_mem_abs = parse_manifest(
        "[workspace]\nmembers = [\"/tmp/outside\"]\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_mem_abs.code, PkgErrorCode::ManifestParse);

    // 4. Sibling `[dependencies]` path inside workspace root works,
    //    while escaping `../../outside` outside workspace root is rejected!
    let outer = TempDir::new("traversal_dep_outer");
    outer.write("outside/Word.toml", "[package]\nname = \"outside\"\n");
    outer.write("outside/src/lib.word", "pub fn leak() -> i64 { ret 9 }\n");
    outer.write("ws/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    outer.write("ws/crates/lib-a/Word.toml", "[package]\nname = \"lib-a\"\n");
    outer.write("ws/crates/lib-a/src/lib.word", "pub fn val() -> i64 { ret 7 }\n");
    outer.write(
        "ws/crates/app/Word.toml",
        "[package]\nname = \"app\"\n[dependencies]\nlib-a = { path = \"../lib-a\" }\n",
    );
    outer.write(
        "ws/crates/app/src/main.word",
        "fn main() -> i64 { ret lib_a::val() }\n",
    );
    let ws_root = outer.path().join("ws");
    assert!(
        WorkspaceGraph::load(&ws_root).is_ok(),
        "sibling dep inside workspace root must work"
    );

    // Now point dependency outside `ws_root`
    outer.write(
        "ws/crates/app/Word.toml",
        "[package]\nname = \"app\"\n[dependencies]\noutside = { path = \"../../../outside\" }\n",
    );
    let err_escape = WorkspaceGraph::load(&ws_root).unwrap_err();
    assert_eq!(err_escape.code, PkgErrorCode::ManifestIo);
}

#[test]
fn test_non_injective_crate_names_rejected() {
    for bad in ["a--b", "a__b", "a-_b", "a_-b", "_lead", "trail_", "trail-"] {
        assert!(
            !crate::is_valid_crate_name(bad),
            "crate name '{}' must be rejected",
            bad
        );
        let toml = format!("[package]\nname = \"{}\"\n", bad);
        let err = parse_manifest(&toml, None, None).unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestParse);
    }
    for good in ["a", "a-b", "a_b", "aether-core", "x1_y2-z3"] {
        assert!(
            crate::is_valid_crate_name(good),
            "crate name '{}' must be accepted",
            good
        );
    }
}

#[test]
fn test_recursive_u8_const_range_bypass_rejected() {
    let td = TempDir::new("recursive_u8_const");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/c/Word.toml", "[package]\nname = \"c\"\n");
    td.write(
        "crates/c/src/lib.word",
        r#"
const A: i64 = B + 1;
const B: u8 = 300;
pub fn f() -> i64 { ret A }
"#,
    );
    let err = ResolvedWorkspace::load(td.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ConstEval);
    assert!(
        err.message.contains("0..=255"),
        "expected u8 range error, got: {}",
        err.message
    );
}

#[test]
fn test_multi_file_reverse_order_type_aliases() {
    let td = TempDir::new("reverse_type_aliases");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/t/Word.toml", "[package]\nname = \"t\"\n");
    td.write(
        "crates/t/src/a.word",
        "pub type B = A;\npub fn id(x: B) -> B { ret x }\n",
    );
    td.write("crates/t/src/b.word", "pub type A = i64;\n");

    let ws = ResolvedWorkspace::load(td.path()).expect("reverse-order multi-file aliases must resolve");
    let own = &ws.crates["t"].own_program;
    assert!(own.functions.iter().any(|f| f.name == "t__id"));
}

#[test]
fn test_duplicate_wildcard_use_and_local_type_shadowing() {
    let td = TempDir::new("dup_wildcard_and_shadow");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/dep/Word.toml", "[package]\nname = \"dep\"\n");
    td.write(
        "crates/dep/src/lib.word",
        r#"
pub struct Item { x: i64 }
pub type Val = bool;
pub fn helper() -> i64 { ret 42 }
"#,
    );
    td.write(
        "crates/app/Word.toml",
        "[package]\nname = \"app\"\ndeps = [\"dep\"]\n",
    );
    td.write(
        "crates/app/src/main.word",
        r#"
use dep::*;
use dep::*;
use dep::Val;

type Val = i64;

fn main() -> Val {
    let v: Val = helper();
    ret v
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("duplicate wildcard use and local type shadowing must succeed");
    let main_fn = ws.crates["app"]
        .own_program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main fn");
    // Local `type Val = i64` must NOT be overwritten by `use dep::Val` (`bool`).
    assert_eq!(main_fn.ret_ty, word_ast::ast::Type::I64);
}

#[test]
fn test_bin_dep_main_and_call_fn_vis_and_toml_line_numbers() {
    // 1. Bin crate depending on another bin crate's `pub fn main()`
    let td = TempDir::new("bin_dep_main");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/sub-bin/Word.toml",
        "[package]\nname = \"sub-bin\"\nkind = \"bin\"\n",
    );
    td.write(
        "crates/sub-bin/src/main.word",
        "pub fn main() -> i64 { ret 11 }\n",
    );
    td.write(
        "crates/top-bin/Word.toml",
        "[package]\nname = \"top-bin\"\nkind = \"bin\"\ndeps = [\"sub-bin\"]\n",
    );
    td.write(
        "crates/top-bin/src/main.word",
        "fn main() -> i64 { ret sub_bin::main() }\n",
    );
    let ws = ResolvedWorkspace::load(td.path()).expect("bin dep main should resolve");
    let linked = ws
        .linked_program("top-bin", "linux-x64")
        .expect("linked_program should succeed");
    assert!(linked.functions.iter().any(|f| f.name == "sub_bin__main"));
    assert!(linked.functions.iter().any(|f| f.name == "main"));

    // 2. Calling undeclared crate's mangled fn directly emits E_DEP_MISSING (not E_UNRESOLVED_SYMBOL)
    let td2 = TempDir::new("call_undeclared_mangled");
    td2.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td2.write("crates/other/Word.toml", "[package]\nname = \"other\"\n");
    td2.write("crates/other/src/lib.word", "pub fn f() -> i64 { ret 1 }\n");
    td2.write("crates/app/Word.toml", "[package]\nname = \"app\"\n");
    td2.write(
        "crates/app/src/main.word",
        "fn main() -> i64 { ret other__f() }\n",
    );
    let err = ResolvedWorkspace::load(td2.path()).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::DepMissing);

    // 3. TOML parser line numbers are exact (no off-by-one)
    let err_basic = parse_manifest("[package]\nname = \"unterminated\nkind = \"lib\"\n", None, None)
        .unwrap_err();
    assert_eq!(err_basic.line, Some(2));

    let err_lit = parse_manifest("[package]\nname = 'unterminated\nkind = \"lib\"\n", None, None)
        .unwrap_err();
    assert_eq!(err_lit.line, Some(2));

    let err_dup_sec =
        parse_manifest("[package]\nname = \"a\"\n[package]\nkind = \"lib\"\n", None, None)
            .unwrap_err();
    assert_eq!(err_dup_sec.line, Some(3));

    let err_dup_key =
        parse_manifest("[package]\nname = \"a\"\nname = \"b\"\n", None, None).unwrap_err();
    assert_eq!(err_dup_key.line, Some(3));
}

#[test]
fn test_phase1_builtin_os_handles_and_fn_dec_resolution() {
    let td = TempDir::new("phase1_handles_and_dec");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write(
        "crates/sys-lib/Word.toml",
        "[package]\nname = \"sys-lib\"\n",
    );
    td.write(
        "crates/sys-lib/src/lib.word",
        r#"
pub const DEC_BASE: i64 = 10;
pub const DEAD_CONST: i64 = 999;

pub fn countdown(n: i64) -> i64
    req n >= 0
    dec n + DEC_BASE
{
    if n == 0 {
        ret 0;
    }
    ret countdown(n - 1);
}

pub fn inspect_file(view f: File@Open) -> i64 {
    ret 1;
}

pub fn inspect_listener(view l: TcpListener@Open) -> i64 {
    ret 2;
}

pub fn inspect_stream(view s: TcpStream@Open) -> i64 {
    ret 3;
}

pub fn open_file_res() -> FileResult
    eff { fs }
{
    ret fs.open("/tmp/word_phase1_test", 0, 0);
}

pub fn listen_res(port: i64) -> TcpListenerResult
    eff { net }
{
    ret net.tcp_listen(port);
}

pub fn connect_res(port: i64) -> TcpStreamResult
    eff { net }
{
    ret net.tcp_connect(2130706433, port);
}
"#,
    );

    td.write(
        "crates/app-bin/Word.toml",
        "[package]\nname = \"app-bin\"\nkind = \"bin\"\ndeps = [\"sys-lib\"]\n",
    );
    td.write(
        "crates/app-bin/src/main.word",
        r#"
fn inspect_all(view f: File@Open, view l: TcpListener@Open, view s: TcpStream@Open) -> i64 {
    ret sys_lib::inspect_file(f) + sys_lib::inspect_listener(l) + sys_lib::inspect_stream(s);
}

fn main() -> i64
    eff { fs, net }
{
    let c: i64 = sys_lib::countdown(3);
    let direct_fs: i64 = match fs.open("/tmp/word_phase1_direct", 0, 0) {
        FileResult::Ok(f) => {
            let v: i64 = sys_lib::inspect_file(f);
            let _ = fs.close(f);
            v
        },
        FileResult::Err(_) => 0
    };
    let cross_res: i64 = match sys_lib::open_file_res() {
        FileResult::Ok(f) => {
            let r1: i64 = match sys_lib::listen_res(19990) {
                TcpListenerResult::Ok(l) => {
                    let r2: i64 = match sys_lib::connect_res(19990) {
                        TcpStreamResult::Ok(s) => {
                            let total: i64 = inspect_all(f, l, s);
                            let _ = net.close(s);
                            total
                        },
                        TcpStreamResult::Err(_) => 0
                    };
                    let _ = net.close(l);
                    r2
                },
                TcpListenerResult::Err(_) => 0
            };
            let _ = fs.close(f);
            r1
        },
        FileResult::Err(_) => 0
    };
    ret c + direct_fs + cross_res;
}
"#,
    );

    let ws = ResolvedWorkspace::load(td.path())
        .expect("workspace with fn dec and built-in OS handles should resolve");
    let mut linked = ws
        .linked_program("app-bin", "linux-x64")
        .expect("linked_program should succeed");

    let countdown = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__countdown")
        .expect("sys_lib__countdown");
    match countdown.decreases.as_ref().expect("decreases clause") {
        word_ast::ast::Expr {
            kind: ExprKind::BinOp(word_ast::ast::BinOp::Add, lhs, rhs),
            ..
        } => {
            assert!(matches!(&lhs.kind, ExprKind::Var(v) if v == "n"));
            assert!(matches!(&rhs.kind, ExprKind::Var(v) if v == "sys_lib__DEC_BASE"));
        }
        other => panic!("unexpected resolved decreases expr: {:?}", other),
    }

    let open_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__open_file_res")
        .expect("sys_lib__open_file_res");
    assert_eq!(open_fn.ret_ty, Type::Enum("FileResult".to_string()));

    let listen_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__listen_res")
        .expect("sys_lib__listen_res");
    assert_eq!(
        listen_fn.ret_ty,
        Type::Enum("TcpListenerResult".to_string())
    );

    let connect_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "sys_lib__connect_res")
        .expect("sys_lib__connect_res");
    assert_eq!(
        connect_fn.ret_ty,
        Type::Enum("TcpStreamResult".to_string())
    );

    let inspect_all = linked
        .functions
        .iter()
        .find(|f| f.name == "app_bin__inspect_all")
        .expect("app_bin__inspect_all");
    assert_eq!(
        inspect_all.params[0].ty,
        Type::Resource {
            name: "File".to_string(),
            state: "Open".to_string(),
        }
    );
    assert_eq!(
        inspect_all.params[1].ty,
        Type::Resource {
            name: "TcpListener".to_string(),
            state: "Open".to_string(),
        }
    );
    assert_eq!(
        inspect_all.params[2].ty,
        Type::Resource {
            name: "TcpStream".to_string(),
            state: "Open".to_string(),
        }
    );

    let main_fn = linked
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    match &main_fn.body[1].kind {
        StmtKind::LetMatch {
            scrutinee, arms, ..
        } => {
            assert!(matches!(
                &scrutinee.kind,
                ExprKind::Call { callee, .. } if callee == "fs.open"
            ));
            assert!(matches!(
                &arms[0].pattern.as_ref().expect("Ok pattern").kind,
                ExprKind::EnumVariant { enum_name, variant, .. }
                    if enum_name == "FileResult" && variant == "Ok"
            ));
            assert!(matches!(
                &arms[1].pattern.as_ref().expect("Err pattern").kind,
                ExprKind::EnumVariant { enum_name, variant, .. }
                    if enum_name == "FileResult" && variant == "Err"
            ));
        }
        other => panic!("expected LetMatch on fs.open, got {:?}", other),
    }

    let stats = eliminate_dead_code(&mut linked, &["main"]);
    assert_eq!(stats.consts_after, 1);
    assert_eq!(stats.consts_removed, 1);
    assert!(linked.consts.iter().any(|c| c.name == "sys_lib__DEC_BASE"));
    assert!(!linked.consts.iter().any(|c| c.name == "sys_lib__DEAD_CONST"));

    let td_bad = TempDir::new("phase1_bad_os_handle");
    td_bad.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td_bad.write("crates/bad/Word.toml", "[package]\nname = \"bad\"\n");
    td_bad.write(
        "crates/bad/src/lib.word",
        "pub fn bad_state(view f: File@Closed) -> i64 { ret 0; }\n",
    );
    let err_state = ResolvedWorkspace::load(td_bad.path()).unwrap_err();
    assert_eq!(err_state.code, PkgErrorCode::UnresolvedSymbol);
}


fn two_crate_ws(td: &TempDir, lib: &str, app: &str) {
    td.write("Word.toml", "[workspace]\nmembers = [\"dep\", \"app\"]\n");
    td.write("dep/Word.toml", "[package]\nname = \"dep\"\nkind = \"lib\"\n");
    td.write("dep/src/lib.word", lib);
    td.write(
        "app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\n[dependencies]\ndep = { path = \"../dep\" }\n",
    );
    td.write("app/src/main.word", app);
}

fn fn_names(prog: &word_ast::ast::Program) -> Vec<&str> {
    prog.functions.iter().map(|f| f.name.as_str()).collect()
}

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
    assert_eq!(wrap.params[0].ty.display(), "dep__Pair<u8, dep__Option<i64>>");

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
    assert_eq!(verify.consts.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["dep__HIDDEN"]);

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
        two_crate_ws(&td, GENERIC_LIB, &format!("fn main() -> i64 {{ ret {call} }}\n"));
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
        ("pub struct G { v: i64 }\n", "use dep::G\ndrop G(self) { }\nfn main() -> i64 { ret 0 }\n", PkgErrorCode::UnresolvedSymbol),
        ("pub struct G<T> { v: T }\ndrop G(self) { }\n", "fn main() -> i64 { ret 0 }\n", PkgErrorCode::UnresolvedSymbol),
    ];
    for (lib, app, code) in cases {
        let td = TempDir::new("drop_bad");
        two_crate_ws(&td, lib, app);
        assert_eq!(ResolvedWorkspace::load(td.path()).unwrap_err().code, code);
    }
    let td = TempDir::new("drop_dup");
    two_crate_ws(&td, "pub struct G { v: i64 }\ndrop G(self) { }\n", "fn main() -> i64 { ret 0 }\n");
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
        ("pub extern \"C\" fn f(x: i32) -> i32;\n", "extern \"C\" fn f(x: i64) -> i64;\n"),
        ("pub extern \"C\" fn f(x: i32) -> i32 { ret x }\n", "extern \"C\" fn f(x: i64) -> i64;\n"),
        ("pub extern \"C\" fn f(x: i32) -> i32 eff { io } { ret x }\n", "extern \"C\" fn f(x: i32) -> i32;\n"),
        ("extern \"C\" fn f() -> i32 { ret 1 }\n", "extern \"C\" fn f() -> i32 { ret 2 }\n"),
        (main, "extern \"C\" fn dep__secret() -> i64;\n"),
        (main, "extern \"C\" fn f() -> i64;\nextern \"C\" fn f() -> i32;\n"),
    ];
    for (i, (lib, app)) in cases.iter().enumerate() {
        let lib = if *lib == main { "pub fn x() -> i64 { ret 0 }\n" } else { lib };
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
    assert_eq!(pkg.allowed_effects, Some(BTreeSet::from(["ffi".to_string()])));

    let td = TempDir::new("typed_const");
    td.write("Word.toml", "[package]\nname = \"app\"\nkind = \"bin\"\n");
    td.write(
        "src/main.word",
        "const N: u32 = 4\nfn main() -> i64 { let a = [0; N]; ret 0 }\n",
    );
    ResolvedWorkspace::load(td.path()).unwrap();
    td.write("src/main.word", "const N: i8 = 200\nfn main() -> i64 { ret 0 }\n");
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
    assert!(linked.functions.iter().any(|f| f.name == "dep__Meter__m_inc"));
    assert!(linked.functions.iter().any(|f| f.name == "main"));
}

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
    assert_eq!(err_priv.code, PkgErrorCode::VisibilityDenied, "got: {:?}", err_priv);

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
    assert_eq!(err_pip.code, PkgErrorCode::PrivateInPublic, "got: {:?}", err_pip);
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
    assert_eq!(err.code, PkgErrorCode::OpaqueViolation, "IfExpr opaque mutation must fail: {:?}", err);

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
    assert_eq!(err2.code, PkgErrorCode::OpaqueViolation, "MatchExpr opaque mutation must fail: {:?}", err2);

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
        linked.functions.iter().any(|f| f.name == "dep__Item__i_Show__m_show"),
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
