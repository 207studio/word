use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use word_ast::ast::{ExprKind, Program, StmtKind, Type};

use crate::graph::WorkspaceGraph;
use crate::manifest::{parse_manifest, CrateKind};
use crate::resolve::ResolvedWorkspace;
use crate::test_support::TempDir;
use crate::{normalize_crate_ident, PkgErrorCode};

#[test]
fn workspace_keeps_origins_in_the_defining_file() {
    let dir = TempDir::new("workspace_origins");
    dir.write("Word.toml", "[workspace]\nmembers = [\"lib\"]\n");
    dir.write("lib/Word.toml", "[package]\nname = \"lib\"\n");
    dir.write("lib/src/a.word", "pub fn a() {}");
    dir.write(
        "lib/src/b.word",
        "// 🦀\r\npub fn b() {\tfor n in 0..2 { a() } }",
    );
    let ws = ResolvedWorkspace::load(dir.path()).unwrap();
    let file_id = ws.crates["lib"]
        .source_files
        .iter()
        .find(|(_, path)| path.ends_with("b.word"))
        .unwrap()
        .0;
    let table = ws.source_map.origins(file_id).unwrap();
    let (key, _) = table
        .iter()
        .find(|(key, _)| key.expansion_role == word_ast::ExpansionRole::ForIncrement)
        .unwrap();
    let range = table.range(key).unwrap();
    let source = ws.source_map.snapshot(file_id).unwrap();
    assert_eq!(source.slice(range), Some("for n in 0..2 { a() }"));
    assert_eq!(source.span(range.start).unwrap().file_id, file_id);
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
    assert_eq!(
        frame_struct.fields[0].1,
        Type::Array(Box::new(Type::U8), 16)
    );
    assert_eq!(
        frame_struct.fields[1].1,
        Type::Array(Box::new(Type::U8), 32)
    );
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
        format!(
            "{:?}",
            f.unwrap_or_else(|| panic!("no function {name}")).body
        )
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
        ws1.crates["aether-core"].crate_abi_hash, ws2.crates["aether-core"].crate_abi_hash,
        "editing a private body must NOT change crate_abi_hash"
    );
    assert_eq!(
        ws1.crates["aether-app"].crate_abi_hash, ws2.crates["aether-app"].crate_abi_hash,
        "downstream crate_abi_hash must remain unchanged when upstream private body changes"
    );

    // Edit `pub fn score`'s `req` contract (`x >= 0` -> `x >= 10`):
    // aether-core's AND downstream crates' crate_abi_hash MUST CHANGE!
    let td3 = TempDir::new("abi_pub_edit");
    build_ten_crate_aether_workspace(&td3, 1, "x >= 10");
    let ws3 = ResolvedWorkspace::load(td3.path()).unwrap();

    assert_ne!(
        ws1.crates["aether-core"].crate_abi_hash, ws3.crates["aether-core"].crate_abi_hash,
        "editing a pub fn contract MUST change crate_abi_hash"
    );
    assert_ne!(
        ws1.crates["aether-app"].crate_abi_hash, ws3.crates["aether-app"].crate_abi_hash,
        "changing upstream ABI hash MUST propagate into downstream crate_abi_hash"
    );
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
    td2.write(
        "crates/base/src/lib.word",
        "pub fn base_fn() -> i64 { ret 1 }\n",
    );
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
    td.write(
        "crates/alpha/Word.toml",
        "[crate]\nname = \"alpha\"\ndeps = [\"beta\"]\n",
    );
    td.write("crates/alpha/src/lib.word", "pub fn a() -> i64 { ret 1 }\n");
    td.write(
        "crates/beta/Word.toml",
        "[crate]\nname = \"beta\"\ndeps = [\"gamma\"]\n",
    );
    td.write("crates/beta/src/lib.word", "pub fn b() -> i64 { ret 2 }\n");
    td.write(
        "crates/gamma/Word.toml",
        "[crate]\nname = \"gamma\"\ndeps = [\"alpha\"]\n",
    );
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
    td.write(
        "crates/os-only/src/lib.word",
        "pub fn sys() -> i64 { ret 1 }\n",
    );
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
fn test_manifest_path_traversal_rejected() {
    // 1. `entry = "../other/src/lib.word"` rejected
    let td = TempDir::new("traversal_entry");
    td.write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    td.write("crates/other/Word.toml", "[package]\nname = \"other\"\n");
    td.write(
        "crates/other/src/lib.word",
        "pub fn ok() -> i64 { ret 1 }\n",
    );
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
    let err_mem =
        parse_manifest("[workspace]\nmembers = [\"../outside\"]\n", None, None).unwrap_err();
    assert_eq!(err_mem.code, PkgErrorCode::ManifestParse);

    let err_mem_abs =
        parse_manifest("[workspace]\nmembers = [\"/tmp/outside\"]\n", None, None).unwrap_err();
    assert_eq!(err_mem_abs.code, PkgErrorCode::ManifestParse);

    // 4. Sibling `[dependencies]` path inside workspace root works,
    //    while escaping `../../outside` outside workspace root is rejected!
    let outer = TempDir::new("traversal_dep_outer");
    outer.write("outside/Word.toml", "[package]\nname = \"outside\"\n");
    outer.write("outside/src/lib.word", "pub fn leak() -> i64 { ret 9 }\n");
    outer.write("ws/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    outer.write("ws/crates/lib-a/Word.toml", "[package]\nname = \"lib-a\"\n");
    outer.write(
        "ws/crates/lib-a/src/lib.word",
        "pub fn val() -> i64 { ret 7 }\n",
    );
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
    let err_basic = parse_manifest(
        "[package]\nname = \"unterminated\nkind = \"lib\"\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_basic.line, Some(2));

    let err_lit = parse_manifest(
        "[package]\nname = 'unterminated\nkind = \"lib\"\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_lit.line, Some(2));

    let err_dup_sec = parse_manifest(
        "[package]\nname = \"a\"\n[package]\nkind = \"lib\"\n",
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(err_dup_sec.line, Some(3));

    let err_dup_key =
        parse_manifest("[package]\nname = \"a\"\nname = \"b\"\n", None, None).unwrap_err();
    assert_eq!(err_dup_key.line, Some(3));
}

#[test]
fn pal_workspace_resolves_kit_and_requires_local_export() {
    let td = TempDir::new("pal_workspace");
    td.write("app/Word.toml", "name='app'\ndeps=['word-pal']\n[pal]\nabi=1\napp='app'\nfonts=[]\nassets=[]\nservices=['timer']\n");
    td.write(
        "kit/Word.toml",
        "name='word-pal'\nallowed_effects=['clock']\n",
    );
    td.write(
        "kit/src/lib.word",
        "pub fn pal_arm() -> i64 eff { clock } { ret 0; }",
    );
    let load = || {
        let graph = WorkspaceGraph::load_with_kits(
            &td.path().join("app"),
            "wasm32",
            None,
            crate::KitRoots {
                pal: Some(td.path().join("kit")),
                ui_core: None,
            },
        )
        .unwrap();
        ResolvedWorkspace::from_graph(graph)
    };
    td.write(
        "app/src/lib.word",
        "pub fn word_pal_v1_step() -> i64 { ret 0; }",
    );
    assert_eq!(load().unwrap_err().code, PkgErrorCode::InvalidEntry);
    td.write("app/src/lib.word", r#"use word_pal::pal_arm;
pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 eff { clock } { ret pal_arm(); }"#);
    let ws = load().unwrap();
    let program = &ws.crates["app"].verify_program;
    assert!(program
        .functions
        .iter()
        .any(|f| f.name == "word_pal__pal_arm" && f.crate_name == "word-pal"));
    assert!(program
        .functions
        .iter()
        .any(|f| f.name == "word_pal_v1_step" && f.crate_name == "app"));
    #[cfg(unix)]
    {
        td.write("outside.word", "pub fn other() {}");
        std::os::unix::fs::symlink(
            td.path().join("outside.word"),
            td.path().join("kit/src/link.word"),
        )
        .unwrap();
        assert_eq!(load().unwrap_err().code, PkgErrorCode::InvalidEntry);
    }
}
