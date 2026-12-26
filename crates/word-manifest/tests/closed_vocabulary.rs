use std::fs;
use std::path::{Path, PathBuf};

use word_manifest::manifest::{parse_manifest, TARGET_NAMES};
use word_manifest::{ManifestFile, PkgError, PkgErrorCode, WorkspaceGraph};

struct Fixture(PathBuf);

impl Fixture {
    fn new(label: &str) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("word-manifest-{label}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse(src: &str) -> Result<ManifestFile, PkgError> {
    parse_manifest(src, None, Some(Path::new("Word.toml")))
}

fn assert_unknown_target(src: &str, bad: &str, line: Option<usize>) {
    let err = parse(src).expect_err(src);
    assert_eq!(err.code, PkgErrorCode::ManifestParse, "{src}");
    assert_eq!(err.file.as_deref(), Some("Word.toml"), "{src}");
    assert_eq!(err.line, line, "{src}");
    assert!(
        err.message.contains(&format!("unknown target '{bad}'")),
        "{err}"
    );
    let hint = err.fix_hint.as_deref().expect("hint");
    for name in TARGET_NAMES {
        assert!(hint.contains(name), "{hint}");
    }
}

#[test]
fn unknown_targets_entry_is_rejected_in_every_package_form() {
    for bad in ["linux_x64", "Linux-X64", " linux-x64", "linux", "*", ""] {
        for header in ["[package]\n", "[crate]\n", ""] {
            let line = Some(2 + header.lines().count());
            let alone = format!("{header}name = 'p'\ntargets = ['{bad}']\n");
            assert_unknown_target(&alone, bad, line);
            let mixed = format!("{header}name = 'p'\ntargets = ['linux-x64', '{bad}']\n");
            assert_unknown_target(&mixed, bad, line);
        }
    }
}

#[test]
fn unknown_target_section_names_the_value_and_the_valid_set() {
    let src = "[package]\nname = 'p'\n[target.linux_x64]\nentry = 'src/a.word'\n";
    assert_unknown_target(src, "linux_x64", None);
}

#[test]
fn empty_targets_is_rejected_in_every_package_form() {
    for header in ["[package]\n", "[crate]\n", ""] {
        for list in ["[]", "[ ]", "[\n]"] {
            let err = parse(&format!("{header}name = 'p'\ntargets = {list}\n")).unwrap_err();
            assert_eq!(err.code, PkgErrorCode::ManifestParse);
            assert!(err.message.contains("`targets` cannot be empty"), "{err}");
            assert!(err.fix_hint.as_deref().unwrap().contains("linux-x64"));
        }
    }
}

#[test]
fn absent_and_valid_targets_keep_their_meaning() {
    let absent = parse("[package]\nname = 'p'\n").unwrap().package.unwrap();
    assert_eq!(absent.targets, None);
    for name in TARGET_NAMES {
        let src = format!(
            "[package]\nname = 'p'\ntargets = ['{name}']\n[target.{name}]\nentry = 'src/a.word'\n"
        );
        let pkg = parse(&src).unwrap().package.unwrap();
        assert!(pkg.targets.unwrap().iter().eq([name]));
        assert!(pkg.target_entries.contains_key(name));
    }
}

#[test]
fn bad_targets_fail_the_graph_for_members_path_deps_and_std_crates() {
    let bad = "[package]\nname = 'b'\ntargets = ['macos_arm64']\n";

    let member = Fixture::new("member");
    member.write("Word.toml", "[workspace]\nmembers = ['crates/*']\n");
    member.write("crates/b/Word.toml", bad);

    let path_dep = Fixture::new("path-dep");
    path_dep.write(
        "Word.toml",
        "[package]\nname = 'a'\n[dependencies]\nb = { path = 'b' }\n",
    );
    path_dep.write("b/Word.toml", bad);

    let std_dep = Fixture::new("std-dep");
    std_dep.write("app/Word.toml", "[package]\nname = 'a'\ndeps = ['b']\n");
    std_dep.write("std/Word.toml", "[workspace]\nmembers = ['crates/*']\n");
    std_dep.write("std/crates/b/Word.toml", bad);

    let std_root = fs::canonicalize(std_dep.0.join("std")).unwrap();
    for result in [
        WorkspaceGraph::load(&member.0),
        WorkspaceGraph::load(&path_dep.0),
        WorkspaceGraph::load_for_target(&std_dep.0.join("app"), "linux-x64", Some(&std_root)),
    ] {
        let err = result.unwrap_err();
        assert_eq!(err.code, PkgErrorCode::ManifestParse);
        assert!(
            err.message.contains("unknown target 'macos_arm64'"),
            "{err}"
        );
        assert!(err.file.as_deref().unwrap().ends_with("b/Word.toml"));
    }
}

#[test]
fn member_patterns_that_select_no_crate_are_rejected() {
    let ws = Fixture::new("glob");
    ws.write("crates/app/Word.toml", "[package]\nname = 'app'\n");
    for members in [
        "'zz*'",
        "'crates/ap'",
        "'crates/*x'",
        "'zz*', 'crates/lib*'",
    ] {
        ws.write(
            "Word.toml",
            &format!("[workspace]\nmembers = [{members}]\n"),
        );
        assert!(WorkspaceGraph::load(&ws.0).is_err(), "{members}");
    }
    ws.write("Word.toml", "[workspace]\nmembers = ['zz*']\n");
    let err = WorkspaceGraph::load(&ws.0).unwrap_err();
    assert_eq!(err.code, PkgErrorCode::ManifestParse);
    assert!(err.message.contains("zz*"), "{err}");

    for (src, expected) in [
        ("[workspace]\nmembers = ['zz*', 'crates/*']\n", vec!["app"]),
        (
            "[workspace]\nmembers = ['zz*']\n[package]\nname = 'root'\n",
            vec!["root"],
        ),
        ("[workspace]\nmembers = []\n", vec![]),
    ] {
        ws.write("Word.toml", src);
        assert_eq!(
            WorkspaceGraph::load(&ws.0).unwrap().topo_order,
            expected,
            "{src}"
        );
    }
}

fn collect_manifests(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        if kind.is_dir() {
            collect_manifests(&entry.path(), out);
        } else if entry.file_name() == "Word.toml" {
            out.push(entry.path());
        }
    }
}

#[test]
fn every_shipped_manifest_parses() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut manifests = Vec::new();
    for dir in ["std", "selfhost", "examples", "bench"] {
        collect_manifests(&repo.join(dir), &mut manifests);
    }
    assert!(manifests.iter().any(|p| p.ends_with("word-std/Word.toml")));
    for path in manifests {
        if let Err(err) = ManifestFile::load(&path) {
            panic!("{}: {err}", path.display());
        }
    }
}

const PAL: &str = "[package]\nname='demo'\nkind='lib'\n[pal]\nabi=1\napp='demo'\nfonts=['1:body','32767:title']\nassets=['4:icon']\nservices=['read','timer','image']\n";

#[test]
fn pal_schema_rejects_ambiguous_metadata_and_intersects_verified_services() {
    let pal = parse(PAL).unwrap().package.unwrap().pal.unwrap();
    assert_eq!(pal.fonts[&32767], "title");
    assert_eq!(pal.assets[&4], "icon");
    assert_eq!(
        pal.grants(&["read".into(), "write".into(), "image".into()].into()),
        34
    );
    assert_eq!(pal.grants(&Default::default()), 0);
    for (key, bad) in [
        ("abi=1", "abi=2"),
        ("abi=1", "abi='1'"),
        ("abi=1", "abi=01"),
        ("abi=1", ""),
        ("kind='lib'", "kind='bin'"),
        ("app='demo'", "app='../demo'"),
        ("app='demo'", "app='other'"),
        ("1:body", "0:body"),
        ("1:body", "32768:body"),
        ("1:body", "32767:other"),
        ("4:icon", "4:icon','4:other"),
        ("4:icon", "4:../icon"),
        ("4:icon", "-1:icon"),
        ("4:icon", "9223372036854775808:icon"),
        ("'timer'", "'read'"),
        ("'timer'", "'fs'"),
        ("'timer'", "true"),
        ("services=", "service="),
        ("assets=['4:icon']", "assets=['4:icon']\nhook='shell'"),
    ] {
        let src = PAL.replace(key, bad);
        assert_eq!(
            parse(&src).expect_err(&src).code,
            PkgErrorCode::ManifestParse
        );
    }
    assert!(parse("[workspace]\nmembers=[]\n[pal]\nabi=1").is_err());
}

#[test]
fn independent_ui_copies_remain_local_and_pal_graphs_reject_shadowing() {
    let fixture = Fixture::new("ui-copy");
    fixture.write("copy/Word.toml", "[workspace]\nmembers=['ui','draw']\n");
    fixture.write("copy/ui/Word.toml", "name='word-ui-core'\n");
    fixture.write(
        "copy/draw/Word.toml",
        "name='draw'\ndeps=['word-ui-core']\n",
    );
    fixture.write("ui/Word.toml", "name='word-ui-core'\n");
    let load = || {
        WorkspaceGraph::load_with_kits(
            &fixture.0.join("copy"),
            "wasm32",
            None,
            word_manifest::KitRoots {
                ui_core: Some(fixture.0.join("ui")),
                pal: None,
            },
        )
    };
    assert!(!load().unwrap().is_kit("word-ui-core"));
    fixture.write("copy/draw/Word.toml", PAL);
    assert_eq!(load().unwrap_err().code, PkgErrorCode::DuplicateCrate);
}

#[test]
fn kit_roots_resolve_only_canonical_packages_without_seal_privileges() {
    let fixture = Fixture::new("kits");
    let app = fixture.0.join("app");
    fixture.write("app/Word.toml", "name='app'\ndeps=['word_pal']\n");
    fixture.write("pal/Word.toml", "name='word-pal'\ndeps=['word-ui-core']\n");
    fixture.write("ui/Word.toml", "name='word-ui-core'\n");
    let load = || {
        WorkspaceGraph::load_with_kits(
            &app,
            "wasm32",
            None,
            word_manifest::KitRoots {
                pal: Some(fixture.0.join("pal")),
                ui_core: Some(fixture.0.join("ui")),
            },
        )
    };
    let graph = load().unwrap();
    assert_eq!(graph.topo_order, ["word-ui-core", "word-pal", "app"]);
    assert!(graph.is_kit("word-pal"));
    assert!(!graph.is_kit("app"));
    assert!(graph
        .crates
        .values()
        .all(|spec| spec.sealed_effects.is_empty()));
    assert_eq!(
        WorkspaceGraph::load(&app).unwrap_err().code,
        PkgErrorCode::DepMissing
    );
    for (text, code) in [
        (
            "name='word-ui-core'\ndeps=['word-pal']",
            PkgErrorCode::Cycle,
        ),
        ("name='word_ui_core'", PkgErrorCode::ManifestParse),
        (
            "name='word-ui-core'\nallowed_effects=['ffi']\nsealed_effects=['ffi']",
            PkgErrorCode::SealUntrusted,
        ),
        (
            "name='word-ui-core'\ndeps=['app']",
            PkgErrorCode::DepMissing,
        ),
        (
            "name='word-ui-core'\n[dependencies]\napp={path='../app'}",
            PkgErrorCode::DepMissing,
        ),
    ] {
        fixture.write("ui/Word.toml", text);
        assert_eq!(load().unwrap_err().code, code, "{text}");
    }
    fixture.write("app/Word.toml", "name='word_pal'\n");
    assert_eq!(load().unwrap_err().code, PkgErrorCode::DuplicateCrate);
}
