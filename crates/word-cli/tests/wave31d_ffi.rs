mod support;

use std::fs;
use std::path::Path;
use support::Scratch;
use word_manifest::{manifest::parse_manifest, PkgErrorCode};

fn verify(src: &str, ok: bool) -> String {
    let dir = Scratch::new();
    fs::write(dir.0.join("input.word"), src).unwrap();
    let out = dir
        .wordc(&[
            "verify",
            "input.word",
            "--format=agent",
            "--no-cache",
            "--jobs=1",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.success(), ok, "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn contracted_call_proves_caller_postcondition_and_reports_location() {
    let json = verify(
        r#"extern "C" fn probe(n: i64) -> i64 ens ret == n eff { ffi } req n >= 1;
fn main() -> i64 eff { ffi } ens ret == 7 {
    ret probe(7);
}"#,
        true,
    );
    assert!(json.contains(r#""ffi_calls": [{"caller": "main", "callee": "probe", "symbol": "probe", "file": "input.word", "line": 3, "col": 9}]"#), "{json}");
}

#[test]
fn each_call_must_satisfy_every_requirement() {
    let json = verify(
        r#"extern "C" {
    fn probe(n: i64) -> i64 req n >= 0 ens ret == n eff { ffi } req n <= 10;
}
fn main() -> i64 eff { ffi } {
    let x = probe(7);
    ret probe(11);
}"#,
        false,
    );
    assert!(
        json.contains("E_PRECOND_FAIL") && json.contains("n <= 10"),
        "{json}"
    );
}

#[test]
fn inout_postcondition_relates_the_old_and_new_values() {
    verify(
        r#"extern "C" fn add_one(inout x: i64) req x == 7 ens x == old(x) + 1;
fn main() -> i64 eff { ffi } ens ret == 8 {
    let x = 7;
    add_one(x);
    ret x;
}"#,
        true,
    );
}

#[test]
fn view_cannot_be_passed_as_inout() {
    let json = verify(
        r#"extern "C" fn change(inout x: i64);
fn bad(view x: i64) eff { ffi } { change(x); }"#,
        false,
    );
    assert!(json.contains("E_VIEW_MUTATE"), "{json}");
}

#[test]
fn ffi_and_declared_effects_are_both_required() {
    for effect in ["io", "ffi"] {
        let json = verify(
            &format!(
                r#"extern "C" fn read_num() -> i64 eff {{ io }};
fn main() -> i64 eff {{ {effect} }} {{ ret read_num(); }}"#
            ),
            false,
        );
        assert!(json.contains("E_EFFECT_DENIED"), "{json}");
    }
}

#[test]
fn manifest_resolves_paths_and_rejects_invalid_link_options() {
    let root = Path::new("/project/app");
    let parse = |link: &str| {
        parse_manifest(
            &format!("[package]\nname = \"app\"\nkind = \"bin\"\n[link]\n{link}\n"),
            Some(root),
            None,
        )
    };
    let link = parse("libs = [\"sqlite3\", \"m\"]\nsearch = [\"local lib\", \"/opt/lib\"]")
        .unwrap()
        .package
        .unwrap()
        .link
        .unwrap();
    assert_eq!(link.libs, ["sqlite3", "m"]);
    assert_eq!(
        link.search,
        [root.join("local lib"), Path::new("/opt/lib").to_path_buf()]
    );
    for bad in [
        "lib = [\"x\"]",
        "libs = \"x\"",
        "libs = [1]",
        "libs = [\"\"]",
        "libs = [\"-lx\"]",
        "libs = [\"a b\"]",
        "libs = [\"a\0b\"]",
        "search = [\"-Ltmp\"]",
        "search = [\"\"]",
        "search = [\"a\0b\"]",
        "search = [1]",
    ] {
        assert_eq!(
            parse(bad).unwrap_err().code,
            PkgErrorCode::ManifestParse,
            "{bad}"
        );
    }
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]
#[test]
fn sqlite_example_verifies_links_and_runs() {
    let dir = Scratch::new();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/ffi_sqlite3");
    for args in [
        &["ws", "verify", root][..],
        &["ws", "build", root, "--linker=system", "-o", "sqlite"][..],
    ] {
        let out = dir
            .wordc(args)
            .args(["--jobs=1", "--no-cache"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    let out = std::process::Command::new(dir.0.join("sqlite"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
}

#[test]
fn invalid_native_flags_fail_before_building() {
    let dir = Scratch::new();
    for flags in [
        &["--link-lib="][..],
        &["--link-lib", "-lsqlite3"],
        &["--link-search", "-other"],
        &["--link-search"],
    ] {
        let out = dir
            .wordc(&["ws", "build", "--format=agent", "--linker=system"])
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("E_CLI_USAGE"),
            "{out:?}"
        );
    }
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]
#[test]
fn native_flags_merge_with_the_selected_binary_dependencies() {
    let dir = Scratch::new();
    let write = |file: &str, src: &str| fs::write(dir.0.join(file), src).unwrap();
    write("Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    for (name, settings, source) in [
        (
            "dep",
            "kind = \"lib\"\n[link]\nlibs = [\"from_dep\"]\nsearch = [\"lib\"]",
            r#"pub extern "C" fn from_dep() -> i64 ens ret == 12;"#,
        ),
        (
            "app",
            "kind = \"bin\"\ndeps = [\"dep\"]",
            r#"use dep::from_dep
extern "C" fn from_cli() -> i64 ens ret == 30;
fn main() -> i64 eff { ffi } ens ret == 42 { ret from_dep() + from_cli(); }"#,
        ),
        (
            "other",
            "kind = \"lib\"\n[link]\nlibs = [\"absent_lib\"]",
            "pub fn unused() {}",
        ),
    ] {
        fs::create_dir_all(dir.0.join("crates").join(name)).unwrap();
        write(
            &format!("crates/{name}/Word.toml"),
            &format!("[package]\nname = \"{name}\"\nentry = \"entry.word\"\n{settings}\n"),
        );
        write(&format!("crates/{name}/entry.word"), source);
    }
    for (name, path, value) in [
        ("from_dep", "crates/dep/lib", 12),
        ("from_cli", "cli lib", 30),
    ] {
        fs::create_dir_all(dir.0.join(path)).unwrap();
        write(
            "probe.c",
            &format!("long long {name}(void) {{ return {value}; }}"),
        );
        for (cmd, args) in [
            ("cc", vec!["-c", "probe.c", "-o", "probe.o"]),
            ("ar", vec!["rcs", &format!("{path}/lib{name}.a"), "probe.o"]),
        ] {
            let out = std::process::Command::new(cmd)
                .current_dir(&dir.0)
                .args(args)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
        }
    }
    let mut cmd = dir.wordc(&[
        "ws",
        "build",
        ".",
        "--crate=app",
        "--linker=system",
        "--link-lib=from_cli",
        "--link-lib",
        "from_cli",
        "--link-search=cli lib",
        "--link-search",
        "cli lib",
        "-o",
        "app",
        "--no-cache",
        "--jobs=1",
    ]);
    if cfg!(target_os = "macos") {
        cmd.arg("--debug");
    }
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let out = std::process::Command::new(dir.0.join("app"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(42), "{out:?}");
}
