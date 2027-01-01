mod support;

use std::fs;
use support::Scratch;

const MERGE: &[&str] = &["ws", "parallel-merge", "base", "a", "b", "-o", "out"];
const LIB: &str = "[package]\nname = \"example\"\nkind = \"lib\"\nentry = \"src/lib.word\"\n";
const SOURCE: &str = "pub fn value() -> i64 ens ret >= 1 { ret 2; }";

fn write(dir: &Scratch, file: &str, data: impl AsRef<[u8]>) {
    let path = dir.0.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, data).unwrap();
}

fn agent(dir: &Scratch, args: &[&str], expected: i32) -> String {
    let out = dir
        .wordc(args)
        .arg("--format=agent")
        .env_remove("WORD_STD")
        .env("WORD_CACHE_DIR", dir.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(expected), "{args:?} {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn count(json: &str, field: &str) -> usize {
    json.split_once(&format!(r#""{field}": "#))
        .unwrap_or_else(|| panic!("{json}"))
        .1
        .split([',', '}'])
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn fixture() -> Scratch {
    let dir = Scratch::new();
    for name in ["base", "a", "b"] {
        write(&dir, &format!("{name}/Word.toml"), LIB);
        write(&dir, &format!("{name}/src/lib.word"), SOURCE);
    }
    dir
}

#[cfg(unix)]
#[test]
fn parallel_merge_rejects_non_source_and_directory_symlinks() {
    use std::os::unix::fs::symlink;

    for (link, target) in [("lib/evil", "payload/data.bin"), ("lib/evildir", "payload")] {
        let dir = fixture();
        write(&dir, "payload/data.bin", [0, 255]);
        fs::create_dir(dir.0.join("a/lib")).unwrap();
        symlink(dir.0.join(target), dir.0.join("a").join(link)).unwrap();

        let error = agent(&dir, MERGE, 4);
        assert!(error.contains("E_IO") && error.contains(link), "{error}");
        assert!(!dir.0.join("out").try_exists().unwrap());
    }
}

#[test]
fn binary_three_way_merge_is_atomic() {
    let dir = fixture();
    for name in ["base", "a", "b"] {
        write(&dir, &format!("{name}/lib/libfoo.a"), [0, 255, 10]);
        write(&dir, &format!("{name}/old.bin"), [1, 2]);
        for skipped in [".git", "target", ".wordcache"] {
            write(&dir, &format!("{name}/{skipped}/hidden"), name);
        }
    }
    fs::remove_file(dir.0.join("a/old.bin")).unwrap();
    write(&dir, "b/lib/libfoo.a", [0, 254, 11]);
    write(&dir, "a/new.h", "long foo(void);");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(dir.0.join("a/new.h"), fs::Permissions::from_mode(0o750)).unwrap();
    }
    for _ in 0..2 {
        agent(&dir, MERGE, 0);
        assert_eq!(
            fs::read(dir.0.join("out/lib/libfoo.a")).unwrap(),
            [0, 254, 11]
        );
        assert_eq!(
            fs::read_to_string(dir.0.join("out/new.h")).unwrap(),
            "long foo(void);"
        );
        for skipped in [".git", "target", ".wordcache", "old.bin"] {
            assert!(!dir.0.join("out").join(skipped).exists());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(dir.0.join("out/new.h"))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o750
            );
        }
    }
    write(&dir, "a/lib/libfoo.a", [0, 253]);
    for _ in 0..2 {
        let conflict = agent(&dir, MERGE, 1);
        assert!(
            conflict.contains("E_MERGE_CONFLICT") && conflict.contains("lib/libfoo.a"),
            "{conflict}"
        );
        assert_eq!(
            fs::read(dir.0.join("out/lib/libfoo.a")).unwrap(),
            [0, 254, 11]
        );
        if dir.0.join("a/lib/libfoo.a").exists() {
            fs::remove_file(dir.0.join("a/lib/libfoo.a")).unwrap();
        }
    }
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]
#[test]
fn merged_native_library_links_and_runs() {
    let dir = Scratch::new();
    write(&dir, "tri.c", "long long tri(void) { return 42; }");
    for (cmd, args) in [
        ("cc", &["-c", "tri.c", "-o", "tri.o"][..]),
        ("ar", &["rcs", "libtri.a", "tri.o"][..]),
    ] {
        let out = std::process::Command::new(cmd)
            .current_dir(&dir.0)
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    let bytes = fs::read(dir.0.join("libtri.a")).unwrap();
    for name in ["base", "a", "b"] {
        write(&dir,&format!("{name}/Word.toml"), "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n[link]\nlibs = [\"tri\"]\nsearch = [\"lib\"]\n");
        write(
            &dir,
            &format!("{name}/main.word"),
            r#"extern "C" fn tri() -> i64 ens ret == 42;
fn main() -> i64 eff { ffi } { ret tri() - 42; }"#,
        );
        write(&dir, &format!("{name}/lib/libtri.a"), &bytes);
    }
    agent(&dir, MERGE, 0);
    assert_eq!(bytes, fs::read(dir.0.join("out/lib/libtri.a")).unwrap());
    agent(
        &dir,
        &[
            "ws",
            "build",
            "out",
            "--crate=app",
            "--linker=system",
            "-o",
            "app",
        ],
        0,
    );
    assert!(std::process::Command::new(dir.0.join("app"))
        .status()
        .unwrap()
        .success());
    let run = dir
        .wordc(&["ws", "run", "out", "--crate=app"])
        .output()
        .unwrap();
    assert!(run.status.success(), "{run:?}");
}

#[test]
fn entry_moves_preserve_the_lock_and_reject_export_loss() {
    let dir = fixture();
    fs::remove_file(dir.0.join("a/src/lib.word")).unwrap();
    write(&dir, "a/Word.toml", LIB.replace("lib.word", "v2.word"));
    for (source, exit) in [
        (SOURCE, 0),
        ("pub fn value() -> i64 ens ret == 2 { ret 2; }", 0),
        ("pub fn value() -> i64 { ret 2; }", 1),
        ("pub fn unrelated() -> i64 { ret 2; }", 1),
        ("fn value() -> i64 ens ret >= 1 { ret 2; }", 1),
    ] {
        write(&dir, "a/src/v2.word", source);
        agent(&dir, &["ws", "verify", "a"], 0);
        for args in [&["ws", "verify", "a", "--spec-lock=base"][..], MERGE] {
            let report = agent(&dir, args, exit);
            if exit != 0 {
                assert!(report.contains("E_SPEC_WEAKENED"), "{report}");
                if args == MERGE {
                    assert_eq!(count(&report, "cache_hits"), 0);
                    assert_eq!(count(&report, "fresh_queries"), 0);
                }
            }
        }
    }
    assert!(!dir.0.join("out/src/lib.word").exists());
    assert!(fs::read_to_string(dir.0.join("out/src/v2.word"))
        .unwrap()
        .contains("ens ret == 2"));
}

#[test]
fn workspace_receipts_track_bytes_options_and_dependencies() {
    let dir = fixture();
    write(
        &dir,
        "kit/Word.toml",
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    let manifest = LIB.replace("example", "std-example");
    write(&dir, "kit/crates/std-example/Word.toml", &manifest);
    let dep = "kit/crates/std-example/src/lib.word";
    write(&dir, dep, SOURCE);
    let app = format!("{LIB}deps = [\"std-example\"]\n");
    write(&dir, "a/Word.toml", &app);
    let source = "use std_example::*; pub fn call() -> i64 ens ret > 0 { ret value(); }";
    write(&dir, "a/src/lib.word", source);
    let args = &["ws", "verify", "a", "--std=kit"];
    let check = || {
        let cold = agent(&dir, args, 0);
        assert!(count(&cold, "verify_us") > 0, "{cold}");
        let warm = agent(&dir, args, 0);
        assert_eq!(count(&warm, "verify_us"), 0, "{warm}");
        assert_eq!(count(&warm, "fresh_queries"), 0);
        assert_eq!(
            count(&warm, "cache_hits"),
            count(&cold, "functions_verified")
        );
        assert_eq!(
            count(&warm, "functions_verified"),
            count(&cold, "functions_verified")
        );
    };
    check();
    for (file, text) in [
        ("a/Word.toml", format!("{app}\n# comment\n")),
        (
            "kit/crates/std-example/Word.toml",
            format!("{manifest}\n# comment\n"),
        ),
    ] {
        write(&dir, file, text);
        let warm = agent(&dir, args, 0);
        assert_eq!(count(&warm, "verify_us"), 0, "{warm}");
        assert_eq!(count(&warm, "cache_hits"), 2, "{warm}");
    }
    for (file, text) in [
        ("a/Word.toml", format!("{app}version = \"0.2.0\"\n")),
        ("a/src/lib.word", format!("{source}\n")),
        (
            "kit/crates/std-example/Word.toml",
            format!("{manifest}version = \"0.2.0\"\n"),
        ),
        (dep, SOURCE.replace("ret 2", "ret 1 + 1")),
    ] {
        write(&dir, file, text);
        check();
    }
    let bypass = agent(&dir, &["ws", "verify", "a", "--std=kit", "--no-cache"], 0);
    assert_eq!(count(&bypass, "cache_hits"), 0);
    assert!(count(&bypass, "verify_us") > 0);
    write(&dir, dep, SOURCE.replace("ret 2", "ret 0"));
    assert!(agent(&dir, args, 1).contains("E_POSTCOND_FAIL"));
}

#[cfg(unix)]
#[test]
fn first_test_after_verify_needs_no_selector_queries() {
    let dir = fixture();
    write(
        &dir,
        "app.word",
        "fn test_a() -> i64 { ret 0; } fn test_b() {} fn main() {}",
    );
    agent(&dir, &["verify", "app.word"], 0);
    let test = agent(&dir, &["test", "app.word"], 0);
    assert_eq!(count(&test, "passed"), 2);
    assert_eq!(count(&test, "fresh_queries"), 0, "{test}");
    let audit = agent(&dir, &["ws", "audit", "a"], 0);
    for report in [test, audit] {
        assert!(count(&report, "functions") > 0);
        assert!(count(&report, "functions") >= count(&report, "cache_hits"));
    }
    write(&dir, "app.word", "fn test_bad() req 1 == 2 {}");
    assert!(agent(&dir, &["test", "app.word"], 1).contains("E_PRECOND"));
}

#[test]
fn fix_boolean_captures_and_collection_factories() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let std = &format!("--std={}", root.display());
    let dir = Scratch::new();
    for prefix in ["", "use std_core::*; ", "use std_collections::*; "] {
        let effects = if prefix.contains("collections") {
            "mem, io"
        } else {
            "io"
        };
        write(
            &dir,
            "app.word",
            format!(
                r#"{prefix}fn main() eff {{ {effects} }} {{ let ok = true; let b = false; let x = 3; println!("b={{ok}}"); println!(true); println!(b); println!("total={{}}", x); println!("b={{}}", b); }}"#
            ),
        );
        agent(&dir, &["fix", "app.word", std], 0);
        let fixed = fs::read_to_string(dir.0.join("app.word")).unwrap();
        assert!(!fixed.contains("println!"), "{fixed}");
        if prefix.contains("collections") {
            assert!(fixed.contains(r#"io.println(f"b={ok}")"#), "{fixed}");
        }
        let out = dir
            .wordc(&["run", "app.word", "--interp", std])
            .env("WORD_CACHE_DIR", dir.0.join("cache"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            "b=true\ntrue\nfalse\ntotal=3\nb=false\n"
        );
    }
    let file = "app.word";
    write(&dir,file,"use std_collections::*; fn main() eff { mem } { let s = String::new(); let xs: Vec<i64> = Vec::new(); let w = Vec::new(); let x = 2; w.push(x + 1); }");
    let plan = agent(&dir, &["fix", file, std, "--check"], 1);
    assert!(
        plan.contains("certain") && plan.contains("vec_new") && plan.contains("string_new"),
        "{plan}"
    );
    agent(&dir, &["fix", file, std], 0);
    let fixed = fs::read_to_string(dir.0.join(file)).unwrap();
    assert!(
        fixed.contains("string_new()") && fixed.matches("vec_new").count() == 2,
        "{fixed}"
    );
    agent(&dir, &["verify", file, std], 0);
    let broken = "use std_collections::*; fn main() eff { mem } { let w = Vec::new(); }";
    write(&dir, file, broken);
    agent(&dir, &["fix", file, std], 1);
    assert_eq!(fs::read_to_string(dir.0.join(file)).unwrap(), broken);
}

#[test]
fn help_is_specific_and_stdout_only() {
    let dir = Scratch::new();
    for flag in ["--help", "-h"] {
        for command in [
            "verify",
            "build",
            "run",
            "test",
            "fix",
            "fmt",
            "audit",
            "ws",
            "parallel-merge",
            "ws parallel-merge",
            "ws verify",
            "ws build",
            "ws run",
            "ws audit",
        ] {
            let output = dir
                .wordc(&command.split_whitespace().collect::<Vec<_>>())
                .arg(flag)
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success()
                    && output.stderr.is_empty()
                    && text.contains(&format!("wordc {command} ")),
                "{command} {output:?}"
            );
            if command != "ws" {
                assert!(!text.contains("Workspace Commands"));
            }
        }
    }
}
