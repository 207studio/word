use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Install(PathBuf);

impl Install {
    fn new(name: &str) -> Self {
        let root = env::temp_dir().join(format!("word-standalone-{name}-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("work")).unwrap();
        fs::create_dir_all(root.join("prefix/bin")).unwrap();
        let install = Self(root);
        fs::copy(env!("CARGO_BIN_EXE_wordc"), install.binary()).unwrap();
        install
    }

    fn binary(&self) -> PathBuf {
        self.0
            .join("prefix/bin")
            .join(format!("wordc{}", env::consts::EXE_SUFFIX))
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(self.binary());
        cmd.current_dir(self.0.join("work"))
            .env_remove("WORD_STD")
            .env_remove("WORD_PAL")
            .env_remove("WORD_UI")
            .args(args)
            .arg("--no-cache");
        cmd
    }

    fn copy(&self, source: &str, destination: &str) {
        fn copy_dir(src: &Path, dst: &Path) {
            fs::create_dir_all(dst).unwrap();
            for entry in fs::read_dir(src).unwrap() {
                let entry = entry.unwrap();
                let file = dst.join(entry.file_name());
                if entry.file_type().unwrap().is_dir() {
                    copy_dir(&entry.path(), &file);
                } else {
                    fs::copy(entry.path(), file).unwrap();
                }
            }
        }
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        copy_dir(&repo.join(source), &self.0.join(destination));
    }
}

impl Drop for Install {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check(cmd: &mut Command, code: i32, expected: &str) {
    let result = cmd.output().unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.status.code(), Some(code), "{cmd:?}\n{text}");
    assert!(text.contains(expected), "{cmd:?}\n{text}");
}

#[test]
fn copied_compiler_builds_for_host_and_honors_target_override() {
    let host = match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => "macos-arm64",
        ("linux", "aarch64") => "linux-arm64",
        ("linux", "x86_64") => "linux-x64",
        ("windows", "x86_64") => "windows-x64",
        _ => return,
    };
    let install = Install::new("build");
    let work = install.0.join("work");
    fs::write(
        work.join("main.word"),
        "use std_core::min_i64\nfn main() -> i64 { ret min_i64(7, 42); }",
    )
    .unwrap();
    let std = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let build = ["build", "main.word", "-o", "app.exe"];
    check(
        install
            .command(&build)
            .env("WORD_STD", "missing")
            .arg(format!("--std={}", std.display())),
        0,
        host,
    );
    assert_eq!(
        Command::new(work.join("app.exe")).status().unwrap().code(),
        Some(7)
    );
    check(
        install
            .command(&build)
            .env("WORD_STD", &std)
            .args(["--target", "wasm32"]),
        0,
        "wasm32",
    );
    assert!(fs::read(work.join("app.exe"))
        .unwrap()
        .starts_with(b"\0asm"));
    let bundled = "prefix/share/word/std/word-std";
    install.copy(
        "std/word-std/crates/std-core",
        &format!("{bundled}/crates/std-core"),
    );
    fs::write(
        install.0.join(bundled).join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    let verify = ["verify", "main.word", "--target=wasm32"];
    check(&mut install.command(&verify), 0, "word-std");
    check(
        &mut install.command(&["verify", "main.word", "--format=agent"]),
        0,
        &format!(r#""target": "{host}""#),
    );
    check(
        install.command(&verify).arg("--format=agent"),
        0,
        r#""target": "wasm32""#,
    );
    check(
        install.command(&verify).env("WORD_STD", "missing"),
        2,
        "WORD_STD",
    );
}

#[test]
fn copied_kits_resolve_by_location_and_reject_shadows() {
    let install = Install::new("kits");
    install.copy("std/word-pal/crates", "work/std/word-pal/crates");
    install.copy(
        "std/word-ui/crates/word-ui-core",
        "work/std/word-ui/crates/word-ui-core",
    );
    install.copy("examples/pal-dashboard/crates", "work/app/crates");
    for dir in ["std/word-pal", "std/word-ui", "app"] {
        fs::write(
            install.0.join("work").join(dir).join("Word.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        )
        .unwrap();
        check(
            &mut install.command(&["ws", "verify", dir, "--target=wasm32"]),
            0,
            "PROVEN",
        );
    }
    let verify = ["ws", "verify", "app", "--target=wasm32"];
    let flat = install.0.join("flat");
    fs::rename(install.0.join("work/std"), &flat).unwrap();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
    check(
        install
            .command(&["ws", "verify", "../flat/word-pal", "--target=wasm32"])
            .arg("--std")
            .arg(std),
        0,
        "word-pal",
    );
    fs::rename(flat, install.0.join("prefix/std")).unwrap();
    for (kit, variable, flag) in [
        ("word-pal", "WORD_PAL", "--pal"),
        ("word-ui", "WORD_UI", "--ui"),
    ] {
        let selected = format!("kits/{kit}");
        let installed = format!("../prefix/std/{kit}");
        let source = install.0.join("prefix/std").join(kit);
        install.copy(source.to_str().unwrap(), &format!("work/{selected}"));
        install.copy(
            "examples/pal-dashboard/crates",
            &format!("work/{selected}/crates"),
        );
        let args = ["ws", "verify", &selected, "--target=wasm32"];
        check(&mut install.command(&args), 2, "E_DUPLICATE_CRATE");
        check(install.command(&args).env(variable, &selected), 0, "PROVEN");
        check(
            install
                .command(&args)
                .env(variable, &installed)
                .arg(flag)
                .arg(&selected),
            0,
            "PROVEN",
        );
    }
    check(&mut install.command(&verify), 0, "word-pal");
    check(install.command(&verify).arg("--pal=missing"), 2, "--pal");
    check(
        install.command(&verify).env("WORD_UI", "missing"),
        2,
        "WORD_UI",
    );
    check(
        install
            .command(&verify)
            .env("WORD_PAL", "missing")
            .env("WORD_UI", "missing")
            .args([
                "--pal=../prefix/std/word-pal",
                "--ui",
                "../prefix/std/word-ui",
            ]),
        0,
        "word-ui-core",
    );
    install.copy("std/word-pal/crates/word-pal", "work/app/crates/word-pal");
    check(&mut install.command(&verify), 2, "E_DUPLICATE_CRATE");
}
