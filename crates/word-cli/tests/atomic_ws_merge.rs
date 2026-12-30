use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const MANIFEST: &str = "[package]\nname = \"sample\"\nkind = \"lib\"\ntargets = [\"linux-x64\", \"macos-arm64\"]\nallowed_effects = [\"hw\"]\n";
const SOURCE: &str = "pub fn answer() -> i64 { ret 1 }\n";
const EDIT: &str = "pub fn answer() -> i64 { ret 2 }\n";

struct Sandbox(PathBuf);

impl Sandbox {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "word_atomic_merge_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        let sandbox = Self(path);
        for dir in ["base", "a", "b", "old"] {
            sandbox.write(&format!("{dir}/Word.toml"), MANIFEST);
            sandbox.write(&format!("{dir}/src/lib.word"), SOURCE);
        }
        sandbox.write("old/stale/data.bin", [0, 255, 13, 10]);
        sandbox.write("a/src/lib.word", EDIT);
        sandbox
    }

    fn write(&self, rel: &str, bytes: impl AsRef<[u8]>) {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn command(&self, dest: &str) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wordc"));
        command.env_remove("WORD_STD");
        command.current_dir(&self.0).args([
            "ws",
            "parallel-merge",
            "base",
            "a",
            "b",
            "-o",
            dest,
            "--target=all",
            "--format=agent",
        ]);
        command
    }

    fn merge(&self, dest: &str, code: i32, expected: &str) -> String {
        let output = self.command(dest).output().unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(code),
            "{text} {:?}",
            output.stderr
        );
        assert!(text.contains(expected), "{text}");
        assert!(!text.contains(".staging."), "{text}");
        text
    }

    fn rejected(&self, dest: &str, code: i32, expected: &str) -> String {
        let before = tree(&self.0);
        let text = self.merge(dest, code, expected);
        assert_eq!(tree(&self.0), before);
        text
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn tree(root: &Path) -> BTreeMap<PathBuf, Option<Vec<u8>>> {
    let mut entries = BTreeMap::new();
    for entry in fs::read_dir(root).unwrap() {
        let entry = entry.unwrap();
        let name = PathBuf::from(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            entries.extend(
                tree(&entry.path())
                    .into_iter()
                    .map(|(p, v)| (name.join(p), v)),
            );
            entries.insert(name, None);
        } else {
            entries.insert(name, Some(fs::read(entry.path()).unwrap()));
        }
    }
    entries
}

#[test]
fn later_target_failure_preserves_the_entire_tree() {
    let sandbox = Sandbox::new();
    sandbox.write(
        "a/src/lib.word",
        "pub fn answer() -> i64 eff { hw } { let t = hw.rdtsc()\n ret 2 }\n",
    );
    for dest in ["old", "new", "base"] {
        let text = sandbox.rejected(dest, 1, "merge_verify_failed");
        assert!(
            text.contains("macos-arm64") && text.contains("E_TARGET_UNSUPPORTED"),
            "{text}"
        );
        assert!(
            text.contains(&format!("\"output_dir\": \"{dest}\"")),
            "{text}"
        );
    }
}

#[test]
fn conflicts_and_load_errors_do_not_publish() {
    let sandbox = Sandbox::new();
    sandbox.write("b/src/lib.word", "pub fn answer() -> i64 { ret 3 }\n");
    for dest in ["old", "new"] {
        sandbox.rejected(dest, 1, "E_MERGE_CONFLICT");
    }
    sandbox.write("b/src/lib.word", SOURCE);
    sandbox.write(
        "a/Word.toml",
        MANIFEST.replace("[\"linux-x64\", \"macos-arm64\"]", "[]"),
    );
    for dest in ["old", "new"] {
        sandbox.rejected(dest, 2, "E_MANIFEST_PARSE");
    }
}

#[cfg(unix)]
#[test]
fn verifier_failure_cleans_staging_without_a_temporary_cache() {
    let sandbox = Sandbox::new();
    sandbox.write(
        "a/Word.toml",
        format!("[workspace]\nmembers = [\"other\"]\n{MANIFEST}"),
    );
    sandbox.write("a/other/Word.toml", MANIFEST.replace("sample", "other"));
    sandbox.write(
        "a/other/src/lib.word",
        "pub fn bad() -> i64 ens ret == 1 { ret 0 }",
    );
    let before = tree(&sandbox.0);
    let output = sandbox
        .command("old")
        .env("TMPDIR", sandbox.0.join("old/stale/data.bin"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("E_POSTCOND_FAIL"));
    assert_eq!(tree(&sandbox.0), before);
}

#[test]
fn capability_failure_keeps_exit_code_and_destination() {
    let sandbox = Sandbox::new();
    sandbox.write(
        "a/src/lib.word",
        "pub fn answer() -> i64 eff { io } { io.println(1)\n ret 2 }\n",
    );
    sandbox.rejected("old", 3, "E_CAP_BUDGET_EXCEEDED");
}

#[test]
fn successful_publication_replaces_or_creates_only_the_output() {
    let sandbox = Sandbox::new();
    sandbox.write("previous/marker.bin", [0, 1, 255]);
    let mut expected = tree(&sandbox.0);
    for dest in ["old", "new", "previous"] {
        sandbox.merge(dest, 0, "merged_and_proven");
        expected.retain(|path, _| !path.starts_with(dest));
        expected.insert(PathBuf::from(dest), None);
        for (path, bytes) in tree(&sandbox.0.join("a")) {
            expected.insert(Path::new(dest).join(path), bytes);
        }
        assert_eq!(tree(&sandbox.0), expected);
    }
}

#[test]
fn rejects_unsafe_destinations() {
    let sandbox = Sandbox::new();
    sandbox.write("unrelated/other.word", SOURCE);
    sandbox.write("file", "keep");
    sandbox.write("b/notes.txt", "keep");
    for dest in [
        "unrelated",
        "file",
        ".",
        "base/nested/new",
        "a/../b/src",
        "b",
    ] {
        sandbox.rejected(dest, 4, "E_IO");
    }
}

#[test]
fn cannot_publish_into_the_selected_standard_library() {
    let sandbox = Sandbox::new();
    sandbox.write("std/Word.toml", "[workspace]\nmembers = [\"core\"]\n");
    sandbox.write("std/core/Word.toml", MANIFEST);
    sandbox.write("std/core/src/lib.word", SOURCE);
    for dest in ["std", "std/core"] {
        let before = tree(&sandbox.0);
        let output = sandbox.command(dest).arg("--std=std").output().unwrap();
        assert_eq!(output.status.code(), Some(4), "{output:?}");
        assert!(String::from_utf8(output.stdout).unwrap().contains("E_IO"));
        assert_eq!(tree(&sandbox.0), before);
    }
}

#[test]
fn discovers_the_merged_standard_library_and_respects_explicit_overrides() {
    let sandbox = Sandbox::new();
    for dir in ["base", "a", "b"] {
        sandbox.write(
            &format!("{dir}/Word.toml"),
            format!("{MANIFEST}deps = [\"std-util\"]\n"),
        );
        sandbox.write(
            &format!("{dir}/src/lib.word"),
            "use std_util::helper;\npub fn answer() -> i64 { ret helper() }\n",
        );
        let library = format!("{dir}/std/word-std");
        sandbox.write(
            &format!("{library}/Word.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        );
        sandbox.write(
            &format!("{library}/crates/std-util/Word.toml"),
            MANIFEST.replace("sample", "std-util"),
        );
        let value = if dir == "a" { 0 } else { 1 };
        sandbox.write(
            &format!("{library}/crates/std-util/src/lib.word"),
            format!("pub fn helper() -> i64 ens ret > 0 {{ ret {value} }}\n"),
        );
    }
    for dest in ["old", "new", "base"] {
        let error = sandbox.rejected(dest, 1, "E_POSTCOND_FAIL");
        assert!(error.contains("std-util"), "{error}");
    }
    let env = sandbox
        .command("new")
        .env("WORD_STD", "base/std/word-std")
        .output()
        .unwrap();
    assert!(env.status.success(), "{env:?}");
    let explicit = sandbox
        .command("old")
        .env("WORD_STD", "a/std/word-std")
        .arg("--std=base/std/word-std")
        .output()
        .unwrap();
    assert!(explicit.status.success(), "{explicit:?}");
}

#[cfg(unix)]
#[test]
fn insufficient_recovery_space_leaves_the_original_tree_intact() {
    let sandbox = Sandbox::new();
    sandbox.write("old/large.bin", vec![201; 1024 * 1024]);
    let before = tree(&sandbox.0);
    let merge = sandbox.command("old");
    let output = Command::new("bash")
        .current_dir(&sandbox.0)
        .env_remove("WORD_STD")
        .args(["-ec", r#"trap '' XFSZ; ulimit -f 64; exec "$@""#, "merge"])
        .arg(merge.get_program())
        .args(merge.get_args())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(4), "{output:?}");
    assert!(String::from_utf8(output.stdout).unwrap().contains("E_IO"));
    assert_eq!(tree(&sandbox.0), before);
}

#[cfg(unix)]
#[test]
fn a_closed_diagnostic_pipe_cannot_leave_a_staging_tree() {
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::process::Stdio;

    let sandbox = Sandbox::new();
    for (path, contents) in [
        (
            "a/src/lib.word",
            "pub fn answer() -> i64 ens ret > 0 { ret 0 }\n",
        ),
        ("a/Word.toml", "not a manifest"),
    ] {
        sandbox.write(path, contents);
        let before = tree(&sandbox.0);
        let (reader, writer) = UnixStream::pair().unwrap();
        drop(reader);
        let status = sandbox
            .command("old")
            .stdout(Stdio::from(OwnedFd::from(writer)))
            .status()
            .unwrap();
        assert!(!status.success());
        assert_eq!(tree(&sandbox.0), before);
    }
}

#[cfg(unix)]
#[test]
fn a_read_only_backup_cannot_be_left_behind_after_publication() {
    use std::os::unix::fs::PermissionsExt;

    let sandbox = Sandbox::new();
    let dir = sandbox.0.join("old/stale");
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).unwrap();
    let before = tree(&sandbox.0);
    let output = sandbox.command("old").output().unwrap();
    let after = tree(&sandbox.0);
    if dir.exists() {
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o755)).unwrap();
    }
    assert_eq!(output.status.code(), Some(4), "{output:?}");
    assert!(String::from_utf8(output.stdout).unwrap().contains("E_IO"));
    assert_eq!(after, before);
}
