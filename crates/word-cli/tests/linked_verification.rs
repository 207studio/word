use std::fs;
use std::process::Command;

fn workspace(label: &str, source: &str) -> std::path::PathBuf {
    let root = std::env::temp_dir().join(format!("word_link_{label}_{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    fs::create_dir(root.join("app")).unwrap();
    fs::write(root.join("Word.toml"), "[workspace]\nmembers = [\"app\"]\n").unwrap();
    fs::write(
        root.join("app/Word.toml"),
        "[package]\nname = \"app\"\nentry = \"entry.word\"\nkind = \"bin\"\n",
    )
    .unwrap();
    fs::write(root.join("app/entry.word"), source).unwrap();
    root
}

#[test]
fn open_iface_types_survive_concrete_verification() {
    let root = workspace(
        "iface",
        "struct Wrap<T> { val: T }
         iface Maker<T> { fn make(view self, x: Wrap<T>) -> Wrap<T>; }
         fn main() -> i64 { ret 0; }",
    );
    for args in [
        &["verify", "app/entry.word"][..],
        &["build", "app/entry.word", "-o", "out"],
        &["ws", "build", "."],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&root)
            .args(args)
            .args(["--target=linux-x64", "--format=agent"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    assert!(root.join("out").is_file());
    fs::remove_dir_all(root).unwrap();
}

#[cfg(unix)]
#[test]
fn final_output_failure_reports_agent_io_error() {
    let root = workspace("io", "fn main() -> i64 { ret 0; }");
    fs::write(root.join("target"), "blocked").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .current_dir(&root)
        .args(["ws", "build", ".", "--target=linux-x64", "--format=agent"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(4), "{output:?}");
    let json = String::from_utf8(output.stdout).unwrap();
    assert!(json.contains(r#""code": "E_IO""#), "{json}");
    assert!(json.contains(r#""crate": "app""#), "{json}");
    assert!(!root.join("target/debug/linux-x64/app").exists());
    fs::remove_dir_all(root).unwrap();
}
