use std::fs;
use std::path::Path;
use std::process::Command;

pub fn expected(dir: &Path, source: &str) -> String {
    let path = dir.join("expected.word");
    fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .args(["fmt", "expected.word"])
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    fs::read_to_string(path).unwrap()
}
