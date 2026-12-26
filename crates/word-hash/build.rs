#[path = "src/sha256.rs"]
pub mod sha256;

use std::env;
use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;

fn field(hash: &mut sha256::Sha256, value: &[u8]) {
    hash.update(&(value.len() as u64).to_le_bytes());
    hash.update(value);
}

fn sources(hash: &mut sha256::Sha256, path: &Path) -> io::Result<()> {
    if path.is_file() {
        field(hash, path.to_string_lossy().replace('\\', "/").as_bytes());
        field(hash, &fs::read(path)?);
    } else {
        let mut files = fs::read_dir(path)?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<io::Result<Vec<_>>>()?;
        files.sort();
        for file in files {
            if file.is_dir() || file.extension().is_some_and(|ext| ext == "rs") {
                sources(hash, &file)?;
            }
        }
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut hash = sha256::Sha256::new();
    let version = Command::new(env::var_os("RUSTC").unwrap())
        .arg("-vV")
        .output()?;
    assert!(version.status.success());
    field(&mut hash, &version.stdout);
    for var in [
        "TARGET",
        "PROFILE",
        "OPT_LEVEL",
        "DEBUG",
        "CARGO_ENCODED_RUSTFLAGS",
    ] {
        field(&mut hash, env::var(var).unwrap_or_default().as_bytes());
    }
    let mut inputs = vec![
        "../../Cargo.toml".into(),
        "../../Cargo.lock".into(),
        "build.rs".into(),
    ];
    for entry in fs::read_dir("..")? {
        let dir = entry?.path();
        if dir.join("Cargo.toml").is_file() {
            inputs.extend([dir.join("Cargo.toml"), dir.join("src")]);
        }
    }
    inputs.sort();
    for input in inputs {
        println!("cargo:rerun-if-changed={}", input.display());
        sources(&mut hash, &input)?;
    }
    println!("cargo:rustc-env=WORD_BUILD_ID={}", hash.finalize_hex());
    Ok(())
}
