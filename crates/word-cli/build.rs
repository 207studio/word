#[path = "../word-hash/src/sha256.rs"]
pub mod sha256;

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

fn field(hash: &mut sha256::Sha256, value: &[u8]) {
    hash.update(&(value.len() as u64).to_le_bytes());
    hash.update(value);
}

fn is_cfg_test_attr(line: &str) -> bool {
    let trimmed = line.trim();
    if !trimmed.starts_with("#[cfg(") || !trimmed.ends_with(")]") {
        return false;
    }
    let inner = &trimmed[6..trimmed.len() - 2];
    inner
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == "test")
}

fn child_base(file: &Path) -> Option<PathBuf> {
    let parent = file.parent()?;
    let stem = file.file_stem()?.to_str()?;
    if matches!(stem, "lib" | "main" | "mod") {
        Some(parent.to_path_buf())
    } else {
        Some(parent.join(stem))
    }
}

fn parse_mod_decl(line: &str) -> Option<(&str, bool)> {
    let mut rest = line.trim();
    for prefix in ["pub(crate) ", "pub(super) ", "pub "] {
        if let Some(after) = rest.strip_prefix(prefix) {
            rest = after.trim_start();
            break;
        }
    }
    let after = rest.strip_prefix("mod ")?;
    let name: &str = after
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()?;
    if name.is_empty() {
        return None;
    }
    let tail = after[name.len()..].trim_start();
    if tail.starts_with(';') {
        Some((name, false))
    } else if tail.starts_with('{') {
        Some((name, true))
    } else {
        None
    }
}

fn collect_cfg_test_targets(file: &Path, excluded: &mut BTreeSet<PathBuf>) -> io::Result<()> {
    let Some(base) = child_base(file) else {
        return Ok(());
    };
    let text = fs::read_to_string(file)?;
    let mut pending_cfg_test = false;
    let mut inline_test_mod: Option<(PathBuf, usize)> = None;
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some((ref dir, ref mut depth)) = inline_test_mod {
            if let Some((name, is_inline)) = parse_mod_decl(trimmed) {
                excluded.insert(dir.join(format!("{name}.rs")));
                excluded.insert(dir.join(name));
                if is_inline {
                    excluded.insert(dir.join(name));
                }
            }
            for ch in trimmed.chars() {
                if ch == '{' {
                    *depth += 1;
                } else if ch == '}' {
                    *depth = depth.saturating_sub(1);
                }
            }
            if *depth == 0 {
                inline_test_mod = None;
            }
            continue;
        }
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if is_cfg_test_attr(trimmed) {
            pending_cfg_test = true;
            continue;
        }
        if trimmed.starts_with("#[") {
            continue;
        }
        if pending_cfg_test {
            pending_cfg_test = false;
            if let Some((name, is_inline)) = parse_mod_decl(trimmed) {
                excluded.insert(base.join(format!("{name}.rs")));
                excluded.insert(base.join(name));
                if is_inline {
                    let opens = trimmed.chars().filter(|&c| c == '{').count();
                    let closes = trimmed.chars().filter(|&c| c == '}').count();
                    let depth = opens.saturating_sub(closes);
                    if depth > 0 {
                        inline_test_mod = Some((base.join(name), depth));
                    }
                }
            }
        }
    }
    Ok(())
}

fn scan_cfg_tests(dir: &Path, excluded: &mut BTreeSet<PathBuf>) -> io::Result<()> {
    let mut entries = fs::read_dir(dir)?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<io::Result<Vec<_>>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            scan_cfg_tests(&path, excluded)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            collect_cfg_test_targets(&path, excluded)?;
        }
    }
    Ok(())
}

fn sources(
    dir: &Path,
    excluded: &BTreeSet<PathBuf>,
    inputs: &mut Vec<PathBuf>,
) -> io::Result<bool> {
    let mut production_only = true;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if excluded.contains(&path) {
            production_only = false;
            continue;
        }
        if path.is_dir() {
            production_only &= sources(&path, excluded, inputs)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            inputs.push(path);
        }
    }
    if production_only {
        inputs.push(dir.to_path_buf());
    }
    Ok(production_only)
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
            inputs.push(dir.join("Cargo.toml"));
            let src = dir.join("src");
            let mut excluded = BTreeSet::new();
            scan_cfg_tests(&src, &mut excluded)?;
            sources(&src, &excluded, &mut inputs)?;
        }
    }
    inputs.sort();
    for input in inputs {
        println!("cargo:rerun-if-changed={}", input.display());
        if input.is_dir() {
            continue;
        }
        field(
            &mut hash,
            input.to_string_lossy().replace('\\', "/").as_bytes(),
        );
        field(&mut hash, &fs::read(input)?);
    }
    println!("cargo:rustc-env=WORD_BUILD_ID={}", hash.finalize_hex());
    Ok(())
}
