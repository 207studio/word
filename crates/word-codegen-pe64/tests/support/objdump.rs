use std::path::Path;
use std::process::Command;

pub fn inspect(path: &Path, flag: &str) -> String {
    #[cfg(windows)]
    let program = std::env::var_os("HSTN_SYSROOT")
        .map(|root| {
            Path::new(&root).join("lib/rustlib/x86_64-pc-windows-msvc/bin/llvm-objdump.exe")
        })
        .filter(|path| path.is_file())
        .unwrap_or_else(|| "objdump".into());
    #[cfg(not(windows))]
    let program = "objdump";
    let out = Command::new(program)
        .arg(flag)
        .arg(path)
        .output()
        .expect("objdump");
    assert!(
        out.status.success(),
        "objdump {flag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("objdump text")
}
