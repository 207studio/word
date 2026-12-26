use std::fs;
use std::path::Path;
use word_c_abi::pal::PalSchemaV1;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let check = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [flag] if flag == "--check" => true,
        _ => return Err("usage: pal_bindings [--check]".into()),
    };
    let kit = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-pal");
    for (file, source) in [
        (
            "crates/word-pal/src/schema.word",
            PalSchemaV1::word_constants(),
        ),
        (
            "bindings/word_pal.h",
            word_c_abi::c_header::generate_pal_header(),
        ),
        ("bindings/word_pal.mjs", PalSchemaV1::javascript()),
        ("bindings/golden.json", PalSchemaV1::golden_manifest()),
    ] {
        let path = kit.join(file);
        if fs::read(&path).as_deref().ok() == Some(source.as_bytes()) {
            continue;
        }
        if check {
            return Err(format!("stale or missing PAL binding: {file}").into());
        }
        fs::create_dir_all(path.parent().unwrap())?;
        let temp = path.with_extension(format!("tmp-{}", std::process::id()));
        fs::write(&temp, source)?;
        fs::rename(temp, path)?;
    }
    Ok(())
}
