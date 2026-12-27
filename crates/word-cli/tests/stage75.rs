use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SEARCH: &str = include_str!("../../../examples/stage75_binary_search.word");
const SORT: &str = include_str!("../../../examples/stage75_insertion_sort.word");
const COLLECTIONS: &str = include_str!("../../../examples/stage75_collections.word");
const GHOST: &str = include_str!("../../../examples/stage75_ghost.word");
const PLAIN: &str = r#"fn midpoint(lo: i64, hi: i64) -> i64
    req 0 <= lo && lo < hi
    ens lo <= ret && ret < hi
{
    let mid = lo + (hi - lo) / 2;
    ret mid;
}

fn main() -> i64 {
    ret midpoint(4, 11);
}
"#;

struct Case(PathBuf);

impl Case {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("word_stage75_{}_{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn wordc(&self, source: &str, args: &[&str], status: i32) -> Output {
        fs::write(self.0.join("proof.word"), source).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.0)
            .args(args)
            .args(["proof.word", "--no-cache", "--std"])
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std"))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(status), "{args:?}: {output:?}");
        output
    }

    fn rejects(&self, source: &str, from: &str, to: &str, owner: &str, obligation: &str) {
        assert_eq!(source.matches(from).count(), 1, "{from}");
        let output = self.wordc(&source.replace(from, to), &["verify", "--target=wasm32"], 1);
        assert!(
            String::from_utf8_lossy(&output.stderr).lines().any(|line| {
                line.contains(owner)
                    && line.contains(obligation)
                    && (line.contains("[E_POSTCOND_FAIL]")
                        || line.contains("[E_LOOP_INV_PRESERVE]")
                        || line.contains("[E_ASSERT_FAIL]")
                        || (line.contains("[E_PROOF_UNKNOWN]")
                            && line.contains("bounded instances insufficient")))
            }),
            "{from} -> {to}: {output:?}"
        );
    }

    fn wasm(&self, source: &str, expected: i32) -> Vec<u8> {
        self.wordc(source, &["build", "--target=wasm32", "-o", "proof.wasm"], 0);
        let output = Command::new("node")
            .current_dir(&self.0)
            .args([
                "-e",
                r#"
const bytes = require("fs").readFileSync("proof.wasm");
const result = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.main();
if (result !== BigInt(process.argv[1])) throw Error(String(result));
"#,
            ])
            .arg(expected.to_string())
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        fs::read(self.0.join("proof.wasm")).unwrap()
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn native(&self, source: &str, expected: i32) -> Vec<u8> {
        self.wordc(source, &["build", "--target=macos-arm64", "-o", "proof"], 0);
        let path = self.0.join("proof");
        let output = Command::new(&path).output().unwrap();
        assert_eq!(output.status.code(), Some(expected), "{output:?}");
        fs::read(path).unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn binary_search_proves_hits_and_absence() {
    let case = Case::new("search");
    case.wasm(SEARCH, 0);
    case.rejects(
        SEARCH,
        "ret Option::Some(mid);",
        "ret Option::Some(mid + 1);",
        "binary_search",
        "postcondition",
    );
    case.rejects(
        SEARCH,
        "ret Option::Some(mid);",
        "ret Option::None;",
        "binary_search",
        "postcondition",
    );
}

#[test]
fn insertion_sort_proves_adjacent_order() {
    let case = Case::new("sort");
    case.wasm(SORT, 0);
    case.rejects(
        SORT,
        "xs[j - 1] > xs[j]",
        "xs[j - 1] < xs[j]",
        "insertion_sort",
        "loop invariant",
    );
    case.rejects(
        SORT,
        "ens forall i in 0..slice.len(xs) - 1 => xs[i] <= xs[i + 1]",
        "ens forall i in 0..slice.len(xs) - 1 => xs[i] >= xs[i + 1]",
        "insertion_sort",
        "postcondition",
    );
}

#[test]
fn imported_buffers_do_not_grant_model_authority_to_consumers() {
    let case = Case::new("model_owner");
    let source = "use std_alloc::*;
        opaque struct Bag { buf: RawBuf<i64> }
        model data: Seq<i64> = trusted_model(buf.len)
        fn count(view b:Bag) -> i64
            ens trusted_model(seq_len(b.data) == ret)
        { ret 0; }
        fn main() -> i64 eff { mem } {
            let b = Bag { buf: rawbuf_new::<i64>() };
            ret count(b);
        }";
    let output = case.wordc(source, &["verify", "--format=agent"], 1);
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains("E_MODEL_AUTHORITY"), "{report}");
}

#[test]
fn collection_operations_preserve_other_entries() {
    let case = Case::new("collections");
    case.wasm(COLLECTIONS, 0);
    case.rejects(
        COLLECTIONS,
        "vec_set(xs, i, x);",
        "vec_set(xs, 0, x); vec_set(xs, i, x);",
        "update_vector",
        "postcondition",
    );
    case.rejects(
        COLLECTIONS,
        "map_insert(m, k, value)",
        "map_insert(m, k, other)",
        "update_map",
        "postcondition",
    );
}

#[test]
fn proof_statements_erase_byte_for_byte() {
    let case = Case::new("ghost");
    let wasm = case.wasm(PLAIN, 7);
    let with_proofs = case.wasm(GHOST, 7);
    assert_eq!(wasm.len(), with_proofs.len());
    assert!(wasm == with_proofs, "WASM bytes changed");
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let native = case.native(PLAIN, 7);
        let with_proofs = case.native(GHOST, 7);
        assert_eq!(native.len(), with_proofs.len());
        assert!(native == with_proofs, "native bytes changed");
    }
    case.rejects(
        GHOST,
        "assert(width / 2 < width);",
        "assert(width / 2 >= width);",
        "midpoint_bounds",
        "assertion is not established",
    );
}
