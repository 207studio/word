use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

struct Fixture {
    name: &'static str,
    dir: PathBuf,
}

impl Fixture {
    fn new(name: &'static str) -> Self {
        let dir = std::env::temp_dir().join(format!("word_{name}_{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self { name, dir }
    }

    fn wordc(&self, args: &[&str], expected: i32) -> Output {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.dir)
            .args(args)
            .arg(root.join(format!("tests/fixtures/{}.word", self.name)))
            .arg("--no-cache")
            .arg("--std")
            .arg(root.join("../../std/word-std"))
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{} {args:?}: {output:?}",
            self.name
        );
        output
    }

    fn native(&self, expected: i32, runs: usize) {
        let target = match (std::env::consts::OS, std::env::consts::ARCH) {
            ("macos", "aarch64") => "macos-arm64",
            ("linux", "aarch64") => "linux-arm64",
            ("linux", "x86_64") => "linux-x64",
            ("windows", "x86_64") => "windows-x64",
            _ => return,
        };
        let exe = if cfg!(windows) { "app.exe" } else { "app" };
        self.wordc(
            &[
                "build",
                &format!("--target={target}"),
                "--release",
                "-o",
                exe,
            ],
            0,
        );
        let executable = self.dir.join(exe);
        for _ in 0..runs {
            self.run_native(&executable, expected);
        }
    }

    fn run_native(&self, executable: &Path, expected: i32) {
        let mut child = Command::new(executable).spawn().unwrap();
        let start = Instant::now();
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert_eq!(status.code(), Some(expected), "{}: {status}", self.name);
                return;
            }
            if start.elapsed() >= Duration::from_secs(30) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("{} timed out", self.name);
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    fn check_backends(&self) {
        let output = self.wordc(&["run", "--interp", "--leak-check"], 42);
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .lines()
                .any(|line| line == "live_heap_blocks=0"),
            "{output:?}"
        );
        self.wordc(
            &["build", "--target=wasm32", "--release", "-o", "app.wasm"],
            0,
        );
        let wasm = Command::new("node")
            .current_dir(&self.dir)
            .args([
                "-e",
                r#"
                const mod = new WebAssembly.Module(require('fs').readFileSync('app.wasm'));
                const value = new WebAssembly.Instance(mod).exports.main();
                if (value !== 42n) throw Error(String(value));
            "#,
            ])
            .output()
            .expect("Node is required for wasm32 execution");
        assert!(wasm.status.success(), "{}: {wasm:?}", self.name);
        self.native(42, 1);
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn four_workers_share_scalar_and_vector_mutexes() {
    Fixture::new("mutex_contention").native(0, 8);
}

#[test]
fn binary_tree_with_optional_boxes() {
    Fixture::new("binary_tree").check_backends();
}

#[test]
fn nary_tree_with_owned_children() {
    Fixture::new("nary_tree").check_backends();
}

#[test]
fn ast_with_nested_lists() {
    Fixture::new("recursive_ast").check_backends();
}

#[test]
fn destructuring_transfers_owned_payloads_through_continue_and_return() {
    Fixture::new("owned_payloads").check_backends();
}

#[test]
fn indexed_fields_preserve_adjacent_values_in_a_vector_projection() {
    Fixture::new("projected_fields").check_backends();
}

#[test]
fn only_inout_writes_reach_the_callers_array_and_struct() {
    Fixture::new("aggregate_copy").check_backends();
}

#[test]
fn right_shifts_use_the_signedness_of_the_left_operand() {
    Fixture::new("typed_shifts").check_backends();
}

#[test]
fn removing_growing_and_reinserting_a_vector_twice_preserves_both_values() {
    let fixture = Fixture::new("map_reinsert");
    fixture.wordc(&["verify"], 0);
    fixture.check_backends();
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn single_link_box_chains_drop_on_the_native_stack() {
    Fixture::new("box_chains").native(0, 1);
}
