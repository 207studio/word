use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct Fixture(PathBuf);

impl Fixture {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("word_stage12_cache_{name}_{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let fixture = Self(dir);
        fixture.write("std/Word.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
        let mut library = String::new();
        for i in 0..40 {
            library.push_str(&format!("pub fn id{i}<T>(x: T) -> T {{ ret x; }}\n"));
        }
        for (name, body) in [
            ("std-base", library.as_str()),
            ("std-core", "pub fn core() -> i64 ens ret == 1 { ret 1; }"),
            ("std-alloc", "pub fn alloc() -> i64 ens ret == 2 { ret 2; }"),
        ] {
            fixture.write(
                &format!("std/crates/{name}/Word.toml"),
                &format!("[package]\nname = \"{name}\"\nkind = \"lib\"\nentry = \"lib.word\"\n"),
            );
            fixture.write(&format!("std/crates/{name}/lib.word"), body);
        }
        fixture
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn run(&self, args: &[&str], expected: i32) -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.0)
            .env_remove("WORD_STD")
            .env("WORD_CACHE_DIR", "./missing/../cache")
            .args(args)
            .args(["--format=agent", "--jobs=2"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(expected), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn count(json: &str, field: &str) -> usize {
    json.split_once(&format!("\"{field}\": "))
        .unwrap()
        .1
        .split(',')
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

#[test]
fn wildcard_imports_preserve_instantiated_library_proofs() {
    let case = Fixture::new("isolation");
    case.run(&["ws", "verify", "--seed-std-cache", "std"], 0);
    let calls: String = (0..40)
        .map(|i| format!("let x{i} = id{i}({i});\n"))
        .collect();
    let verify = ["verify", "app.word", "--std=std"];
    let app =
        |imports| format!("use std_base::*;\n{imports}\nfn main() -> i64 {{ {calls} ret 0; }}");
    case.write("app.word", &app(""));
    let cold = case.run(&verify, 0);
    assert!(count(&cold, "functions") >= 41);
    assert!(count(&cold, "cache_hits") < count(&cold, "functions"));
    for imports in [
        "",
        "use std_core::*;",
        "use std_core::*; use std_alloc::*;",
        "use std_alloc::*;",
    ] {
        case.write("app.word", &app(imports));
        let report = case.run(&verify, 0);
        assert_eq!(
            count(&report, "cache_hits"),
            count(&report, "functions"),
            "{report}"
        );
        assert_eq!(count(&report, "fresh_queries"), 0, "{report}");
    }
    case.write(
        "std/crates/std-alloc/lib.word",
        "pub fn alloc() -> i64 ens ret == 2 { ret 3; }",
    );
    assert!(case.run(&verify, 1).contains("E_POSTCOND_FAIL"));
}

#[test]
fn wildcard_type_alias_and_generic_are_distinguished_by_application() {
    let case = Fixture::new("types");
    case.write(
        "std/crates/std-core/lib.word",
        "pub struct Worker { n: i64 } pub type Handle = Worker;",
    );
    case.write(
        "std/crates/std-alloc/lib.word",
        "pub struct Handle<T> { value: T }",
    );
    let verify = ["verify", "app.word", "--std=std"];
    for ty in ["Handle", "Handle<i64>", "Worker"] {
        case.write("app.word", &format!("use std_core::*; use std_alloc::*; fn f(view x: {ty}) {{}} fn main() -> i64 {{ ret 0; }}"));
        case.run(&verify, 0);
    }
    case.write(
        "std/crates/std-core/lib.word",
        "pub struct Handle<T> { x: T }",
    );
    case.write(
        "app.word",
        "use std_core::*; use std_alloc::*; fn f(view x: Handle<i64>) {}",
    );
    assert!(case.run(&verify, 2).contains("E_PARSE_ERROR"));
}

#[test]
fn strict_summary_preserves_trap_paths_and_rechecks_source_and_policy() {
    let case = Fixture::new("strict");
    let verify = ["verify", "app.word", "--std=std"];
    case.write(
        "std/crates/std-core/lib.word",
        "pub fn check(x: i64) eff { io } { if x < 0 { rt.trap(); } io.print(x); }",
    );
    case.write(
        "app.word",
        "use std_core::*; fn main() -> i64 eff { io } { check(1); ret 0; }",
    );
    let cold = case.run(&verify, 0);
    let warm = case.run(&verify, 0);
    assert_eq!(
        cold.split_once("\"trap_sites\":").unwrap().1,
        warm.split_once("\"trap_sites\":").unwrap().1
    );
    assert_eq!(count(&warm, "functions"), count(&warm, "cache_hits"));
    let path = "std/crates/std-core/Word.toml";
    let original = fs::read_to_string(case.0.join(path)).unwrap();
    case.write(path, &format!("{original}allowed_effects = []\n"));
    assert!(case.run(&verify, 3).contains("E_CAP_BUDGET_EXCEEDED"));
    case.write(path, &original);
    case.write(
        "app.word",
        "use std_core::*; fn main() -> i64 ens ret == 1 { ret 0; }",
    );
    assert!(case.run(&verify, 1).contains("E_POSTCOND_FAIL"));
}
