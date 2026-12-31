use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

const NODE: &str = r#"
const wasm = new WebAssembly.Module(require('fs').readFileSync('probe.wasm'));
const env = { trace: n => console.log(String(n)) };
const {main} = new WebAssembly.Instance(wasm, {env}).exports;
if (main() !== 0n) throw new Error('main failed');
"#;

struct Probe(PathBuf);

fn compiler() -> PathBuf {
    env::var_os("WORD3_TRY_WORDC")
        .map_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_wordc")), PathBuf::from)
}

impl Probe {
    fn new(name: &str) -> Self {
        let dir = env::temp_dir().join(format!("word_try_{}_{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn wordc(&self, source: &str, args: &[&str]) -> Output {
        fs::write(self.0.join("probe.word"), source).unwrap();
        Command::new(compiler())
            .current_dir(&self.0)
            .env_remove("WORD_STD")
            .args(args)
            .args(["probe.word", "--no-cache"])
            .output()
            .unwrap()
    }

    fn wasm(&self, source: &str) -> Output {
        let source = source
            .replace("io.println", "trace")
            .replace("{ io }", "{ ffi }");
        let source = format!("extern \"C\" fn trace(n: i64) eff {{ ffi }};\n{source}");
        let built = self.wordc(
            &source,
            &["build", "--target=wasm32", "--release", "-o", "probe.wasm"],
        );
        assert!(built.status.success(), "{built:?}");
        let output = Command::new("node")
            .current_dir(&self.0)
            .args(["-e", NODE])
            .output()
            .expect("Node is required for wasm32 execution");
        fs::remove_file(self.0.join("probe.wasm")).unwrap();
        output
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compare(name: &str, sites: &[(&str, &str)], expected: &[i64]) {
    let template = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../bench/word3/try-exits/{name}.word.tpl")),
    )
    .unwrap();
    assert_eq!(template.matches("@site@").count(), sites.len(), "{name}");
    let mut source = template.clone();
    let mut explicit = template;
    for &(question, expanded) in sites {
        source = source.replacen("@site@", question, 1);
        explicit = explicit.replacen("@site@", expanded, 1);
    }
    assert!(source.contains('?') && !explicit.contains('?'));
    let probe = Probe::new(name);
    for (form, program) in [("match", explicit), ("try", source)] {
        let check = |backend: &str, output: Output| {
            assert!(
                output.status.success(),
                "{name}/{form}/{backend}: {output:?}\n{program}"
            );
            let stdout = String::from_utf8(output.stdout).unwrap();
            let events: Vec<i64> = stdout.lines().map(|line| line.parse().unwrap()).collect();
            assert_eq!(events, expected, "{name}/{form}/{backend}");
            println!("word3-trace {name} {form} {backend} {events:?}");
        };
        let interpreted = probe.wordc(
            &program,
            &["run", "--interp", "--leak-check", "--steps=100000"],
        );
        assert!(
            String::from_utf8_lossy(&interpreted.stderr)
                .lines()
                .any(|l| l == "live_heap_blocks=0"),
            "{interpreted:?}\n{program}"
        );
        check("interp", interpreted);
        check("wasm32", probe.wasm(&program));
        let target = match (env::consts::OS, env::consts::ARCH) {
            ("macos", "aarch64") => "macos-arm64",
            ("linux", "x86_64") => "linux-x64",
            ("linux", "aarch64") => "linux-arm64",
            _ => continue,
        };
        check(
            target,
            probe.wordc(
                &program,
                &["run", "--release", &format!("--target={target}")],
            ),
        );
    }
}

#[test]
fn arguments() {
    compare(
        "arguments",
        &[(
            "ret .Ok(combine(first(), middle()?, later()));",
            "let a = first();
         let b: i64 = match middle() {
            .Ok(x) => x,
            .Err(e) => { ret .Err(e); },
         };
         ret .Ok(combine(a, b, later()));",
        )],
        &[10, 11, 12, 20, 21, 22],
    );
}

#[test]
fn owned() {
    compare(
        "owned",
        &[
            (
                "make(31)?;",
                "match make(31) { .Ok(v) => {}, .Err(e) => { ret .Err(e); }, }",
            ),
            (
                "source?",
                "match source { .Ok(v) => v, .Err(e) => { ret .Err(e); }, }",
            ),
            (
                "make(33)?",
                "match make(33) { .Ok(v) => v, .Err(e) => { ret .Err(e); }, }",
            ),
        ],
        &[31, 41, 32, 33, 42, 34, 43],
    );
}

#[test]
fn nested() {
    compare(
        "nested",
        &[(
            "pick(k)??",
            "match pick(k) {
            .Some(inner) => match inner {
                .Some(v) => v,
                .None => { ret .None; },
            },
            .None => { ret .None; },
        }",
        )],
        &[0, 56, 50, 54, 51, 54, 52, 52, 55, 1, 56],
    );
}

#[test]
fn boolean() {
    compare("boolean", &[
        ("flag && gate(90)?", "if flag { match gate(90) { .Some(v) => v, .None => { ret .None; }, } } else { false }"),
        ("!flag || gate(91)?", "if !flag { true } else { match gate(91) { .Some(v) => v, .None => { ret .None; }, } }"),
        ("!flag && gate(60)?", "if !flag { match gate(60) { .Some(v) => v, .None => { ret .None; }, } } else { false }"),
        ("flag || gate(61)?", "if flag { true } else { match gate(61) { .Some(v) => v, .None => { ret .None; }, } }"),
    ], &[60, 61, 62]);
}

#[test]
fn loop_condition() {
    compare(
        "loop",
        &[
            ("while check(i, fail)?", "while true"),
            (
                "if i >= 2",
                "let next = match check(i, fail) {
            .None => { ret .None; },
            .Some(v) => v,
         };
         if !next { break; }
         if i >= 2",
            ),
        ],
        &[0, 70, 1, 70, 2, 71, 2, 0, 70, 1, 70, 2, 72],
    );
}

#[test]
fn writeback() {
    compare(
        "writeback",
        &[(
            "fail()?",
            "match fail() { .Ok(v) => v, .Err(e) => { ret .Err(e); }, }",
        )],
        &[80, 81, 82, 83],
    );
}

#[test]
fn aggregate() {
    compare(
        "aggregate",
        &[(
            "let p = Pair { a: mark(100), b: get(101)? };
    let xs: [i64; 2] = [mark(102), get(103)?];
    io.println(xs[get(104)? & 1]);
    let y = receiver()?.use_second(get(106)?);
    io.println(y);
    let z = [get(108)?, mark(109)];",
            "let a = mark(100);
         let b = match get(101) { .Some(v) => v, .None => { ret .None; }, };
         let p = Pair { a: a, b: b };
         let first = mark(102);
         let second = match get(103) { .Some(v) => v, .None => { ret .None; }, };
         let xs: [i64; 2] = [first, second];
         let i = match get(104) { .Some(v) => v, .None => { ret .None; }, };
         io.println(xs[i & 1]);
         let recv = match receiver() { .Some(v) => v, .None => { ret .None; }, };
         let arg = match get(106) { .Some(v) => v, .None => { ret .None; }, };
         let y = recv.use_second(arg);
         io.println(y);
         let item = match get(108) { .Some(v) => v, .None => { ret .None; }, };
         let z = [item, mark(109)];",
        )],
        &[100, 101, 102, 103, 104, 102, 105, 106, 106, 107, 108, 110],
    );
}

#[test]
fn semantic_rejections() {
    println!("word3-compiler {}", compiler().display());
    let probe = Probe::new("reject");
    let common = "enum Result<T, E> { Ok(T), Err(E) }
                  struct Tag { n: i64 }
                  drop Tag(self) {}";
    for (case, code, body) in [
        ("borrowed", "E_STACK_ESCAPE",
         "fn test(view r: Result<i64, Tag>) -> Result<bool, Tag> { let x = r?; ret .Ok(x > 0); }"),
        ("custom_drop", "E_UNSUPPORTED_DROP",
         "drop Result<T, E>(self) {}
          fn test(own r: Result<i64, i64>) -> Result<bool, i64> { let x = r?; ret .Ok(x > 0); }"),
        ("moved", "E_USE_AFTER_MOVE",
         "fn test(own r: Result<i64, Tag>) -> Result<i64, Tag> { let x = r?; ret r; }"),
        ("leak", "E_RESOURCE_LEAK",
         "resource Handle[Live]
          fn test(own h: Handle@Live, r: Result<i64, i64>) -> Result<bool, i64> {
              let x = r?; consume h; ret .Ok(x > 0);
          }"),
        ("old", "E_POSTCOND_FAIL",
         "struct Meter { len: i64 }
          fn test(inout m: Meter, r: Result<i64, i64>) -> Result<bool, i64>
              ens m.len == old(m.len)
          {
              let saved = m.len; m.len = 0; let x = r?; m.len = saved; ret .Ok(x > 0);
          }"),
        ("opaque", "E_TYPE_INV",
         "opaque struct Meter { len: i64 } inv len >= 0
          fn test(inout m: Meter, r: Result<i64, i64>) -> Result<bool, i64> {
              m.len = -1; let x = r?; m.len = 0; ret .Ok(x > 0);
          }"),
        ("post", "E_POSTCOND_FAIL",
         "enum Option<T> { None, Some(T) }
          fn test(r: Option<i64>) -> Option<bool> ens ret != .None { let x = r?; ret .Some(x > 0); }"),
        ("residual", "E_TYPE_MISMATCH",
         "fn test(r: Result<i64, i64>) -> Result<bool, bool> { let x = r?; ret .Ok(x > 0); }"),
        ("mixed", "E_TYPE_MISMATCH",
         "enum Option<T> { None, Some(T) }
          fn test(r: Option<i64>) -> Result<bool, i64> { let x = r?; ret .Ok(x > 0); }"),
        ("shape", "E_TYPE_MISMATCH",
         "enum Option<T> { None, Some(T), Empty }
          fn test(r: Option<i64>) -> Option<bool> { let x = r?; ret .Some(x > 0); }"),
    ] {
        let source = format!("{common}\n{body}\n");
        let verify = |src: &str| probe.wordc(src, &["verify", "--format=agent"]);
        let output = verify(&source);
        assert!(matches!(output.status.code(), Some(1 | 2)), "{case}: {output:?}");
        let json = String::from_utf8(output.stdout).unwrap();
        let diags = json
            .split("\"diagnostics\": [")
            .nth(1)
            .and_then(|part| part.split("], \"warnings\":").next())
            .unwrap_or(&json);
        let codes: Vec<_> = diags
            .split("\"code\": \"")
            .skip(1)
            .map(|part| part.split('"').next().unwrap())
            .collect();
        assert!(!codes.is_empty() && codes.iter().all(|&c| c == code), "{case}: {json}");
        if code == "E_TYPE_MISMATCH" {
            let (prefix, _) = source.split_once('?').unwrap();
            let line = prefix.lines().count();
            let col = prefix.lines().last().unwrap().len() + 1;
            assert!(json.contains(&format!(r#""line": {line}, "col": {col},"#)), "{case}: {json}");
        }
        let control = if case == "opaque" {
            source.replace("m.len = -1", "m.len = 1")
        } else {
            source.replace("let x = r?;", "let x: i64 = 1;")
        };
        let repaired = verify(&control);
        assert!(repaired.status.success(), "{case} control: {repaired:?}");
        println!("word3-control {case} {}", String::from_utf8(repaired.stdout).unwrap().trim());
        println!("word3-reject {case} {}", json.trim());
    }
}
