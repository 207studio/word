use std::fs;
use std::io::Write;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Sandbox(PathBuf);

impl Sandbox {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "word_cli_gate_v12_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::SeqCst)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create sandbox");
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
        fs::write(path, content).expect("write");
    }

    fn read(&self, rel: &str) -> String {
        fs::read_to_string(self.0.join(rel)).unwrap_or_default()
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wordc"));
        command
            .args(args)
            .current_dir(&self.0)
            .env_remove("WORD_STD");
        command
    }

    fn run(&self, args: &[&str]) -> Output {
        self.command(args)
            .stdin(Stdio::null())
            .output()
            .expect("run wordc")
    }

    fn piped(&self, args: &[&str], input: &str) -> Output {
        let mut child = self
            .command(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn wordc");
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(input.as_bytes())
            .expect("feed stdin");
        child.wait_with_output().expect("wait")
    }

    fn workspace(&self, root: &str, crates: &[(&str, &str, &str)]) {
        self.write(
            &format!("{}/Word.toml", root),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        );
        for (name, manifest, source) in crates {
            let dir = format!("{}/crates/{}", root, name);
            self.write(
                &format!("{}/Word.toml", dir),
                &format!(
                    "[package]\nname = \"{}\"\nentry = \"src/lib.word\"\n{}",
                    name, manifest
                ),
            );
            self.write(&format!("{}/src/lib.word", dir), source);
        }
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn expect(output: &Output, code: i32, needle: &str) {
    let text = text(output);
    assert_eq!(output.status.code(), Some(code), "{}", text);
    assert!(text.contains(needle), "missing `{}` in: {}", needle, text);
}

const MAIN: &str = "fn main() -> i64 { ret 0; }\n";
const LIB: &str = "kind = \"lib\"\n";
const PURE: &str = "kind = \"lib\"\ndeps = [\"lib\"]\nallowed_effects = []\n";

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn word_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("read dir").flatten() {
        let path = entry.path();
        if path.is_dir() {
            word_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "word") {
            out.push(path);
        }
    }
}

fn formatted(source: &str) -> String {
    let sandbox = Sandbox::new();
    sandbox.write("f.word", source);
    expect(&sandbox.run(&["fmt", "f.word"]), 0, "");
    let out = sandbox.read("f.word");
    expect(&sandbox.run(&["fmt", "--check", "f.word"]), 0, "");
    out
}

#[test]
fn fmt_copies_utf8_in_strings_and_comments() {
    for text in ["é", "한글", "🦀", "é 한글  🦀"] {
        let out = formatted(&format!("fn   main() -> i64 eff {{io}} {{ // {text}\nio.print(\"{text}\");\nio.print(\"\\{text}\");\nret 0; }}\n"));
        let wanted = format!("fn main() -> i64 eff {{io}} {{ // {text}\n    io.print(\"{text}\");\n    io.print(\"\\{text}\");\n    ret 0; }}\n");
        assert_eq!(out, wanted);
    }
}

#[test]
fn fmt_copies_char_literals_and_escapes() {
    let out = formatted("fn main() -> i64 {\nlet a: i64   = '\"'; let b = '\\''; let c = '{';\nlet d = ' '; // it's \"fine\n// \"\"\" é\nret 0;\n}\n");
    assert_eq!(out, "fn main() -> i64 {\n    let a: i64 = '\"'; let b = '\\''; let c = '{';\n    let d = ' '; // it's \"fine\n    // \"\"\" é\n    ret 0;\n}\n");
}

#[test]
fn fmt_keeps_every_byte_of_multiline_strings() {
    let literals = [
        "\"\"\"say \"a    b\" // keep   this\"\"\"",
        "\"\"\"a   b  \n  x \"q  r\"   \n\n\n\t  end\t\n   \"\"\"",
        "\"\"\"한글  é\n}  }  {\r\n🦀   \"\"\"",
        "\"\"\"\\\"\"\" \\\\  \"\"\"",
        "\"one\n   two  \n three\"",
    ];
    for literal in literals {
        let out = formatted(&format!(
            "fn main() -> i64 eff {{io}} {{\nio.print({literal}  );\nret   0;\n}}\n"
        ));
        assert_eq!(
            out,
            format!("fn main() -> i64 eff {{io}} {{\n    io.print({literal} );\n    ret 0;\n}}\n")
        );
    }
}

#[test]
fn fmt_always_processes_named_files() {
    let sandbox = Sandbox::new();
    expect(
        &sandbox.piped(&["fmt", "--check", "/dev/stdin"], "][ garbage"),
        2,
        "/dev/stdin",
    );
    expect(
        &sandbox.piped(&["fmt", "--check", "/dev/stdin"], "fn   main() {}\n"),
        1,
        "would reformat",
    );
    expect(
        &sandbox.piped(&["fmt", "--check", "/dev/stdin"], MAIN),
        0,
        "",
    );
    for name in ["garbage.txt", "garbage", "garbage.word.bak"] {
        sandbox.write(name, "][ garbage");
        expect(&sandbox.run(&["fmt", "--check", name]), 2, name);
        expect(&sandbox.run(&["fmt", name]), 2, name);
        assert_eq!(sandbox.read(name), "][ garbage");
    }
    sandbox.write("notes", "fn   main() {}\n");
    expect(&sandbox.run(&["fmt", "notes"]), 0, "");
    assert_eq!(sandbox.read("notes"), "fn main() {}\n");
    expect(&sandbox.run(&["fmt", "--check", "."]), 0, "");
}

#[test]
fn fmt_rewrites_through_a_named_symlink_and_keeps_the_mode() {
    let sandbox = Sandbox::new();
    sandbox.write("real.word", "fn   main() {}\n");
    fs::set_permissions(
        sandbox.0.join("real.word"),
        fs::Permissions::from_mode(0o640),
    )
    .expect("chmod");
    symlink("real.word", sandbox.0.join("link.word")).expect("symlink");
    expect(&sandbox.run(&["fmt", "link.word"]), 0, "");
    assert!(fs::symlink_metadata(sandbox.0.join("link.word"))
        .expect("link")
        .file_type()
        .is_symlink());
    assert_eq!(sandbox.read("real.word"), "fn main() {}\n");
    assert_eq!(
        fs::metadata(sandbox.0.join("real.word"))
            .expect("meta")
            .permissions()
            .mode()
            & 0o777,
        0o640
    );
}

#[test]
fn fmt_needs_no_name_resolution() {
    let sandbox = Sandbox::new();
    sandbox.write(
        "user.word",
        "import \"shapes.word\"\n\nfn area(view r: Rect, own b: Box<Rect>) -> [Rect; SIDES] {\n    ret r.w;\n}\n",
    );
    sandbox.write("uses.word", "use shapes::{Rect, Shape, LIMIT}\n\nimpl Shape for Rect {\n    fn a(view self) -> i64 { ret 1; }\n}\ntype Small = i64{v < LIMIT}\n");
    expect(
        &sandbox.run(&["fmt", "--check", "user.word", "uses.word"]),
        0,
        "",
    );
}

#[test]
fn fmt_preserves_every_token_of_the_shipped_sources() {
    let mut files = Vec::new();
    ["std", "selfhost", "examples"]
        .iter()
        .for_each(|dir| word_files(&repo().join(dir), &mut files));
    assert!(files.len() > 10, "{:?}", files);
    let kinds = |source: &str| -> Vec<_> {
        let tokens = word_parse::lexer::tokenize(source).expect("lex");
        tokens.into_iter().map(|t| t.kind).collect()
    };
    let sandbox = Sandbox::new();
    for (index, file) in files.iter().enumerate() {
        let source = fs::read_to_string(file).expect("read");
        let name = format!("{}.word", index);
        sandbox.write(&name, &source);
        expect(&sandbox.run(&["fmt", &name]), 0, "");
        let once = sandbox.read(&name);
        assert!(kinds(&source) == kinds(&once), "{}", file.display());
        expect(&sandbox.run(&["fmt", &name]), 0, "");
        assert!(once == sandbox.read(&name), "{}", file.display());
    }
}

fn merge(base: &str, a: &str, b: &str) -> (Output, String) {
    let sandbox = Sandbox::new();
    for (name, source) in [("base.word", base), ("a.word", a), ("b.word", b)] {
        sandbox.write(name, source);
    }
    let output = sandbox.run(&[
        "parallel-merge",
        "base.word",
        "a.word",
        "b.word",
        "--allow-contract-weakening",
        "-o",
        "out.word",
    ]);
    (output, sandbox.read("out.word"))
}

fn merged(base: &str, a: &str, b: &str) -> String {
    let (output, merged) = merge(base, a, b);
    expect(&output, 0, "merged_proven=true");
    merged
}

fn conflicts(base: &str, a: &str, b: &str) {
    let (output, merged) = merge(base, a, b);
    expect(&output, 1, "E_MERGE_CONFLICT");
    assert!(merged.is_empty(), "{}", merged);
}

fn in_order(text: &str, needles: &[&str]) {
    let mut from = 0;
    for needle in needles {
        let at = text[from..]
            .find(needle)
            .unwrap_or_else(|| panic!("missing `{}` in order in:\n{}", needle, text));
        from += at + needle.len();
        assert_eq!(text.matches(needle).count(), 1, "{}", text);
    }
}

#[test]
fn both_sides_may_add_commented_blocks() {
    let ext = |note: &str, f: &str| {
        format!("// {note}\nextern \"C\" {{\n    fn {f}(x: i64) -> i64 eff {{ io }};\n}}\n\n{MAIN}")
    };
    let out = merged(
        MAIN,
        &ext("libc math", "abs"),
        &ext("libc stdio", "putchar"),
    );
    in_order(
        &out,
        &[
            "// libc math\nextern",
            "fn abs",
            "// libc stdio\nextern",
            "fn putchar",
        ],
    );
    let base = format!("struct P {{ x: i64 }}\n\n{MAIN}");
    let imp = |note: &str, f: &str| {
        base.replace(
            "\n\n",
            &format!("\n\n// {note}\nimpl P {{\n    fn {f}(view self) -> i64 {{ ret 1; }}\n}}\n\n"),
        )
    };
    let out = merged(&base, &imp("getters", "a"), &imp("setters", "b"));
    in_order(
        &out,
        &["// getters\nimpl P", "fn a(", "// setters\nimpl P", "fn b("],
    );
    conflicts(
        &base,
        &imp("getters", "a"),
        &imp("getters", "a").replace("ret 1;", "ret 2;"),
    );
    let block = imp("getters", "a");
    let grown = |f: &str| {
        block.replace(
            "ret 1; }\n",
            &format!("ret 1; }}\n    // about {f}\n    fn {f}(view self) -> i64 {{ ret 3; }}\n"),
        )
    };
    let out = merged(&block, &grown("c"), &grown("d"));
    in_order(
        &out,
        &[
            "impl P",
            "fn a(",
            "// about c\n    fn c(",
            "// about d\n    fn d(",
        ],
    );
    conflicts(
        &block,
        &block.replace("ret 1;", "ret 4;"),
        &block.replace("ret 1;", "ret 5;"),
    );
}

#[test]
fn both_sides_may_implement_different_interfaces() {
    let base = format!("struct P {{ x: i64 }}\niface A {{ fn a(view self) -> i64; }}\niface B {{ fn b(view self) -> i64; }}\n\n{MAIN}");
    let add = |iface: &str, f: &str, value: i64| {
        format!("{base}\n// {iface} for P\nimpl {iface} for P {{\n    fn {f}(view self) -> i64 {{ ret {value}; }}\n}}\n")
    };
    let out = merged(&base, &add("A", "a", 1), &add("B", "b", 1));
    in_order(
        &out,
        &["// A for P\nimpl A for P", "// B for P\nimpl B for P"],
    );
    conflicts(&base, &add("A", "a", 1), &add("A", "a", 2));
}

#[test]
fn deleting_one_block_leaves_edits_of_its_twin_alone() {
    let block = |note: &str, f: &str| {
        format!("// {note}\nextern \"C\" {{\n    fn {f}(x: i64) -> i64 eff {{ io }};\n}}\n\n")
    };
    let base = format!(
        "{}{}{MAIN}",
        block("A block", "abs"),
        block("B block", "putchar")
    );
    let a = base.replace(&block("A block", "abs"), "");
    let out = merged(
        &base,
        &a,
        &base.replace("// B block", "// B block, reviewed"),
    );
    assert_eq!(out, a.replace("// B block", "// B block, reviewed"));
}

#[test]
fn detached_comments_never_migrate_onto_declarations() {
    let base = format!("// notes\n\nfn g() -> i64 {{ ret 1; }}\n{MAIN}");
    let a = format!("fn k() -> i64 {{ ret 3; }}\n\n{base}");
    let out = merged(&base, &a, MAIN);
    assert!(
        out.contains("fn k()") && !out.contains("fn g()") && !out.contains("notes"),
        "{}",
        out
    );
    let out = merged(&base, &a, &format!("// notes\n\n{MAIN}"));
    assert!(
        out.contains("// notes\n\n") && !out.contains("fn g()"),
        "{}",
        out
    );
    let edited = base.replace("ret 1;", "ret 5;");
    let out = merged(&base, &base.replace("// notes", "// better notes"), &edited);
    assert_eq!(out, edited.replace("// notes", "// better notes"));
    conflicts(
        &base,
        &base.replace("notes", "from a"),
        &base.replace("notes", "from b"),
    );
}

#[test]
fn repeated_section_rules_follow_their_neighbours() {
    let f =
        |name: &str, value: i64| format!("// ----\n\nfn {name}() -> i64 {{ ret {value}; }}\n\n");
    let base = format!("{}{}{}{MAIN}", f("p", 1), f("q", 1), f("r", 1));
    let a = format!("{}{}{MAIN}", f("q", 1), f("r", 1));
    let b = format!("{}{}{}{MAIN}", f("p", 1), f("q", 1), f("r", 9));
    assert_eq!(
        merged(&base, &a, &b),
        format!("{}{}{MAIN}", f("q", 1), f("r", 9))
    );
}

#[test]
fn merge_units_do_not_depend_on_how_imported_names_are_spelled() {
    let base = "import \"p.word\"\n\nimpl P {\n    fn a(view self) -> i64 { ret 1; }\n}\n";
    let sandbox = Sandbox::new();
    sandbox.write("p.word", "struct P { x: i64 }\n");
    sandbox.write("base.word", base);
    sandbox.write("a.word", &format!("{base}\nfn f() -> i64 {{ ret 1; }}\n"));
    sandbox.write("b.word", &base.replace("ret 1;", "ret 2;"));
    let output = sandbox.run(&[
        "parallel-merge",
        "base.word",
        "a.word",
        "b.word",
        "-o",
        "out.word",
    ]);
    expect(&output, 0, "merged_proven=true");
    let out = sandbox.read("out.word");
    assert!(out.contains("fn f()") && out.contains("ret 2;"), "{}", out);
}

fn audit_and_verify(app: &str, lib: &str, code: i32) {
    let sandbox = Sandbox::new();
    sandbox.workspace("ws", &[("app", PURE, app), ("lib", LIB, lib)]);
    let audit = sandbox.run(&["ws", "audit", "ws", "--format=agent"]);
    assert_eq!(audit.status.code(), Some(code), "{}\n{}", app, text(&audit));
    if code == 3 {
        expect(&audit, 3, "\"effect\": \"io\"");
        assert!(!text(&audit).contains("__any"), "{}", text(&audit));
    }
}

#[test]
fn audit_charges_generic_functions_for_bounds_and_drops() {
    let z = "pub iface Z { fn z(view self) -> i64 eff { io }; }\n";
    let loud = "pub struct Loud { x: i64 }\ndrop Loud(self) eff { io } { io.println(\"D\"); }\npub struct Cell<T> { v: T }\npub enum Opt<T> { Some(T), None }\npub fn mk() -> Loud { ret Loud { x: 1 }; }\npub fn eat<T>(own t: T) -> i64 { ret 1; }\n";
    let io = 3;
    audit_and_verify(
        "use lib::Z;\npub fn f<T: Z>(view t: T) -> i64 { ret t.z(); }\n",
        z,
        io,
    );
    audit_and_verify("use lib::Loud;\nuse lib::Cell;\npub fn f<T>(own c: Cell<Loud>, own t: T) -> i64 { ret 1; }\n", loud, io);
    audit_and_verify("use lib::Loud;\nuse lib::Opt;\npub fn f<T>(own c: Opt<Loud>, own t: T) -> i64 { ret 1; }\n", loud, io);
}

#[test]
fn audit_keeps_templates_that_have_a_pure_instance() {
    let z = "pub iface Z { fn z(view self) -> i64 eff { io }; }\n";
    let app = "use lib::Z;\npub struct S { x: i64 }\nimpl Z for S { fn z(view self) -> i64 { ret 1; } }\nfn f<T: Z>(view t: T) -> i64 { ret t.z(); }\npub fn k(view s: S) -> i64 { ret f(s); }\n";
    audit_and_verify(app, z, 3);
    audit_and_verify(app, &z.replace(" eff { io }", ""), 0);
}

#[test]
fn audit_sees_effects_behind_inferred_type_arguments() {
    let lib = "pub struct Loud { x: i64 }\ndrop Loud(self) eff { io } { io.println(\"D\"); }\npub struct Quiet { x: i64 }\npub fn mk() -> Loud { ret Loud { x: 1 }; }\npub fn hush() -> Quiet { ret Quiet { x: 1 }; }\npub fn eat<T>(own t: T) -> i64 { ret 1; }\npub iface Z { fn z(view self) -> i64; }\n";
    let app = |params: &str, make: &str| {
        format!("use lib::{{mk, hush, eat, Z}};\nfn f<{params}>(own u: U) -> i64 {{ let l = {make}(); ret eat(l); }}\n")
    };
    for params in ["U", "U: Z", "U, W: Copy"] {
        audit_and_verify(&app(params, "mk"), lib, 3);
        audit_and_verify(&app(params, "hush"), lib, 0);
    }
}

#[test]
fn a_run_that_selects_no_crate_is_an_error() {
    let sandbox = Sandbox::new();
    sandbox.write("empty/Word.toml", "[workspace]\nmembers = []\n");
    sandbox.workspace(
        "ws",
        &[(
            "a",
            "kind = \"lib\"\ntargets = [\"wasm32\"]\n",
            "pub fn f() -> i64 { ret 1; }\n",
        )],
    );
    for format in ["--format=human", "--format=agent"] {
        for args in [
            ["ws", "verify", "empty", "--target=linux-x64", format],
            ["ws", "audit", "empty", "--target=linux-x64", format],
            ["ws", "verify", "ws", "--target=linux-x64", format],
            ["ws", "audit", "ws", "--target=linux-x64", format],
            ["ws", "build", "ws", "--target=linux-x64", format],
        ] {
            let output = sandbox.run(&args);
            assert_eq!(
                output.status.code(),
                Some(2),
                "{:?} {}",
                args,
                text(&output)
            );
            for claim in ["PROVEN", "CLEAN", "\"ok\": true"] {
                assert!(
                    !text(&output).contains(claim),
                    "{:?} {}",
                    args,
                    text(&output)
                );
            }
        }
    }
    expect(
        &sandbox.run(&["ws", "verify", "ws", "--target=wasm32"]),
        0,
        "crates=1",
    );
    expect(
        &sandbox.run(&["ws", "audit", "ws", "--target=wasm32"]),
        0,
        "CLEAN",
    );
    expect(
        &sandbox.run(&[
            "ws",
            "parallel-merge",
            "empty",
            "empty",
            "empty",
            "-o",
            "out",
        ]),
        2,
        "nothing was checked",
    );
    let fanout = sandbox.run(&[
        "ws",
        "parallel-merge",
        "ws",
        "ws",
        "ws",
        "-o",
        "out2",
        "--format=agent",
    ]);
    expect(&fanout, 0, "\"targets_skipped\": [\"linux-x64\"");
}

#[test]
fn every_command_lists_the_manifest_target_names() {
    let sandbox = Sandbox::new();
    let help = text(&sandbox.run(&["--help"]));
    let unknown = text(&sandbox.run(&["ws", "verify", ".", "--target=vax"]));
    for target in word_manifest::manifest::TARGET_NAMES {
        assert!(
            help.contains(target) && unknown.contains(target),
            "{}",
            target
        );
    }
}

#[test]
fn single_files_cannot_redeclare_builtins() {
    let sandbox = Sandbox::new();
    for name in ["min", "max", "sat_sub", "wrapping_add"] {
        sandbox.write("f.word", &format!("fn {name}(x: i64, y: i64) -> i64 {{ ret 42; }}\nfn main() -> i64 {{ ret {name}(3, 4); }}\n"));
        sandbox.write(
            "user.word",
            &format!("import \"f.word\"\nfn g() -> i64 {{ ret {name}(3, 4); }}\n"),
        );
        for args in [
            &["verify", "f.word"][..],
            &["build", "f.word", "-o", "out"],
            &["run", "f.word"],
            &["run", "--interp", "f.word"],
            &["ir", "f.word"],
            &["verify", "user.word"],
        ] {
            expect(&sandbox.run(args), 2, "E_DUPLICATE_SYMBOL");
        }
    }
    sandbox.write("ok.word", "fn main() -> i64 { ret min(0, 4); }\n");
    expect(
        &sandbox.run(&["verify", "ok.word", "--no-cache"]),
        0,
        "PROVEN OK",
    );
}

#[test]
fn imported_names_have_one_definition() {
    let sandbox = Sandbox::new();
    sandbox.write("lib.word", "struct S { a: i64 }\nenum E { A, B }\nconst K: i64 = 3;\ntype T = i64\niface I { fn q(view self) -> i64; }\n");
    sandbox.write("mid.word", "import \"lib.word\"\n");
    let copies = [
        ("struct S { a: i64 }", "1:1"),
        ("enum E { A, B }", "2:1"),
        ("const K: i64 = 3;", "3:1"),
        ("type T = i64", "4:1"),
        ("iface I { fn q(view self) -> i64; }", "5:1"),
        ("struct E { a: i64 }", "2:1"),
        ("type S = i64", "1:1"),
        ("struct T { a: i64 }", "4:1"),
        ("const K: i64 = 4;", "3:1"),
    ];
    for (copy, first) in copies {
        for import in ["lib", "mid"] {
            sandbox.write(
                "main.word",
                &format!("import \"{import}.word\"\n{copy}\n{MAIN}"),
            );
            let output = sandbox.run(&["verify", "main.word", "--no-cache"]);
            expect(&output, 2, "E_DUPLICATE_SYMBOL");
            expect(&output, 2, &format!("lib.word:{first}"));
            expect(&output, 2, "main.word:2:1");
        }
    }
    sandbox.write("diamond.word", &format!("import \"mid.word\"\nimport \"lib.word\"\nfn f(view s: S, t: T) -> i64 {{ ret K; }}\n{MAIN}"));
    expect(
        &sandbox.run(&["verify", "diamond.word", "--no-cache"]),
        0,
        "PROVEN OK",
    );
}

#[test]
fn the_deepest_accepted_input_fits_every_compiler_thread() {
    let sandbox = Sandbox::new();
    let chain = |f: &str| {
        format!(
            "pub fn {f}(a: i64) -> i64 req a == 1 {{ let z: i64 = a{}; ret z; }}\n",
            " + 0".repeat(2040)
        )
    };
    let (a, b) = (chain("f"), chain("g"));
    sandbox.workspace("ws", &[("a", LIB, &a), ("b", LIB, &b)]);
    for jobs in ["--jobs=1", "--jobs=4"] {
        expect(
            &sandbox.run(&["ws", "verify", "ws", jobs, "--no-cache"]),
            0,
            "crates=2",
        );
    }
    let nested = format!(
        "fn main() -> i64 {{ let a: i64 = 1; let z: i64 = {}a{}{}; ret 0; }}\n",
        "if a == 1 { ".repeat(22),
        " + 0".repeat(2030),
        " } else { 0 }".repeat(22)
    );
    sandbox.write("nested.word", &nested);
    expect(&sandbox.run(&["ir", "nested.word"]), 0, "main");
}

#[test]
fn ir_uses_the_shared_exit_codes() {
    let sandbox = Sandbox::new();
    sandbox.write("bad.word", "][");
    expect(&sandbox.run(&["ir", "bad.word"]), 2, "E_PARSE");
    expect(&sandbox.run(&["ir", "missing.word"]), 4, "E_IO");
}

#[test]
fn debug_and_release_flags_are_command_specific() {
    let sandbox = Sandbox::new();
    sandbox.write("main.word", MAIN);
    let help = text(&sandbox.run(&["--help"]));
    let build = help.lines().find(|l| l.contains("wordc build ")).unwrap();
    assert!(build.contains("--debug") && build.contains("-g"));
    for args in [
        &["run", "-g"][..],
        &["verify", "--debug"],
        &["verify", "--release"],
        &["build", "--debug=true"],
        &["build", "--debug", "--target=wasm32"],
        &["build", "-g", "--target=ios-arm64"],
        &["build", "-g", "--target=linux-x64", "--emit=obj"],
        &[
            "build",
            "-g",
            "--target=macos-arm64",
            "--emit=obj",
            "--linker=system",
        ],
    ] {
        let mut args = args.to_vec();
        args.push("main.word");
        expect(&sandbox.run(&args), 2, "E_CLI_USAGE");
    }
    assert!(!sandbox.0.join("a.word.out").exists());
    assert!(!sandbox.0.join("a.word.o").exists());
}

#[test]
fn debug_build_reports_the_malformed_expression_at_its_source() {
    let sandbox = Sandbox::new();
    sandbox.write("main.word", "import \"bad.word\";\n");
    sandbox.write("bad.word", "fn main() -> i64 {\n    ret 1 + ;\n}\n");
    for entry in ["bad.word", "main.word"] {
        let out = sandbox.run(&[
            "build",
            "-g",
            entry,
            "--target=linux-x64",
            "--format=agent",
            "--no-cache",
        ]);
        expect(&out, 2, "\"code\": \"E_PARSE\"");
        assert!(
            text(&out).contains("\"file\": \"bad.word\", \"line\": 2, \"col\": 13"),
            "{}",
            text(&out)
        );
        assert!(text(&out).contains("expected expression, found ';'"));
    }
    sandbox.write(
        "bad.word",
        "fn main() -> i64 {\n let x = 1;\n let y = x +\n ret 0;\n}\n",
    );
    for args in [
        &["run", "--release", "main.word", "--no-cache"][..],
        &["ir", "main.word"],
        &["inspect", "main.word", "--format=human"],
    ] {
        let out = sandbox.run(args);
        expect(
            &out,
            2,
            "[E_PARSE] bad.word:4:2: expected expression, found 'ret'",
        );
    }
}

#[test]
fn runtime_loop_matches_the_scalar_checksum_through_the_large_odd_tail() {
    let sandbox = Sandbox::new();
    let kernel = fs::read_to_string(repo().join("bench/kernels/sum.word")).unwrap();
    let (definitions, _) = kernel.split_once("fn main(").unwrap();
    let mut program = format!("{definitions}\nfn main() -> i64 eff {{ io }} {{\n");
    for count in [-7, 0, 1, 2, 3, 17, 100, 150_000_000, 150_000_001] {
        program.push_str(&format!(
            "io.println(kernel(12345, bench_input({count})));\n"
        ));
    }
    program.push_str("ret 0;\n}\n");
    sandbox.write("trip.word", &program);
    let output = sandbox.run(&["run", "--release", "trip.word", "--no-cache"]);
    expect(&output, 0, "382176531893063939");
    assert_eq!(
        output.stdout,
        b"0\n0\n235318264\n803918936\n2700003714\n20652944170\n111134441541\n379213923212553708\n382176531893063939\n"
    );
}

#[test]
fn debug_outputs_are_opt_in_and_reproducible() {
    let sandbox = Sandbox::new();
    let source = repo().join("examples/verified_v1_showcase.word");
    let source = source.to_str().unwrap();
    let build = |flags: &[&str], name: &str| {
        let mut args = vec!["build", source, "--no-cache", "-o", name];
        args.extend_from_slice(flags);
        expect(&sandbox.run(&args), 0, "BUILT");
        fs::read(sandbox.0.join(name)).unwrap()
    };
    let plain = build(&["--target=linux-x64"], "plain");
    let elf = build(&["--target=linux-x64", "--debug"], "debug");
    assert!(elf.starts_with(b"\x7fELF"));
    assert!(!plain.windows(11).any(|w| w == b".debug_line"));
    assert!(elf.windows(11).any(|w| w == b".debug_line"));
    assert!(elf.windows(11).any(|w| w == b"grid_index\0"));
    assert!(elf == build(&["--target=linux-x64", "-g"], "other"));
    let mac = "--target=macos-arm64";
    let obj = build(&[mac, "-g", "--emit=obj"], "explicit");
    assert!(obj.windows(12).any(|w| w == b"__debug_line"));
    assert!(obj == build(&[mac, "--debug", "--linker=none"], "unlinked"));
    assert!(obj == build(&[mac, "-g"], "implicit.o"));
    #[cfg(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64")
    ))]
    {
        let run = sandbox.run(&["run", "--release", source, "--no-cache"]);
        expect(&run, 0, "144\n47\n7\n42\n254\n1\n");
        let target = if cfg!(target_os = "macos") {
            mac
        } else {
            "--target=linux-x64"
        };
        let exe = build(&[target, "--release", "-g"], "first");
        assert!(
            exe == build(
                &[target, "--release", "--debug", "--linker=system"],
                "second"
            )
        );
        let executed = Command::new(sandbox.0.join("second")).output().unwrap();
        assert!(executed.status.success());
        assert_eq!(executed.stdout, run.stdout);
    }
    assert!(!sandbox.0.join(".wordcache").exists());
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn linked_debug_rows_match_symbols_and_defining_files() {
    let sandbox = Sandbox::new();
    let lib = "\n\n\n\npub fn helper(x: i64) -> i64 { ret x ^ 42; }\n";
    sandbox.write("lib.word", lib);
    sandbox.workspace("std", &[("std-util", LIB, lib)]);
    for (import, helper, file) in [
        ("import \"lib.word\";", "_helper", "lib.word"),
        (
            "use std_util::helper",
            "_std_util__helper",
            "std-util/src/lib.word",
        ),
    ] {
        sandbox.write(
            "main.word",
            &format!("{import}\n\nfn main() -> i64 {{ ret helper(42); }}\n"),
        );
        let build = sandbox.run(&[
            "build",
            "-g",
            "main.word",
            "--target=macos-arm64",
            "--std=std",
            "--no-cache",
            "-o",
            "app",
        ]);
        expect(&build, 0, "BUILT");
        let inspect = |tool: &str, flag: &str| {
            let out = Command::new(tool)
                .arg(flag)
                .arg(sandbox.0.join("app"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", text(&out));
            String::from_utf8(out.stdout).unwrap()
        };
        let symbols = inspect("nm", "-n");
        let lines = inspect("dwarfdump", "--debug-line");
        let files: Vec<_> = lines
            .lines()
            .filter_map(|line| line.trim().strip_prefix("name: "))
            .collect();
        for (symbol, line, source) in [(helper, "5", file), ("_main", "3", "main.word")] {
            let address = symbols
                .lines()
                .find(|row| row.split_whitespace().last() == Some(symbol))
                .unwrap()
                .split_whitespace()
                .next()
                .unwrap();
            let pc = format!("0x{address}");
            let row = lines
                .lines()
                .find(|row| row.starts_with(&pc) && !row.contains("end_sequence"))
                .unwrap_or_else(|| panic!("{symbol} at {pc} missing from {lines}"));
            let fields: Vec<_> = row.split_whitespace().collect();
            assert_eq!(fields[1], line);
            let index: usize = fields[3].parse().unwrap();
            assert!(
                files[index - 1].trim_matches('"').ends_with(source),
                "{lines}"
            );
        }
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn inlined_rows_switch_back_to_the_callers_file_even_on_the_same_line_number() {
    let sandbox = Sandbox::new();
    let caller = "import \"math.word\";\nfn main() -> i64 eff { os, io } {\n    let n = os.argc()\n    let x = bump(n)\n    io.println(x)\n    ret 0\n}\n";
    sandbox.write("math.word", "\n\npub fn bump(n: i64) -> i64 {\n    let t = wrapping_mul(n, 37)\n    ret wrapping_add(t, 4)\n}\n");
    for (source, call, after) in [
        (caller.to_string(), "4", "5"),
        (caller.replace("    let x", "\n    let x"), "5", "6"),
    ] {
        sandbox.write("app.word", &source);
        for target in ["--target=macos-arm64", "--target=linux-x64"] {
            let build = sandbox.run(&[
                "build",
                "-g",
                "--release",
                target,
                "app.word",
                "--no-cache",
                "-o",
                "app",
            ]);
            expect(&build, 0, "BUILT");
            let dump = Command::new("dwarfdump")
                .arg("--debug-line")
                .arg(sandbox.0.join("app"))
                .output()
                .unwrap();
            assert!(dump.status.success(), "{}", text(&dump));
            let lines = String::from_utf8(dump.stdout).unwrap();
            let files: Vec<_> = lines
                .lines()
                .filter_map(|line| {
                    let name = line.trim().strip_prefix("name: ")?;
                    Path::new(name.trim_matches('"')).file_name()?.to_str()
                })
                .collect();
            let rows: Vec<_> = lines
                .lines()
                .filter(|line| line.starts_with("0x") && !line.contains("end_sequence"))
                .map(|row| {
                    let fields: Vec<_> = row.split_whitespace().collect();
                    let index = fields[3].parse::<usize>().unwrap();
                    (files[index - 1], fields[1])
                })
                .collect();
            assert!(
                rows.windows(5).any(|group| group
                    == [
                        ("app.word", "3"),
                        ("math.word", "4"),
                        ("math.word", "5"),
                        ("app.word", call),
                        ("app.word", after),
                    ]),
                "{target} {lines}"
            );
        }
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn debug_rows_follow_statements_within_one_function() {
    let sandbox = Sandbox::new();
    let src = "fn main() -> i64\n  eff { io, os }\n{\n  let x = os.argc()\n  let y = wrapping_add(x, 7)\n  io.println(y)\n  let z = wrapping_mul(y, 3)\n  io.println(z)\n  ret z\n}\n";
    sandbox.write("rows.word", src);
    for target in ["linux-x64", "macos-arm64"] {
        if target == "macos-arm64" && !cfg!(target_os = "macos") {
            continue;
        }
        for release in [false, true] {
            let target_flag = format!("--target={target}");
            let mut args = vec![
                "build",
                "rows.word",
                &target_flag,
                "--no-cache",
                "-o",
                "app",
            ];
            if release {
                args.push("--release");
            }
            let build = |args: &[&str]| {
                expect(&sandbox.run(args), 0, "BUILT");
                fs::read(sandbox.0.join("app")).unwrap()
            };
            let plain = build(&args);
            for name in ["debug_line", "debug_info", "debug_abbrev"] {
                assert!(!plain.windows(name.len()).any(|w| w == name.as_bytes()));
            }
            args.push("--debug");
            let debug = build(&args);
            assert!(debug.windows(10).any(|w| w == b"debug_line"));
            let (tool, flag) = if cfg!(target_os = "macos") {
                ("dwarfdump", "--debug-line")
            } else {
                ("readelf", "--debug-dump=decodedline")
            };
            let dump = Command::new(tool)
                .arg(flag)
                .arg(sandbox.0.join("app"))
                .output()
                .unwrap();
            assert!(dump.status.success(), "{}", text(&dump));
            let output = text(&dump);
            let rows: Vec<_> = output
                .lines()
                .filter_map(|row| {
                    let mut columns = row.split_whitespace();
                    let first = columns.next()?;
                    let line = columns.next()?.parse::<u32>().ok()?;
                    let pc = if first.starts_with("0x") && !row.contains("end_sequence") {
                        first
                    } else if first.ends_with("rows.word") {
                        columns.next()?
                    } else {
                        return None;
                    };
                    Some((
                        u64::from_str_radix(pc.trim_start_matches("0x"), 16).unwrap(),
                        line,
                    ))
                })
                .collect();
            assert_eq!(
                rows.iter().map(|r| r.1).collect::<Vec<_>>(),
                [1, 4, 5, 6, 7, 8, 9],
                "{output}"
            );
            assert!(rows.windows(2).all(|w| w[0].0 < w[1].0), "{output}");
            args.pop();
            assert_eq!(plain, build(&args));
        }
    }
}
