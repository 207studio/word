#[path = "support/formatted.rs"]
mod formatted;

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use word_ast::{edits_json, Applicability, ByteRange, EditCandidate, SourceSnapshot};
use word_hash::sha256_hex;

const PARSE: &str = include_str!("../../../bench/word3/dx/repair.word.in");
const PROOF: &str = include_str!("../../../bench/word3/dx/proof.word.fixture");
const RANGE: &str = include_str!("../../../bench/word3/dx/range.word.fixture");

struct Case(PathBuf);

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Case {
    fn new(bytes: impl AsRef<[u8]>) -> Self {
        static INDEX: AtomicUsize = AtomicUsize::new(0);
        let index = INDEX.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("word-fix-{}-{index}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("fix.word"), bytes).unwrap();
        Self(dir)
    }

    fn source(&self) -> Vec<u8> {
        fs::read(self.0.join("fix.word")).unwrap()
    }

    fn agent(&self, args: &[&str], exit: i32) -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_wordc"))
            .current_dir(&self.0)
            .env_remove("WORD_STD")
            .args(args)
            .arg("--format=agent")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
        let json = String::from_utf8(output.stdout).unwrap();
        assert_eq!(json.lines().count(), 1, "{json}");
        assert!(
            json.starts_with('{') && json.trim_end().ends_with('}'),
            "{json}"
        );
        json
    }

    fn unchanged(&self, args: &[&str], exit: i32) -> String {
        let before = self.source();
        let path = self.0.join("fix.word");
        let metadata = fs::metadata(&path).unwrap();
        let json = self.agent(args, exit);
        assert_eq!(self.source(), before, "{args:?}");
        let after = fs::metadata(path).unwrap();
        assert_eq!(metadata.modified().unwrap(), after.modified().unwrap());
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            assert_eq!(metadata.ino(), after.ino());
        }
        json
    }

    fn plan(&self, code: &str, applicability: &str) {
        let json = self.unchanged(&["fix", "fix.word", "--check"], 1);
        for value in [
            "word.diagnostic.v3",
            code,
            applicability,
            &sha256_hex(&self.source()),
        ] {
            assert!(json.contains(&format!("\"{value}\"")), "{json}");
        }
    }

    #[cfg(any(unix, windows))]
    fn apply(&self, expected: &str) {
        self.agent(&["fix", "fix.word"], 0);
        assert_eq!(
            self.source(),
            formatted::expected(&self.0, expected).as_bytes()
        );
        self.unchanged(&["verify", "fix.word", "--no-cache"], 0);
        self.unchanged(&["fix", "fix.word"], 0);
        self.unchanged(&["fix", "fix.word", "--check"], 0);
    }
}

#[cfg(not(any(unix, windows)))]
#[test]
fn unsupported_replacement_returns_plans_only() {
    for (text, code) in [(PARSE, "E_PARSE"), (PROOF, "E_LOOP_NON_TOTAL")] {
        let case = Case::new(text);
        case.plan(code, "certain");
        let plan = case.unchanged(&["fix", "fix.word"], 1);
        assert!(plan.contains("certain"), "{plan}");
    }
}

#[cfg(any(unix, windows))]
#[test]
fn delimiter_digest_mode_and_idempotence() {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    assert_eq!(PARSE.len(), 25);
    assert_eq!(
        sha256_hex(PARSE.as_bytes()),
        "bc13ca733eca284d685b0d45dc74c0a403056c402199097ad209a28f2a6b4993"
    );
    let case = Case::new(PARSE);
    #[cfg(unix)]
    fs::set_permissions(case.0.join("fix.word"), fs::Permissions::from_mode(0o640)).unwrap();
    case.plan("E_PARSE", "certain");
    case.apply("fn f() -> i64 { ret (1) }\n");
    assert_eq!(
        sha256_hex(&case.source()),
        "301cf23a0183e14c3cb29045cce0c186083847f98043c9720a811e179371b1dd"
    );
    #[cfg(unix)]
    assert_eq!(
        fs::metadata(case.0.join("fix.word"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o640
    );
}

#[cfg(any(unix, windows))]
#[test]
fn proof_only_variant_replays() {
    let case = Case::new(PROOF);
    case.plan("E_LOOP_NON_TOTAL", "certain");
    case.apply("fn f() { let i = 5; while !(i <= 0) dec i { i = i - 1 } }\n");
}

#[test]
fn range_requires_a_manual_choice() {
    let case = Case::new(RANGE);
    case.plan("E_RANGE_WRITE", "suggested");
    case.unchanged(&["fix", "fix.word"], 1);
    case.unchanged(&["verify", "fix.word", "--no-cache"], 1);
}

#[cfg(any(unix, windows))]
#[test]
fn formats_unicode_crlf_and_eof_after_repair() {
    let prefix = "\u{feff}fn f() -> i64 {\r\n\tlet s = \"한글e\u{301}🦀\"; ret (1";
    let case = Case::new(format!("{prefix} }}\r\n"));
    case.plan("E_PARSE", "certain");
    case.apply(&format!("{prefix}) }}\r\n"));
    let eof = Case::new("fn f() -> i64 { ret 1");
    eof.plan("E_PARSE", "certain");
    eof.apply("fn f() -> i64 { ret 1}");
}

#[test]
fn empty_replacement_at_scalar_boundaries() {
    let text = "\u{feff}한\r\n\te\u{301}🦀";
    let snapshot = SourceSnapshot::new(0, text);
    let hash = sha256_hex(text.as_bytes());
    let start = text.find('🦀').unwrap();
    let candidate = |start| {
        EditCandidate::new(
            &snapshot,
            "a\u{1f}\t\n.word",
            &hash,
            ByteRange {
                file_id: 0,
                start,
                end: text.len(),
            },
            "",
            Applicability::Suggested,
        )
    };
    assert!(candidate(start + 1).is_none());
    let edit = candidate(start).unwrap();
    assert_eq!(
        (edit.start_line, edit.start_col, edit.end_line, edit.end_col),
        (2, 4, 2, 5)
    );
    let mut applied = text.to_owned();
    applied.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
    assert_eq!(applied, "\u{feff}한\r\n\te\u{301}");
    let json = edits_json(&[edit]);
    assert!(json.contains(r#"a\u001f\t\n.word"#), "{json}");
    assert!(json.contains(r#""replacement":"""#), "{json}");
}

#[cfg(any(unix, windows))]
#[test]
fn reopens_relative_imports_without_rewriting_dependencies() {
    let helper = "fn helper() -> i64 { ret 1 }\n";
    let case = Case::new("import \"helper.word\"\nfn f() -> i64 { let x = helper(); ret (x }\n");
    let path = case.0.join("helper.word");
    fs::write(&path, helper).unwrap();
    case.apply("import \"helper.word\"\nfn f() -> i64 { let x = helper(); ret (x) }\n");
    assert_eq!(fs::read_to_string(&path).unwrap(), helper);
    let broken = "fn helper() -> i64 { ret (1 }\n";
    fs::write(&path, broken).unwrap();
    case.unchanged(&["fix", "fix.word"], 1);
    assert_eq!(fs::read_to_string(path).unwrap(), broken);
}

#[cfg(any(unix, windows))]
#[test]
fn explicit_std_and_target_survive_overlay() {
    let sdk = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let flag = format!("--std={}", sdk.display());
    let target = "--target=macos-arm64";
    let source = "use std_core::*;\nfn main() -> i64 { let x = min_i64(2, 3); ret (x }\n";
    let case = Case::new(source);
    case.agent(&["fix", "fix.word", &flag, target], 0);
    assert_eq!(
        case.source(),
        formatted::expected(&case.0, &source.replace("(x }", "(x) }")).as_bytes()
    );
    let proof = case.unchanged(&["verify", "fix.word", &flag, target, "--no-cache"], 0);
    assert!(proof.contains("macos-arm64"), "{proof}");
}

#[test]
fn failed_proof_rolls_back_syntax_and_preserves_tests() {
    let source = "fn test_choice() -> i64 ens ret == 0 { ret (1 }\n";
    let case = Case::new(source);
    case.plan("E_PARSE", "certain");
    case.unchanged(&["fix", "fix.word"], 1);
    let parsed = Case::new(source.replace("(1", "(1)"));
    let error = parsed.unchanged(&["verify", "fix.word", "--no-cache"], 1);
    assert!(error.contains("E_POSTCOND_FAIL"), "{error}");
    parsed.unchanged(&["fix", "fix.word"], 1);
}

#[cfg(any(unix, windows))]
#[test]
fn concurrent_writer_blocks_replacement_until_unlock() {
    let case = Case::new(PARSE);
    let writer = fs::File::options()
        .read(true)
        .write(true)
        .open(case.0.join("fix.word"))
        .unwrap();
    writer.try_lock().unwrap();
    case.agent(&["fix", "fix.word"], 4);
    drop(writer);
    assert_eq!(case.source(), PARSE.as_bytes());
    case.apply("fn f() -> i64 { ret (1) }\n");
}

#[test]
fn refuses_links_traversal_and_invalid_bytes() {
    let case = Case::new(PARSE);
    fs::create_dir(case.0.join("sub")).unwrap();
    case.unchanged(&["fix", "sub/../fix.word"], 2);
    #[cfg(unix)]
    {
        let file = case.0.join("fix.word");
        let link = case.0.join("soft.word");
        std::os::unix::fs::symlink(&file, &link).unwrap();
        case.unchanged(&["fix", "soft.word"], 2);
        assert_eq!(fs::read_link(link).unwrap(), file);
    }
    #[cfg(any(unix, windows))]
    {
        let file = case.0.join("fix.word");
        let hard = case.0.join("hard.word");
        fs::hard_link(&file, &hard).unwrap();
        case.unchanged(&["fix", "fix.word"], 2);
        assert_eq!(fs::read(hard).unwrap(), PARSE.as_bytes());
    }
    Case::new(b"fn f() {\xff}").unchanged(&["fix", "fix.word"], 2);
    case.unchanged(&["fix", "missing.word"], 4);
}

#[cfg(any(unix, windows))]
#[test]
fn repair_needs_no_cache_or_temporary_workspace() {
    let case = Case::new(PARSE);
    let cache = case.0.join(".wordcache");
    fs::write(&cache, b"do not replace").unwrap();
    for (check, expected) in [(true, 1), (false, 0), (false, 0)] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_wordc"));
        command
            .current_dir(&case.0)
            .env_remove("WORD_STD")
            .env("TMPDIR", case.0.join("missing"))
            .args(["fix", "fix.word", "--format=agent"]);
        if check {
            command.arg("--check");
        }
        let output = command.output().unwrap();
        assert_eq!(output.status.code(), Some(expected), "{output:?}");
        assert_eq!(fs::read(&cache).unwrap(), b"do not replace");
        assert_eq!(fs::read_dir(&case.0).unwrap().count(), 2);
    }
    assert_eq!(case.source(), b"fn f() -> i64 { ret (1) }\n");
}

#[cfg(any(unix, windows))]
#[test]
fn proof_batch_is_bounded_and_preserves_unrelated_diagnostics() {
    let batch = |count| {
        (0..count)
            .map(|i| PROOF.replace("f()", &format!("f{i}()")))
            .collect::<String>()
    };
    let eight = batch(8);
    Case::new(&eight).apply(&eight.replace(" { i =", " dec i { i ="));
    Case::new(batch(9)).unchanged(&["fix", "fix.word"], 1);
    let range = RANGE.replace("f()", "g()");
    let mixed = Case::new(format!("{eight}{range}"));
    mixed.unchanged(&["fix", "fix.word", "--check"], 1);
    let report = mixed.agent(&["fix", "fix.word"], 1);
    assert!(
        report.contains("partial") && report.contains("E_RANGE_WRITE"),
        "{report}"
    );
    assert!(!report.contains("E_LOOP_NON_TOTAL"), "{report}");
    let fixed = eight.replace(" { i =", " dec i { i =");
    assert_eq!(mixed.source(), format!("{fixed}{range}").as_bytes());
    mixed.unchanged(&["fix", "fix.word"], 1);
}

#[cfg(any(unix, windows))]
#[test]
fn package_rechecks_callers_and_preserves_budget() {
    let case = Case::new("pub fn f() -> i64 ens ret == 1 { ret (1 }\n");
    let manifest =
        "[package]\nname = \"lib\"\nkind = \"lib\"\nentry = \"fix.word\"\nallowed_effects = []\n";
    fs::write(case.0.join("Word.toml"), manifest).unwrap();
    let input = case.source();
    case.agent(&["fix", "fix.word"], 0);
    let fixed = case.source();
    assert_eq!(fixed, b"pub fn f() -> i64 ens ret == 1 { ret (1) }\n");
    fs::create_dir(case.0.join("src")).unwrap();
    fs::write(
        case.0.join("Word.toml"),
        manifest.replace("entry = \"fix.word\"\n", ""),
    )
    .unwrap();
    let entry = case.0.join("src/lib.word");
    fs::write(&entry, &input).unwrap();
    let caller = case.0.join("src/client.word");
    fs::write(&caller, "fn client() -> i64 ens ret == 2 { ret f() }").unwrap();
    case.agent(&["fix", "src/lib.word"], 1);
    assert_eq!(fs::read(&entry).unwrap(), input);
    fs::write(&caller, "fn client() -> i64 ens ret == 1 { ret f() }").unwrap();
    case.agent(&["fix", "src/lib.word"], 0);
    assert_eq!(fs::read(&entry).unwrap(), fixed);
    fs::write(
        &entry,
        b"pub fn f() -> i64 eff { io } { io.println(1); ret (1 }\n",
    )
    .unwrap();
    let before = fs::read(&entry).unwrap();
    case.agent(&["fix", "src/lib.word"], 3);
    assert_eq!(fs::read(&entry).unwrap(), before);
}

#[test]
fn workspace_and_fix_select_the_same_default_target_as_verify() {
    let case = Case::new("pub fn f() -> i64 { ret 1; }\n");
    let report = case.agent(&["verify", "fix.word", "--no-cache"], 0);
    let host = report
        .split_once(r#""target": ""#)
        .unwrap()
        .1
        .split('"')
        .next()
        .unwrap();
    fs::write(
        case.0.join("Word.toml"),
        format!("[package]\nname = \"lib\"\nkind = \"lib\"\nentry = \"fix.word\"\ntargets = [\"{host}\"]\n"),
    )
    .unwrap();
    let ws = case.agent(&["ws", "verify", ".", "--no-cache"], 0);
    assert!(ws.contains(&format!(r#""target": "{host}""#)), "{ws}");
    case.unchanged(&["fix", "fix.word", "--check"], 0);
    case.agent(&["ws", "verify", ".", "--target=wasm32", "--no-cache"], 2);
    case.unchanged(&["fix", "fix.word", "--check", "--target=wasm32"], 2);
}

#[test]
fn ambiguous_call_and_target_mismatch_are_not_applied() {
    let case = Case::new("fn g() eff { io } { io.println(1) } fn f() eff { io } { ret (g() }");
    let refusal = case.unchanged(&["fix", "fix.word"], 1);
    assert!(refusal.contains("\"edits\": []"), "{refusal}");
    let source = "fn f() -> i64 eff { hw } { let t = hw.rdtsc(); ret (1 }";
    let target = Case::new(source);
    target.unchanged(&["fix", "fix.word", "--target=macos-arm64"], 1);
    let repaired = Case::new(source.replace("(1", "(1)"));
    let refused = repaired.unchanged(
        &["verify", "fix.word", "--target=macos-arm64", "--no-cache"],
        1,
    );
    assert!(refused.contains("E_TARGET_UNSUPPORTED"), "{refused}");
}

#[cfg(any(unix, windows))]
#[test]
fn replay_preserves_existing_generic_warning() {
    let text = format!("struct Unused<T> {{ v: T }}\n{PROOF}");
    let case = Case::new(&text);
    let plan = case.unchanged(&["fix", "fix.word", "--check"], 1);
    assert!(plan.contains("unverified_generic"), "{plan}");
    case.apply(&text.replace(" { i =", " dec i { i ="));
}

#[cfg(unix)]
#[test]
fn virtual_std_parse_error_never_names_a_spooled_edit() {
    use std::io::Write;
    use std::process::Stdio;
    let sdk = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../std/word-std")
        .canonicalize()
        .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_wordc"))
        .args(["verify", "/dev/stdin", "--no-cache", "--format=agent"])
        .arg(format!("--std={}", sdk.display()))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(format!("use std_core::*;\n{PARSE}").as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let json = String::from_utf8(out.stdout).unwrap();
    assert!(
        json.contains("E_PARSE_ERROR") && json.contains("/dev/stdin"),
        "{json}"
    );
    assert!(
        json.contains("\"edits\": []") && !json.contains("main.word"),
        "{json}"
    );
}

#[test]
fn workspace_ids_disambiguate_same_named_sources() {
    let project = Case::new("");
    let outside = Case::new("");
    fs::write(
        project.0.join("Word.toml"),
        "[workspace]\nmembers = [\"a\", \"b\"]\n",
    )
    .unwrap();
    for name in ["a", "b"] {
        let dir = project.0.join(name);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Word.toml"),
            format!("[package]\nname = \"{name}\"\nkind = \"lib\"\n"),
        )
        .unwrap();
        fs::write(dir.join("src/lib.word"), RANGE).unwrap();
    }
    let report = outside.agent(
        &[
            "ws",
            "verify",
            project.0.to_str().unwrap(),
            "--jobs=1",
            "--no-cache",
        ],
        1,
    );
    let paths = report.replace("\\\\", "/");
    for name in ["a", "b"] {
        assert!(
            paths.matches(&format!("{name}/src/lib.word")).count() >= 2,
            "{paths}"
        );
    }
}
