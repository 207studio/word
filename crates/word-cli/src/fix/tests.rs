use super::*;
use crate::{link::TempDir, source};
use std::fs;
use word_ast::{Applicability, ByteRange, EditCandidate, SourceSnapshot};
use word_hash::sha256_hex;

const ORIGINAL: &str = "fn f() -> i64 { ret (1 }\n";
const REPAIRED: &str = "fn f() -> i64 { ret (1) }\n";

fn problem(text: &str, pos: usize, replacement: &str) -> replay::Problem {
    let edit = EditCandidate::new(
        &SourceSnapshot::new(0, text),
        "fix.word",
        &sha256_hex(text.as_bytes()),
        ByteRange {
            file_id: 0,
            start: pos,
            end: pos,
        },
        replacement,
        Applicability::Certain,
    )
    .unwrap();
    replay::Problem {
        code: "E_PARSE".into(),
        function: "f".into(),
        file: "fix.word".into(),
        line: 1,
        col: 24,
        message: String::new(),
        edits: vec![edit],
        json: String::new(),
    }
}

fn propose(text: &str, problems: &[replay::Problem]) -> Option<String> {
    History::new(text)
        .apply(text, problems, |file| file == "fix.word")
        .map(|proposal| proposal.text)
}

#[test]
fn accepts_invariants_at_for_loop_body_only() {
    let text = "fn f() { for i in 0..10 { io.println(i); } }";
    for (brace, accepted) in [("{ for", false), ("{ io", true)] {
        let mut p = problem(text, text.find(brace).unwrap(), "inv i <= 10 ");
        p.code = "E_BOUNDS_UNPROVEN".into();
        assert_eq!(
            propose(text, &[p]),
            accepted.then(|| text.replace("{ io", "inv i <= 10 { io"))
        );
    }
}

#[test]
fn stale_hash() {
    let candidate = problem(ORIGINAL, 22, ")");
    assert_eq!(
        propose(ORIGINAL, std::slice::from_ref(&candidate)).as_deref(),
        Some(REPAIRED)
    );
    assert_eq!(propose(&ORIGINAL.replace('1', "2"), &[candidate]), None);
    let mut stale = problem(ORIGINAL, 22, ")");
    stale.edits[0].start_col += 1;
    assert_eq!(propose(ORIGINAL, &[stale]), None);
}

#[test]
fn overlapping_groups() {
    let mut first = problem(ORIGINAL, 22, ")");
    let second = problem(ORIGINAL, 22, ")");
    first.edits.push(second.edits[0].clone());
    assert_eq!(propose(ORIGINAL, std::slice::from_ref(&first)), None);
    first.edits[1].group = 1;
    assert_eq!(propose(ORIGINAL, std::slice::from_ref(&first)), None);
    first.edits[1].group = 0;
    first.edits[1].applicability = Applicability::Suggested;
    assert_eq!(propose(ORIGINAL, std::slice::from_ref(&first)), None);
    first.edits.pop();
    assert_eq!(propose(ORIGINAL, &[first, second]), None);
}

#[test]
fn unicode_boundary() {
    let text = "// 🦀\r\n";
    let mut p = problem(text, 3, ")");
    p.edits[0].start_byte += 1;
    p.edits[0].end_byte += 1;
    assert_eq!(propose(text, &[p]), None);
}

#[test]
fn cyclic_proposals() {
    let mut history = History::new(ORIGINAL);
    assert!(history.visit(REPAIRED));
    assert!(!history.visit(ORIGINAL));
    assert!(!history.visit(REPAIRED));
}

#[test]
fn weakening() {
    for added in [
        "",
        "req false",
        "lemma fn axiom() req false ens false {}",
        "ghost let witness: bool = false;",
        "assert(false);",
        "diverge",
        "raw_mem",
        "ffi",
        "rt.trap()",
        ") //",
        ") ret 0",
        "dec i req false ",
    ] {
        assert_eq!(propose(ORIGINAL, &[problem(ORIGINAL, 22, added)]), None);
    }
    let mut suggested = problem(ORIGINAL, 22, ")");
    suggested.edits[0].applicability = Applicability::Suggested;
    assert_eq!(propose(ORIGINAL, &[suggested]), None);
    let mut mismatched = problem(ORIGINAL, 22, ")");
    mismatched.edits[0].file = "../fix.word".into();
    assert_eq!(propose(ORIGINAL, &[mismatched]), None);
}

#[test]
fn malformed_proofs_require_explicit_repair() {
    for text in [
        "lemma fn f() ens (false {}",
        "fn f() req (false {}",
        "fn f() ens forall i in 0..1 => (false {}",
        "fn f() { ghost let x: bool = (false; }",
        "fn f() { assert(false; }",
    ] {
        let at = text.find("false").unwrap() + "false".len();
        assert_eq!(propose(text, &[problem(text, at, ")")]), None);
    }
    let runtime = "lemma fn f() {} fn g() { let x = (1; }";
    let at = runtime.find('1').unwrap() + 1;
    assert_eq!(
        propose(runtime, &[problem(runtime, at, ")")]),
        Some(runtime.replace("(1", "(1)"))
    );
}

fn staged_failure(fault: impl FnOnce(&Path) -> io::Result<()>) -> io::Error {
    let dir = TempDir::create().unwrap();
    let file = dir.path.join("fix.word");
    fs::write(&file, ORIGINAL).unwrap();
    let tmp = dir.path.join("fix.word.fix.tmp");
    let err = source::replace(
        &file,
        REPAIRED,
        fs::metadata(&file).unwrap().permissions(),
        ".fix.tmp",
        || {
            assert_eq!(fs::read_to_string(&tmp)?, REPAIRED);
            fault(&tmp)
        },
    )
    .unwrap_err();
    assert_eq!(fs::read_to_string(&file).unwrap(), ORIGINAL);
    assert!(!tmp.exists());
    err
}

#[test]
fn interrupted_write() {
    let error = staged_failure(|_| Err(io::ErrorKind::Interrupted.into()));
    assert_eq!(error.kind(), io::ErrorKind::Interrupted);
}

#[test]
fn failed_rename() {
    let dir = TempDir::create().unwrap();
    let file = dir.path.join("original.word");
    fs::write(&file, ORIGINAL).unwrap();
    let original = fs::metadata(&file).unwrap();
    let result = source::replace_with(
        &file,
        REPAIRED,
        original.permissions(),
        ".fix.tmp",
        || Ok(()),
        |staged, target| {
            assert_eq!(target, file);
            assert_eq!(fs::read_to_string(staged)?, REPAIRED);
            Err(io::ErrorKind::PermissionDenied.into())
        },
    );
    assert_eq!(result.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(fs::read_to_string(&file).unwrap(), ORIGINAL);
    let after = fs::metadata(&file).unwrap();
    assert_eq!(after.permissions(), original.permissions());
    assert_eq!(after.modified().unwrap(), original.modified().unwrap());
    assert_eq!(fs::read_dir(dir.path.as_path()).unwrap().count(), 1);
}

#[test]
fn changed_stage() {
    let error = staged_failure(|tmp| fs::write(tmp, ORIGINAL));
    assert_eq!(error.kind(), io::ErrorKind::Other);
}

fn changed_input(dependency: bool) {
    let dir = TempDir::create().unwrap();
    let entry = dir.path.join("fix.word");
    let helper = dir.path.join("helper.word");
    let text = format!("import \"helper.word\"\n{ORIGINAL}");
    fs::write(&entry, &text).unwrap();
    fs::write(&helper, "fn h() {}").unwrap();
    let args = [entry.display().to_string()];
    let opts = options(&args).unwrap();
    let snapshot = Snapshot::read(&opts.req).unwrap();
    let changed = if dependency { &helper } else { &entry };
    fs::write(changed, "fn concurrent() {}").unwrap();
    assert!(snapshot.publish(&opts.req, REPAIRED).is_err());
    assert_eq!(fs::read_to_string(changed).unwrap(), "fn concurrent() {}");
    if dependency {
        assert_eq!(fs::read_to_string(&entry).unwrap(), text);
    }
    assert_eq!(fs::read_dir(&dir.path).unwrap().count(), 2);
}

#[test]
fn concurrent_edit() {
    changed_input(false);
}

#[test]
fn changed_dependency() {
    changed_input(true);
}

#[test]
fn missing_caller_invalidates_the_replay() {
    let dir = TempDir::create().unwrap();
    let src = dir.path.join("src");
    fs::create_dir_all(src.join("callers")).unwrap();
    fs::write(
        dir.path.join("Word.toml"),
        "[package]\nname = \"demo\"\nkind = \"lib\"\n",
    )
    .unwrap();
    fs::write(
        src.join("callers/client.word"),
        "fn bad() -> i64 ens ret == 2 { ret f() }",
    )
    .unwrap();
    let entry = src.join("lib.word");
    fs::write(&entry, ORIGINAL).unwrap();
    let args = [entry.display().to_string()];
    let req = options(&args).unwrap().req;
    let snapshot = Snapshot::read(&req).unwrap();
    fs::rename(src.join("callers"), src.join(".hidden")).unwrap();
    let replay = replay::verify(&req, &snapshot, REPAIRED, None, None);
    fs::rename(src.join(".hidden"), src.join("callers")).unwrap();
    assert!(replay.is_err());
    assert_eq!(fs::read_to_string(entry).unwrap(), ORIGINAL);
}

#[test]
fn strict_reduction_rejects_new_and_persistent_failures() {
    let mut old = Review::default();
    let mut unresolved = problem(ORIGINAL, 22, ")");
    unresolved.code = "E_RANGE_WRITE".into();
    unresolved.edits.clear();
    old.problems = vec![problem(ORIGINAL, 22, ")"), unresolved];
    let mut next = Review::default();
    next.problems.push(problem(ORIGINAL, 22, ")"));
    assert!(!next.reduces(&old, &[]));
    next.problems[0].code = "E_POSTCOND_FAIL".into();
    assert!(!next.reduces(&old, &[]));
    next.problems[0].code = "E_RANGE_WRITE".into();
    next.problems[0].edits.clear();
    assert!(next.reduces(&old, &[]));
    assert!(!old.reduces(&old, &[]));
}

#[test]
fn all_or_nothing_at_eight_candidates() {
    let body = "fn f() { let i = 5; while !(i <= 0) { i = i - 1 } }\n";
    for n in [8, 9] {
        let input = body.repeat(n);
        let problems: Vec<_> = (0..n)
            .map(|i| {
                let mut p = problem(&input, body.len() * i + 36, "dec i ");
                p.code = "E_LOOP_NON_TOTAL".into();
                p.line = i + 1;
                p.col = 21;
                p
            })
            .collect();
        let output = propose(&input, &problems);
        assert_eq!(
            output,
            (n == 8).then(|| input.replace("{ i =", "dec i { i ="))
        );
    }
}

#[test]
fn policy_change_invalidates_plan() {
    let dir = TempDir::create().unwrap();
    let manifest = dir.path.join("Word.toml");
    let entry = dir.path.join("src/lib.word");
    fs::create_dir(dir.path.join("src")).unwrap();
    let package = "[package]\nname = \"demo\"\nkind = \"lib\"\n";
    fs::write(&manifest, package).unwrap();
    fs::write(&entry, ORIGINAL).unwrap();
    let args = [entry.display().to_string()];
    let opts = options(&args).unwrap();
    let snapshot = Snapshot::read(&opts.req).unwrap();
    fs::write(&manifest, format!("{package}allowed_effects = []\n")).unwrap();
    assert!(snapshot.publish(&opts.req, REPAIRED).is_err());
    assert_eq!(fs::read_to_string(entry).unwrap(), ORIGINAL);
}

#[test]
fn spec_lock_flag_is_unique_and_keeps_other_arguments() {
    let args = |words: &str| {
        words
            .split_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let expected = args("--check f.word --format agent");
    for words in [
        "--check --spec-lock before.word f.word --format agent",
        "--check f.word --format agent --spec-lock=before.word",
    ] {
        let (rest, lock) = spec_lock::take_spec_lock_flag(&args(words)).unwrap();
        assert_eq!(rest, expected);
        assert_eq!(lock.as_deref(), Some(Path::new("before.word")));
    }
    assert_eq!(
        spec_lock::take_spec_lock_flag(&expected),
        Ok((expected, None))
    );
    for words in [
        "--spec-lock",
        "--spec-lock=",
        "--spec-lock --check",
        "--spec-lock=a --spec-lock b",
    ] {
        assert!(spec_lock::take_spec_lock_flag(&args(words)).is_err());
    }
}

#[test]
fn spec_lock_matches_nested_loops_in_order_and_compares_each_clause() {
    let baseline = "fn f(x:i64) -> i64 req x>=0 req x<10 ens ret>=0 ens ret<10 {
        if true { while x<0 inv x>=0 inv x<10 dec x { while x<0 inv x==0 dec x {} } }
        while x<0 inv x<1 {} ret x }";
    let compare = |candidate: &str| {
        spec_lock::check_spec_lock_sources(baseline, candidate, "test.word").unwrap()
    };
    for ok in [
        baseline
            .replace("req x>=0 ", "")
            .replace("inv x>=0 inv x<10", "inv x < 10 inv x >= 0 inv true"),
        baseline.replace("inv x==0", "inv true"),
        baseline.replace("inv x>=0", ""),
    ] {
        assert!(compare(&ok).is_empty(), "{ok}");
    }
    for changed in [
        baseline.replace("inv x==0 dec x", "inv x==0"),
        baseline.replace("inv x>=0 inv x<10 dec x", "inv x>=0 inv x<10"),
        baseline.replace("ens ret>=0", "ens true"),
        baseline.replace("req x<10", "req x<9"),
    ] {
        let ds = compare(&changed);
        assert!(!ds.is_empty(), "{changed}");
        assert!(ds
            .iter()
            .all(|d| d.code == "E_SPEC_WEAKENED" && d.file == "test.word" && d.function == "f"));
    }
}

#[test]
fn spec_lock_distinguishes_literals_from_trust_sites() {
    let base = "fn f() { rt.trap() } fn g() {}";
    let check = |src: &str| spec_lock::check_spec_lock_sources(base, src, "c.word").unwrap();
    assert!(check(r#"fn g() { let s = "rt.trap()"; } fn f() { rt.trap() }"#).is_empty());
    let moved = check("fn f() {} fn g() { rt.trap() }");
    assert_eq!(moved.len(), 2);
    assert!(moved.iter().any(|d| d.function == "f"));
    assert!(moved.iter().any(|d| d.function == "g"));
    let extra = check("fn f() { rt.trap(); rt.trap() } fn g() {}");
    assert!(!extra.is_empty());
    assert!(extra
        .iter()
        .all(|d| d.code == "E_SPEC_WEAKENED" && d.function == "f"));
}

#[test]
fn effect_edits_are_restricted_by_code_and_capability() {
    let text = "fn f() { io.println(1) }";
    for effect in [
        "raw_mem",
        "ffi",
        "diverge",
        "rt.trap",
        "trusted_model",
        "clock",
        "io, ffi",
        "io } req false eff { io",
    ] {
        let mut p = problem(text, 7, &format!("eff {{ {effect} }} "));
        p.code = "E_EFFECT_DENIED".into();
        assert_eq!(propose(text, &[p]), None);
    }
    assert_eq!(propose(text, &[problem(text, 7, "eff { io } ")]), None);
}

#[test]
fn replay_accepts_only_the_diagnosed_effect_on_its_owner() {
    let dir = TempDir::create().unwrap();
    let path = dir.path.join("fix.word");
    let src = "fn f() { io.println(1) } fn g() {}";
    fs::write(&path, src).unwrap();
    let args = [path.display().to_string()];
    let opts = options(&args).unwrap();
    let snapshot = Snapshot::read(&opts.req).unwrap();
    let review = |text: &str| review_text(&opts, &snapshot, text, None, Some(src)).unwrap();
    let old = review(src);
    let repaired = src.replace("f() {", "f() eff { io } {");
    assert!(
        replay::verify(&opts.req, &snapshot, &repaired, None, Some(src))
            .unwrap()
            .weakened()
    );
    assert!(review(&repaired).reduces(&old, &[]));
    for change in [
        repaired.replace("{ io }", "{ io, mem }"),
        repaired.replace("g() {}", "g() eff { io } {}"),
    ] {
        let unauthorized = review(&change);
        assert_eq!(unauthorized.exit, 0);
        assert!(!unauthorized.reduces(&old, &[]));
    }
}
