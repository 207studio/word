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
        file: "fix.word".into(),
        line: 1,
        col: 24,
        message: String::new(),
        edits: vec![edit],
        json: String::new(),
    }
}

fn propose(text: &str, problems: &[replay::Problem]) -> Option<String> {
    History::new(text).apply(text, problems, |file| file == "fix.word")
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
    let replay = replay::verify(&req, &snapshot, REPAIRED);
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
    assert!(!next.reduces(&old));
    next.problems[0].code = "E_POSTCOND_FAIL".into();
    assert!(!next.reduces(&old));
    next.problems[0].code = "E_RANGE_WRITE".into();
    next.problems[0].edits.clear();
    assert!(next.reduces(&old));
    assert!(!old.reduces(&old));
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
