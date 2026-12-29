mod support;

use std::fs;
use support::Scratch;

const SPEC: &str = include_str!("../../../docs/AGENT_SPEC.md");
const CHEATSHEET: &str = include_str!("../../../docs/STD_CHEATSHEET.md");

#[test]
fn agent_spec_examples_verify_and_run() {
    let count = SPEC.lines().count();
    assert!(
        (80..=250).contains(&count),
        "AGENT_SPEC.md has {count} lines"
    );

    examples("AGENT_SPEC.md", SPEC, 4);
}

#[test]
fn cheatsheet_examples_verify_and_run() {
    let count = CHEATSHEET.lines().count();
    assert!(count <= 180, "STD_CHEATSHEET.md has {count} lines");
    examples("STD_CHEATSHEET.md", CHEATSHEET, 2);
}

fn examples(name: &str, doc: &str, minimum: usize) {
    let dir = Scratch::new();
    let mut lines = doc.lines().enumerate();
    let mut examples = 0;
    while let Some((index, fence)) = lines.next() {
        if fence.trim() != "```word" {
            continue;
        }
        let start = index + 1;
        let mut source = String::new();
        loop {
            let (_, line) = lines
                .next()
                .unwrap_or_else(|| panic!("{name}:{start} unclosed word fence"));
            if line.trim() == "```" {
                break;
            }
            source.push_str(line);
            source.push('\n');
        }
        examples += 1;
        let file = format!("example_{start}.word");
        fs::write(dir.0.join(&file), &source).unwrap();
        let invoke = |args: &[&str]| {
            let output = dir
                .wordc(args)
                .env_remove("WORD_STD")
                .env("WORD_CACHE_DIR", dir.0.join("cache"))
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{name}:{start} wordc {args:?} failed: {output:?}"
            );
            output
        };
        let verify = invoke(&["verify", &file, "--format=agent"]);
        let json = String::from_utf8(verify.stdout).unwrap();
        assert!(json.contains(r#""ok": true"#), "{name}:{start} {json}");
        invoke(&["run", "--interp", &file]);
        if source.contains("fn test_") {
            invoke(&["test", &file]);
        }
    }
    assert!(
        examples >= minimum,
        "{name} expected at least {minimum} word fences, found {examples}"
    );
}
