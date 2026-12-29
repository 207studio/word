mod support;

use std::fs;
use support::Scratch;

const SPEC: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../docs/AGENT_SPEC.md"
));

#[test]
fn agent_spec_examples_verify_and_run() {
    let count = SPEC.lines().count();
    assert!(
        (80..=250).contains(&count),
        "AGENT_SPEC.md has {count} lines"
    );

    let dir = Scratch::new();
    let mut lines = SPEC.lines().enumerate();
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
                .unwrap_or_else(|| panic!("AGENT_SPEC.md:{start} unclosed word fence"));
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
                "AGENT_SPEC.md:{start} wordc {args:?} failed: {output:?}"
            );
            output
        };
        let verify = invoke(&["verify", &file, "--format=agent"]);
        let json = String::from_utf8(verify.stdout).unwrap();
        assert!(
            json.contains(r#""ok": true"#),
            "AGENT_SPEC.md:{start} {json}"
        );
        if source.contains("fn main(") {
            invoke(&["run", "--interp", &file]);
        }
    }
    assert!(
        examples >= 4,
        "expected at least 4 word fences, found {examples}"
    );
}
