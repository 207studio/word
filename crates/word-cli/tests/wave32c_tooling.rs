mod support;

use std::fs;
use std::process::Command;
use support::Scratch;

fn run(dir: &Scratch, args: &[&str], exit: i32) -> String {
    let output = dir.wordc(args).env_remove("WORD_STD").output().unwrap();
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

fn check_json(json: &str, assertions: &str) {
    let script = format!(
        r#"
import json, sys
def unique(pairs):
    obj = dict(pairs)
    assert len(obj) == len(pairs), pairs
    return obj
report = json.loads(sys.argv[1], object_pairs_hook=unique)
{assertions}
"#
    );
    let status = Command::new(if cfg!(windows) { "python" } else { "python3" })
        .args(["-c", &script, json])
        .status()
        .unwrap();
    assert!(status.success(), "{json}");
}

fn check_format(input: &str, expected: &str) {
    let dir = Scratch::new();
    let file = dir.0.join("f.word");
    fs::write(&file, input).unwrap();
    run(&dir, &["fmt", "--check", "f.word"], 1);
    for _ in 0..2 {
        run(&dir, &["fmt", "f.word"], 0);
        assert_eq!(fs::read_to_string(&file).unwrap(), expected);
        run(&dir, &["fmt", "--check", "f.word"], 0);
    }
}

#[test]
fn compressed_blocks_expand_at_statement_boundaries() {
    check_format(
        "fn f(x:i64,y:i64)->i64{let z=x+y;if z>0{ret z;}ret 0;}",
        "fn f(x: i64, y: i64) -> i64 {\n    let z = x + y;\n    if z > 0 {\n        ret z;\n    }\n    ret 0;\n}\n",
    );
}

#[test]
fn statement_boundaries_and_literal_comment_markers_survive_formatting() {
    check_format(
        r#"fn f(n:i64){let s="/*literal*/" let a=[0;4] for i in 0 ..= n{a[i]+=1;} // trailing
ret;}"#,
        r#"fn f(n: i64) {
    let s = "/*literal*/"
    let a = [0; 4]
    for i in 0..=n {
        a[i] += 1;
    } // trailing
    ret;
}
"#,
    );
}

#[test]
fn nested_members_and_match_arms_break_at_their_own_depth() {
    check_format(
        "struct S{x:i64}impl S{fn new()->Self{ret Self{x:0};}fn n(view self){match self.x{0=>{ret;},_=>{ret;}}}}",
        "struct S { x: i64 }\n\nimpl S {\n    fn new() -> Self {\n        ret Self { x: 0 };\n    }\n    fn n(view self) {\n        match self.x {\n            0 => {\n                ret;\n            },\n            _ => {\n                ret;\n            }\n        }\n    }\n}\n",
    );
}

#[test]
fn formatter_preserves_comments_ranges_and_operator_roles() {
    check_format(
        r#"// bounds
fn f(n:i64,x:i64{0..n},v:Vec<i64>)->i64 eff { mem }{let z=-x+%v[0]; // keep
if !(z<n&&n>=0){ret A::B(z).n;}ret z;}fn g(){}"#,
        r#"// bounds
fn f(n: i64, x: i64{0..n}, v: Vec<i64>) -> i64 eff { mem } {
    let z = -x +% v[0]; // keep
    if !(z < n && n >= 0) {
        ret A::B(z).n;
    }
    ret z;
}

fn g() {}
"#,
    );
}

#[test]
fn both_parallel_commands_classify_each_contract_by_agent() {
    let dir = Scratch::new();
    let base =
        "fn f() -> i64 ens ret >= 0 { ret 2; }\nfn g(x: i64) -> i64 ens ret >= 0 { ret 1; }\n";
    fs::write(dir.0.join("base.word"), base).unwrap();
    fs::write(dir.0.join("a.word"), base.replacen(">= 0", ">= 1", 1)).unwrap();
    fs::write(
        dir.0.join("b.word"),
        base.replace("i64) -> i64 ens", "i64) -> i64 req x > 0 ens"),
    )
    .unwrap();
    for command in ["parallel-check", "parallel-merge"] {
        let mut args = vec![command, "base.word", "a.word", "b.word"];
        if command == "parallel-merge" {
            args.extend(["-o", "out.word", "--allow-contract-weakening"]);
        }
        let exit = i32::from(command == "parallel-check");
        let human = run(&dir, &args, exit);
        assert!(
            human.contains(r#"contract_strengthened=["agent_a:f"]"#),
            "{human}"
        );
        assert!(
            human.contains(r#"contract_weakened=["agent_b:g"]"#),
            "{human}"
        );
        args.push("--format=agent");
        check_json(
            &run(&dir, &args, exit),
            r#"
assert report["contract_strengthenings"] == ["agent_a:f"]
assert report["contract_weakenings"] == ["agent_b:g"]
assert report["contract_changes"] == ["agent_a:f", "agent_b:g"]
assert report["contract_breaks"] == ["agent_b:g"]
assert report["parallel_safe"] is False
"#,
        );
    }
}

#[test]
fn conflicting_edits_keep_both_contract_reports() {
    let dir = Scratch::new();
    for (file, bound) in [("base", 0), ("a", 1), ("b", -1)] {
        fs::write(
            dir.0.join(format!("{file}.word")),
            format!("fn f() -> i64 ens ret >= {bound} {{ ret 2; }}"),
        )
        .unwrap();
    }
    for command in ["parallel-check", "parallel-merge"] {
        let mut args = vec![command, "base.word", "a.word", "b.word", "--format=agent"];
        if command == "parallel-merge" {
            args.extend(["-o", "out.word", "--allow-contract-weakening"]);
        }
        check_json(
            &run(&dir, &args, 1),
            r#"
assert report["status"] == "conflict"
assert report["contract_strengthenings"] == ["agent_a:f"]
assert report["contract_weakenings"] == ["agent_b:f"]
"#,
        );
    }
}

#[test]
fn spec_lock_covers_non_function_declarations() {
    let dir = Scratch::new();
    let base = r#"const LIMIT: i64 = 5;
type Small = i64{0..5}
extern "C" fn probe(n: i64) -> i64 ens ret >= 5;
"#;
    for file in ["base.word", "b.word"] {
        fs::write(dir.0.join(file), base).unwrap();
    }
    fs::write(dir.0.join("a.word"), base.replace('5', "6")).unwrap();
    check_json(
        &run(
            &dir,
            &[
                "parallel-check",
                "base.word",
                "a.word",
                "b.word",
                "--format=agent",
            ],
            1,
        ),
        r#"
assert report["contract_strengthenings"] == []
assert sorted(report["contract_weakenings"]) == ["agent_a:const:LIMIT", "agent_a:extern:probe", "agent_a:type:Small"]
"#,
    );
}

#[test]
fn workspace_audit_reports_real_ffi_calls_and_unique_trust_fields() {
    let dir = Scratch::new();
    fs::write(
        dir.0.join("Word.toml"),
        "[package]\nname = \"app\"\nkind = \"bin\"\nentry = \"main.word\"\n",
    )
    .unwrap();
    fs::write(
        dir.0.join("main.word"),
        r#"extern "C" fn probe(n: i64) -> i64 eff { ffi };
fn main() -> i64 eff { ffi } { ret probe(1); }"#,
    )
    .unwrap();
    check_json(
        &run(&dir, &["ws", "audit", ".", "--format=agent"], 0),
        r#"
assert report["user_trust_assumptions"] == report["trust_assumptions"] == ["ffi"]
assert report["std_trust_assumptions"] == []
assert [call["symbol"] for call in report["ffi_calls"]] == ["probe"]
"#,
    );
}
