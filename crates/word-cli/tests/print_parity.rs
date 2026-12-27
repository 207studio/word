use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

struct Program(PathBuf);

impl Program {
    fn new(name: &str, source: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("word_print_{name}_{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("main.word"), source).unwrap();
        Self(dir)
    }

    fn wordc(&self, args: &[&str]) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_wordc"));
        cmd.current_dir(&self.0)
            .args(args)
            .args(["main.word", "--no-cache"])
            .arg(concat!(
                "--std=",
                env!("CARGO_MANIFEST_DIR"),
                "/../../std/word-std"
            ));
        cmd
    }

    fn check(&self, expected: &str) {
        success(&mut self.wordc(&["verify"]));
        success(self.wordc(&["build"]).args(["-o", "main.exe"]));
        assert_eq!(
            success(&mut Command::new(self.0.join("main.exe"))).stdout,
            expected.as_bytes()
        );
        assert_eq!(
            success(&mut self.wordc(&["run", "--interp"])).stdout,
            expected.as_bytes()
        );
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn success(command: &mut Command) -> Output {
    let result = command.output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    result
}

#[test]
fn printable_values_keep_their_width_and_content() {
    let mut source = String::from(
        r#"use std_collections::*;
fn main() -> i64 eff { io, mem } {
    let text = string_from_str("owned");
    let bytes: Slice<u8> = slice.from_str("slice");
"#,
    );
    let mut expected = String::new();
    for (expr, rendered) in [
        ("-128 as i8", "-128"),
        ("-32768 as i16", "-32768"),
        ("-2147483648 as i32", "-2147483648"),
        ("-9223372036854775808", "-9223372036854775808"),
        ("255 as u8", "255"),
        ("65535 as u16", "65535"),
        ("4294967295 as u32", "4294967295"),
        ("0 as u64", "0"),
        ("9223372036854775808", "9223372036854775808"),
        ("18446744073709551615", "18446744073709551615"),
        ("18446744073709551615 as usize", "18446744073709551615"),
        ("true", "1"),
        ("false", "0"),
        ("1.2 as f32", "1.2"),
        ("1.0000000000000002", "1.0000000000000002"),
        ("-2.125", "-2.125"),
        ("bytes", "slice"),
        ("text", "owned"),
        (r#"string_from_str("temporary")"#, "temporary"),
        (r#""literal""#, "literal"),
    ] {
        source.push_str(&format!(
            "io.print({expr}); io.write({expr}); io.println({expr});\n"
        ));
        expected.push_str(&format!("{rendered}{rendered}{rendered}\n"));
    }
    source.push_str("io.println(); ret 0; }");
    expected.push('\n');
    Program::new("values", &source).check(&expected);
}

#[test]
fn wide_usize_literals_survive_each_typed_boundary() {
    Program::new(
        "usize",
        r#"
const TOP: usize = 18446744073709551615;
struct Size { value: usize }
fn id(x: usize) -> usize { ret x; }
fn high() -> usize { ret 18446744073709551615; }
fn main() -> i64 eff { io } {
    let n: usize = 18446744073709551615;
    let a: [usize; 1] = [18446744073709551615];
    let s = Size { value: 18446744073709551615 };
    io.println(id(18446744073709551615));
    io.println(n);
    io.println(high());
    io.println(TOP);
    io.println(a[0]);
    io.println(s.value);
    ret 0;
}
"#,
    )
    .check(&"18446744073709551615\n".repeat(6));
}

#[test]
fn fnv_and_effectful_arguments_are_evaluated_once() {
    Program::new(
        "fnv",
        r#"
fn h(view s: Slice<u8>) -> u64 {
    let h: u64 = 14695981039346656037;
    for i in 0..slice.len(s) { h = wrapping_mul(h ^ (s[i] as u64), 1099511628211); }
    ret h;
}
fn high() -> u64 eff { io } { io.print("!"); ret 18446744073709551615; }
fn bytes() -> Slice<u8> eff { io } { io.print("?"); ret "ok"; }
fn main() -> i64 eff { io } {
    io.println(h("hello"));
    io.print(high()); io.write(bytes()); io.println(high());
    ret 0;
}
"#,
    )
    .check("11831194018420276491\n!18446744073709551615?ok!18446744073709551615\n");
}

#[test]
fn byte_and_integer_overloads_keep_their_contracts() {
    Program::new(
        "overloads",
        r#"
fn main() -> i64 eff { io } {
    io.write_str("a");
    io.write_slice(1, "b");
    io.write_slice("c");
    io.write(str.ptr("d"), 1);
    io.write_str(str.ptr("e"), 1);
    io.write(1, str.ptr("f"), 1);
    io.print_i64(-42);
    io.print_i64(18446744073709551615);
    ret 0;
}
"#,
    )
    .check("abcdef-4218446744073709551615");
}

#[test]
fn invalid_output_arguments_fail_verification() {
    for (call, code) in [
        ("io.write()", "E_ARITY_MISMATCH"),
        ("io.print_i64(1, 2)", "E_ARITY_MISMATCH"),
        ("io.write_str(3)", "E_TYPE_MISMATCH"),
        ("io.write_slice(1, values)", "E_TYPE_MISMATCH"),
        ("io.print(values)", "E_TYPE_MISMATCH"),
        ("io.println(values)", "E_TYPE_MISMATCH"),
        ("io.write(values)", "E_TYPE_MISMATCH"),
        ("io.write(1.0, 1)", "E_TYPE_MISMATCH"),
        ("io.print_i64(1.0)", "E_TYPE_MISMATCH"),
        ("str.len(4)", "E_TYPE_MISMATCH"),
        ("str.ptr([1, 2])", "E_TYPE_MISMATCH"),
        ("str.ptr()", "E_ARITY_MISMATCH"),
        ("str.len(values, values)", "E_ARITY_MISMATCH"),
    ] {
        let source = format!("fn bad(view values: Slice<i64>) eff {{ io }} {{ {call}; }}");
        let result = Program::new("invalid", &source)
            .wordc(&["verify"])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1), "{call}: {result:?}");
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(code),
            "{call}: {result:?}"
        );
    }
}
