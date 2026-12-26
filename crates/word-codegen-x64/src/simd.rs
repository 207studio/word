use super::*;
use word_parse::{lexer::tokenize, parser::Parser};

fn compile(source: &str) -> IrModule {
    let mut parser = Parser::new(tokenize(source).unwrap());
    let program = parser.parse_program().unwrap();
    compile_to_ir(
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap()
}

#[test]
fn emits_packed_loops_with_scalar_fallback() {
    let mut src = String::new();
    for (name, ty, ret, params, body) in [
        (
            "tally",
            "i32",
            "i64",
            "k: i32",
            "if s[i] > k { acc = wrapping_add(acc, 1) }",
        ),
        (
            "bytesum",
            "u8",
            "i64",
            "k: i64",
            "acc = wrapping_add(acc, s[i] as i64)",
        ),
        ("strictsum", "f64", "f64", "k: f64", "acc = acc + s[i]"),
        (
            "copyadd",
            "i64",
            "i64",
            "view dst: Slice<i64>, k: i64",
            "dst[i] = wrapping_add(s[i], k)",
        ),
    ] {
        let init = if ret == "f64" { "k" } else { "0" };
        src.push_str(&format!(
            r#"pub extern "C" fn {name}(view s: Slice<{ty}>, {params}) -> {ret} eff {{ mem }} {{
         let acc: {ret} = {init}
         let i: i64 = 0
         while i < slice.len(s) inv i >= 0 dec slice.len(s)-i {{
             {body}
             i = i+1
         }}
         ret acc
        }}
        "#
        ));
    }
    let module = compile(&src);
    for (name, expected) in [
        (
            "tally",
            &[
                0xf3, 0x41, 0x0f, 0x6f, 0x04, 0x82, 0x66, 0x0f, 0x6f, 0xd0, 0x66, 0x0f, 0x66, 0xd1,
                0x66, 0x0f, 0x6f, 0xda, 0x66, 0x0f, 0x62, 0xd2, 0x66, 0x0f, 0x6a, 0xdb, 0x66, 0x0f,
                0xfb, 0xe2, 0x66, 0x0f, 0xfb, 0xe3,
            ][..],
        ),
        (
            "bytesum",
            &[
                0xf3, 0x41, 0x0f, 0x6f, 0x04, 0x02, 0x66, 0x0f, 0xef, 0xdb, 0x66, 0x0f, 0xf6, 0xc3,
                0x66, 0x0f, 0xd4, 0xe0,
            ],
        ),
        (
            "strictsum",
            &[
                0xf3, 0x41, 0x0f, 0x6f, 0x04, 0xc2, 0xf2, 0x0f, 0x58, 0xe0, 0x66, 0x0f, 0x6d, 0xc0,
                0xf2, 0x0f, 0x58, 0xe0,
            ],
        ),
        (
            "copyadd",
            &[
                0xf3, 0x41, 0x0f, 0x6f, 0x04, 0xc2, 0x66, 0x0f, 0xd4, 0xc1, 0xf3, 0x41, 0x0f, 0x7f,
                0x04, 0xc3,
            ],
        ),
    ] {
        let func = &module.functions[module.fn_index[name].0 as usize];
        let mut cg = CodegenX64::new(&module, false);
        cg.emit_function_body(&module, func).unwrap();
        let body = cg
            .code
            .windows(expected.len())
            .position(|part| part == expected)
            .unwrap_or_else(|| panic!("missing packed {name} in {:02x?}", cg.code));
        assert!(cg
            .code
            .windows(6)
            .enumerate()
            .any(|(off, branch)| branch[..2] == [0x0f, 0x8d]
                && off as i64
                    + 6
                    + i64::from(i32::from_le_bytes(branch[2..].try_into().unwrap()))
                    == body as i64));
        let mut scalar = CodegenX64::new(&module, true);
        scalar.emit_function_body(&module, func).unwrap();
        assert!(!scalar
            .code
            .windows(expected.len())
            .any(|part| part == expected));
    }
}
