use word_ir::{format_module, IrModule};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_linked_hir, lower_program, LowerOptions, OptLevel};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> word_ast::Program {
    Parser::new(tokenize(src).expect("lex"))
        .parse_program()
        .expect("parse")
}

fn compile(src: &str, level: OptLevel, debug: bool) -> IrModule {
    let program = word_mono::elaborate_program(&parse(src)).expect("elaborate");
    let hir = word_hir::build_hir(&program);
    compile_linked_hir(
        &hir,
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
        level,
        debug,
        &Default::default(),
    )
    .expect("compile")
}

#[test]
fn proof_erasure_preserves_code_data_and_debug_lines() {
    let source = r#"pub fn log() eff { io } {
    let _ = io.write_str("live");
    ghost let note: i64 = slice.len("dead trailing ghost");
    witness(note);
}
fn main() -> i64 eff { io } {
    let x: i64 = 42;
    ghost let saved: i64 = x;
    ghost saved = measure(saved);
    if x > 0 {
        assert(forall i in 0..=saved => i <= saved);
        witness(slice.len("dead argument"));
        log();
    }
    ret x;
    ghost let unreachable: i64 = slice.len("dead unreachable");
}
pub lemma fn witness(x: i64) {
    ghost let hidden: i64 = slice.len("dead body");
    assert(x == x);
}
pub ghost fn measure(x: i64) -> i64 {
    ret x + slice.len("dead ghost body");
}"#;
    let plain = source
        .lines()
        .take_while(|line| !line.starts_with("pub lemma"))
        .map(|line| {
            if ["ghost ", "assert(", "witness("]
                .iter()
                .any(|prefix| line.trim_start().starts_with(prefix))
            {
                ""
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    for level in [OptLevel::Fast, OptLevel::Release] {
        for debug in [false, true] {
            let expected = compile(&plain, level, debug);
            let actual = compile(source, level, debug);
            assert_eq!(actual.strings, ["live"]);
            assert_eq!(actual.fn_index, expected.fn_index);
            assert_eq!(actual.used_intrinsics, expected.used_intrinsics);
            assert_eq!(actual.externs, expected.externs);
            assert_eq!(format_module(&actual), format_module(&expected));
            for (a, b) in actual.functions.iter().zip(&expected.functions) {
                assert_eq!(a.blocks, b.blocks);
            }
            if !debug {
                let result = interpret_entry(&actual).expect("run");
                assert_eq!(result.ret, InterpVal::Scalar(42));
                assert_eq!(result.stdout, b"live");
            }
        }
    }
}

#[test]
fn ghost_state_preserves_runtime_layout_and_writes() {
    let plain = "struct State { n: i64 }
        fn main() -> i64 { let s = State { n: 3 }; s.n = 7; ret s.n; }";
    let tracked = "struct State { n: i64, ghost history: Seq<i64> }
        fn main() -> i64 {
            let s = State { n: 3 };
            ghost s.history = seq_push(s.history, s.n);
            s.n = 7;
            ret s.n;
        }";
    let expected = compile(plain, OptLevel::Fast, false);
    let actual = compile(tracked, OptLevel::Fast, false);
    assert_eq!(format_module(&actual), format_module(&expected));
    assert_eq!(interpret_entry(&actual).unwrap().ret, InterpVal::Scalar(7));
}

#[test]
fn proof_erasure_does_not_root_generic_specializations() {
    let source = r#"
        pub fn identity<T>(x: T) -> T { ret x; }
        lemma fn witness<T>(x: T) { ghost let y: T = x; }
        fn main() -> i64 {
            witness(identity(true));
            ret identity(42);
        }
    "#;
    let module = compile(source, OptLevel::Fast, false);
    assert_eq!(
        module
            .fn_index
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["identity__i64", "main"]
    );
}

#[test]
fn public_runtime_specializations_survive_uncalled_private_callers() {
    let module = compile(
        "pub fn identity<T>(x: T) -> T { ret x; }
         fn unused() -> i64 { ret identity(42); }
         fn main() -> i64 { ghost let b: bool = identity(true); ret 0; }",
        OptLevel::Fast,
        false,
    );
    assert!(module.fn_index.contains_key("identity__i64"));
    assert!(!module.fn_index.contains_key("identity__bool"));
    assert!(!module.fn_index.contains_key("unused"));
}

#[test]
fn proof_values_cannot_cross_into_runtime() {
    for src in [
        "fn main() -> i64 { ghost let g: i64 = 7; ret g; }",
        "fn main() -> i64 { let g = 3; if true { ghost let g: i64 = 7; ret g; } ret g; }",
        "fn main() -> i64 { ghost let g: bool = true; if g { ret 1; } ret 0; }",
        "lemma fn witness() {} fn f() { let value = witness(); }",
        "ghost fn read() -> i64 { ret 7; } fn main() -> i64 { ret read(); }",
        "fn f() -> bool { ret exists i in 0..1 => i == 0; }",
    ] {
        let err = lower_program(&parse(src), LowerOptions::default()).expect_err(src);
        assert!(
            err.contains("E_PROOF") || err.contains("runtime value"),
            "{err}"
        );
    }
}

#[test]
fn proof_only_type_instances_leave_no_drop_strings() {
    let src = r#"
        struct Token<T> { value: T }
        drop Token<T>(self) eff { io } { let _ = io.write_str("unused"); }
        lemma fn witness(view token: Token<bool>) {}
        struct Log { value: i64 }
        drop Log(self) eff { io } { let _ = io.write_str("used"); }
        fn main() -> i64 eff { io } {
            let log = Log { value: 0 };
            ret 0;
        }
    "#;
    let module = compile(src, OptLevel::Fast, false);
    assert_eq!(module.strings, ["used"]);
    assert_eq!(interpret_entry(&module).expect("run").stdout, b"used");
}

#[test]
fn stale_lemma_targets_cannot_erase_runtime_calls() {
    use word_hir::{HirCallTarget, HirExprKind, HirStmtKind};
    let program = parse("lemma fn proof() {} fn work() {} fn main() -> i64 { work(); ret 0; }");
    let mut hir = word_hir::build_hir(&program);
    let proof = hir.fns[0].def_id;
    let HirStmtKind::Expr(e) = &mut hir.fns[2].body[0].kind else {
        panic!("missing call")
    };
    let HirExprKind::Call { target, .. } = &mut e.kind else {
        panic!("missing call")
    };
    *target = HirCallTarget::Direct(proof, Vec::new());
    assert!(word_ir_lower::lower_hir_program(&hir, &program, LowerOptions::default()).is_err());
}

#[test]
fn exit_cleanup_reaches_nested_glue_and_calls_from_an_active_destructor() {
    let src = r#"
        struct Dead { value:i64 }
        drop Dead(self) eff {io} { io.write_str("dead"); }
        struct Tag { value:i64 }
        drop Tag(self) eff {io} { trace(self.value); }
        struct Wrapper { tag:Tag }
        fn trace(value:i64) eff {io} { io.println(value); }
        fn main() -> i64 eff {io} {
            let wrapper = Wrapper { tag: Tag { value: 42 } };
            ret 0;
        }
    "#;
    for level in [OptLevel::Fast, OptLevel::Release] {
        let module = compile(src, level, false);
        assert!(!module.fn_index.contains_key("drop$Dead"));
        assert!(!module.strings.iter().any(|s| s == "dead"));
        if level == OptLevel::Fast {
            for (from, to) in [
                ("main", "drop$Wrapper"),
                ("drop$Wrapper", "drop$Tag"),
                ("drop$Tag", "trace"),
            ] {
                let f = &module.functions[module.fn_index[from].0 as usize];
                assert!(word_ir::live::targets(f).any(|id| id == module.fn_index[to]));
            }
        } else {
            assert_eq!(module.functions.len(), 1);
            assert_eq!(module.functions[0].name, "main");
        }
        assert_eq!(interpret_entry(&module).unwrap().stdout, b"42\n");
    }
}
