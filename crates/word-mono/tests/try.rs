use word_ast::{ExprKind, Ownership, Program, Span, StmtKind, Type};
use word_hir::{build_hir, HirExprKind, HirNodeIndex, HirStmtKind, HirTy};
use word_mono::elaborate_program;
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(source: &str) -> Program {
    Parser::new(tokenize(source).unwrap())
        .parse_program_raw()
        .unwrap()
}

fn elaborate(source: &str) -> Program {
    let program = elaborate_program(&parse(source)).unwrap();
    assert!(!program.has_generics());
    let hir = build_hir(&program);
    hir.validate_structure(&program).unwrap();
    hir.validate_complete().unwrap();
    assert_eq!(
        format!("{program:?}"),
        format!("{:?}", elaborate_program(&program).unwrap())
    );
    program
}

#[test]
fn one_origin_has_distinct_concrete_plans_per_instantiation() {
    let program = elaborate(
        "enum Result<A, E> { Err(E) = 27, Ok(A) = -3 }
        struct Token { n: i64 }
        drop Token(self) {}
        fn take<T>(own input: Result<T, i64>) -> Result<bool, i64> {
            let v = input?;
            ret .Ok(true);
        }
        fn use_both(a: Result<i64, i64>, own b: Result<Token, i64>) { take(a); take(b); }",
    );
    let mut modes = Vec::new();
    for f in program
        .functions
        .iter()
        .filter(|f| f.mono_origin.as_deref() == Some("take"))
    {
        let StmtKind::LetMatch {
            ty,
            ownership,
            arms,
            ..
        } = &f.body[0].kind
        else {
            panic!()
        };
        let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &arms[0].pattern.as_ref().unwrap().kind
        else {
            panic!()
        };
        assert_eq!(variant, "Ok");
        assert_eq!(Type::Enum(enum_name.clone()), f.params[0].ty);
        let StmtKind::Return(ret) = &arms[1].body[0].kind else {
            panic!()
        };
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } = &ret.kind
        else {
            panic!()
        };
        assert_eq!(variant, "Err");
        assert_eq!(Type::Enum(enum_name.clone()), f.ret_ty);
        assert_eq!(enum_name, "Result__bool__i64");
        assert!(
            matches!(&payload.as_ref().unwrap().kind, ExprKind::Var(n) if Some(n) == arms[1].binding.as_ref())
        );
        assert_eq!(ret.span, f.body[0].span);
        modes.push((ty.clone(), *ownership, ret.span));
    }
    assert_eq!(modes.len(), 2);
    assert_eq!(modes[0].2, modes[1].2);
    assert!(modes.contains(&(Type::I64, Ownership::Copy, modes[0].2)));
    assert!(modes.contains(&(Type::Struct("Token".into()), Ownership::Own, modes[0].2)));
}

#[test]
fn concrete_try_validation_rejects_typed_drift_at_the_operator() {
    let program = elaborate(
        "enum Result<T,E> { Ok(T), Err(E) }
        fn f(x: Result<i64,u8>) -> Result<bool,u8> {
            let y = x?;
            x?;
            ret .Ok(y > 0);
        }",
    );
    let hir = build_hir(&program);
    for i in 0..2 {
        for change in 0..4 {
            let mut bad = hir.clone();
            let f = &mut bad.fns[0];
            let stmt = &mut f.body[i];
            let arms = match &mut stmt.kind {
                HirStmtKind::LetMatch { arms, .. } | HirStmtKind::Match { arms, .. } => arms,
                _ => panic!(),
            };
            let HirStmtKind::Return(ret) = &mut arms[1].body[0].kind else {
                panic!()
            };
            match change {
                0 => ret.ty = f.params[0].ty.clone(),
                1 => {
                    let HirExprKind::EnumVariant { payload, .. } = &mut ret.kind else {
                        panic!()
                    };
                    payload.as_mut().unwrap().ty = HirTy::I64;
                }
                2 => arms[0].binding.as_mut().unwrap().2 = HirTy::Bool,
                _ => arms[1].binding.as_mut().unwrap().2 = HirTy::I64,
            }
            let error = bad.validate_structure(&program).unwrap_err();
            assert_eq!(error.span, program.functions[0].body[i].span);
        }
    }
    let mut bad = hir;
    let HirTy::Enum(target, _) = bad.fns[0].ret_ty else {
        panic!()
    };
    let output = bad.enums.iter_mut().find(|e| e.def == target).unwrap();
    let err = output
        .variants
        .iter_mut()
        .find(|v| v.name == "Err")
        .unwrap();
    err.payload = Some(HirTy::I64);
    assert!(bad.validate_structure(&program).is_err());
}

#[test]
fn nested_try_in_loop_is_typed_indexed_and_scoped_to_the_test() {
    let program = elaborate(
        "enum Option<T> { None, Some(T) }
        fn check(x: Option<Option<i64>>) -> Option<bool> {
            while x?? > 0 { break; }
            ret .Some(false);
        }",
    );
    let hir = build_hir(&program);
    let f = &hir.fns[0];
    HirNodeIndex::for_fn(&program.functions[0], f).unwrap();
    let StmtKind::While { test_prefix, .. } = &program.functions[0].body[0].kind else {
        panic!()
    };
    assert_eq!(test_prefix.len(), 2);
    assert_ne!(test_prefix[0].span, test_prefix[1].span);
    let HirStmtKind::While {
        test_prefix: typed_prefix,
        cond,
        ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert_eq!(typed_prefix.len(), test_prefix.len());
    assert_eq!(cond.ty, HirTy::Bool);
    let HirStmtKind::LetMatch { ty, arms, .. } = &typed_prefix[1].kind else {
        panic!()
    };
    assert_eq!(*ty, HirTy::I64);
    assert!(
        matches!(&arms[1].body[0].kind, HirStmtKind::Return(e) if e.ty == f.ret_ty && matches!(e.kind, HirExprKind::EnumVariant { .. }))
    );
}

#[test]
fn later_pattern_try_does_not_consume_the_scrutinee_plan() {
    let program = elaborate(
        "enum Option<T> { Some(T), None }
        fn f(a: Option<i64>, b: Option<i64>) -> Option<i64> {
            let x = match a? { 0 => 1, b? => 2, _ => 3 }
            ret .Some(x)
        }",
    );
    let arms = program.functions[0]
        .body
        .iter()
        .find_map(|stmt| match &stmt.kind {
            StmtKind::LetMatch { name, arms, .. } if name == "x" => Some(arms),
            _ => None,
        })
        .unwrap();
    assert!(arms[1].pattern.is_none());
    assert!(
        matches!(&arms[1].body[0].kind, StmtKind::LetMatch { scrutinee, .. }
        if matches!(&scrutinee.kind, ExprKind::Var(name) if name == "b"))
    );
}

#[test]
fn none_in_loop_infers_the_condition_payload_independently_of_the_return_payload() {
    for (output, value) in [("bool", "false"), ("i64", "0")] {
        let program = elaborate(&format!(
            "enum Option<T> {{ Some(T), None }}
            fn f() -> Option<{output}> {{
                while Option::None? {{ ret .Some({value}) }}
                ret .Some({value})
            }}"
        ));
        let StmtKind::While { test_prefix, .. } = &program.functions[0].body[0].kind else {
            panic!()
        };
        assert!(
            matches!(&test_prefix[0].kind, StmtKind::LetMatch { ty: Type::Bool, scrutinee, .. }
            if matches!(&scrutinee.kind, ExprKind::EnumVariant { enum_name, .. } if enum_name == "Option__bool"))
        );
    }
}

#[test]
fn loop_context_does_not_infer_unrelated_variants_or_convert_errors() {
    let unrelated = parse(
        "enum Other<T> { Some(T), None }
        fn f() -> Other<bool> { while Other::None? { break } ret .None }",
    );
    assert!(elaborate_program(&unrelated)
        .unwrap_err()
        .contains("E_MONO_INFER"));
    let wrong_error = parse(
        "enum Result<T,E> { Ok(T), Err(E) }
        fn f(e: u8) -> Result<bool,i64> {
            while Result::<bool,u8>::Err(e)? { break }
            ret .Ok(false)
        }",
    );
    assert!(elaborate_program(&wrong_error)
        .unwrap_err()
        .contains("exactly the same Result error type"));
}

#[test]
fn wrong_families_and_implicit_error_conversions_point_to_the_operator() {
    for (decl, input, output) in [
        (
            "enum Option<T> { None, Some(i64) }",
            "Option<i64>",
            "Option<i64>",
        ),
        (
            "enum Option<T> { None, Some(T), More }",
            "Option<i64>",
            "Option<i64>",
        ),
        (
            "enum Option<T> { None(T), Some(T) }",
            "Option<i64>",
            "Option<i64>",
        ),
        (
            "enum Option<T,U> { None, Some(T) }",
            "Option<i64,bool>",
            "Option<i64,bool>",
        ),
        (
            "enum Result<T,E> { Ok(E), Err(T) }",
            "Result<i64,i64>",
            "Result<i64,i64>",
        ),
        (
            "enum Result<T,E> { Ok(T), Err(E) }",
            "Result<i64,u8>",
            "Result<bool,i64>",
        ),
        (
            "enum Result<T,E> { Ok(T), Err(E) } struct A { n: i64 } struct B { n: i64 }",
            "Result<i64,A>",
            "Result<i64,B>",
        ),
        (
            "enum Option<T> { None, Some(T) } enum Result<T,E> { Ok(T), Err(E) }",
            "Option<i64>",
            "Result<bool,i64>",
        ),
        ("enum Option<T> { None, Some(T) }", "Option<i64>", "i64"),
        ("enum Option { None, Some(i64) }", "Option", "Option"),
        ("", "FileResult", "FileResult"),
        ("", "i64", "i64"),
    ] {
        let src = format!("{decl}\nfn f(x: {input}) -> {output} {{\n    x?;\n}}");
        let error = elaborate_program(&parse(&src)).unwrap_err();
        assert!(
            error.starts_with("line 3:6: E_TYPE_MISMATCH:") && error.contains('?'),
            "{src}\n{error}"
        );
    }
}

#[test]
fn std_linker_name_is_accepted_only_for_the_original_crate() {
    let mut program = parse(
        "enum Option<T> { None, Some(T) }
        fn test(x: Option<i64>) -> Option<bool> { x?; }",
    );
    let f = &mut program.functions[0];
    f.crate_name = "app".into();
    for ty in [&mut f.params[0].ty, &mut f.ret_ty] {
        let Type::Generic { name, .. } = ty else {
            panic!()
        };
        *name = "std_core__Option".into();
    }
    program.enums[0].name = "std_core__Option".into();
    program.enums[0].crate_name = "std-core".into();
    let out = elaborate_program(&program).unwrap();
    assert_eq!(
        out.functions[0].ret_ty,
        Type::Enum("std_core__Option__bool".into())
    );
    program.enums[0].crate_name = "foreign".into();
    assert!(elaborate_program(&program)
        .unwrap_err()
        .contains("E_TYPE_MISMATCH"));
    program.enums[0].crate_name.clear();
    assert!(elaborate_program(&program)
        .unwrap_err()
        .contains("E_TYPE_MISMATCH"));
}

#[test]
fn syntax_and_typed_plan_keep_the_exact_postfix_span() {
    let p = parse(
        "enum Option<T> { Some(T), None }\nfn f(x: Option<i64>) -> Option<bool> {\n    x?;\n}",
    );
    let plans = word_hir::plan_tries(&p, &p, &[0]).unwrap();
    let plan = &plans.functions[0][0];
    assert_eq!(plan.origin, Span::new(3, 6));
    assert_eq!(plan.payload_ty, HirTy::I64);
    assert_eq!(plan.residual_ty, None);
    assert_eq!(plans.defs.get(plan.return_owner).name, "f");
    assert_eq!(plan.source_enum, plan.family_def);
    assert!(
        matches!(&p.functions[0].body[0].kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Try(_)))
    );
}

#[test]
fn map_err_infers_callback_types_and_preserves_owned_success_across_try() {
    let src = "struct Path { ptr:i64 }
        drop Path(self) eff { mem, raw_mem } { mem.free(self.ptr, 16); }
        enum Result<T, E> { Ok(T), Err(E) }
        enum AppErr { Io(i64) }
        impl<T, E> Result<T, E> {
            pub fn map_err<U, F: FnOnce(own E) -> U>(own self, f: F) -> Result<T, U> {
                match self {
                    Result::Ok(x) => { ret Result::Ok(x); }
                    Result::Err(e) => { ret Result::Err(f(e)); }
                }
            }
        }
        fn check(own input: Result<u8, i64>) -> Result<bool, AppErr> {
            let byte = input.map_err(|e| AppErr::Io(e))?;
            ret Result::Ok(byte > 0);
        }
        fn make(p:i64)->Result<Path,i64> eff {mem} { ret Result::Ok(Path {ptr:p}); }
        fn read(p:i64)->Result<Path,AppErr> eff {mem} {
            let path = make(p).map_err(|e| AppErr::Io(e))?;
            ret Result::Ok(path);
        }";
    let templates = word_mono::elaborate_templates(&parse(src)).unwrap();
    let typed = build_hir(&templates);
    typed.validate_structure(&templates).unwrap();
    typed.validate_complete().unwrap();
    let program = elaborate(src);
    assert!(program.enums.iter().any(|d| d.name == "Result__u8__AppErr"));
    let summaries = word_hir::compute_summaries(&program);
    let read = summaries.get_for_callee("", "read").unwrap();
    assert!(read.frees_params.is_empty(), "{read:?}");
    assert!(read.returns_params.contains(&0));
}
