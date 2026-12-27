use word_ast::ast::{ExprKind, Program, StmtKind, Type};
use word_hir::{build_hir, HirCallTarget, HirExprKind, HirProgram, HirStmtKind, HirTy};
use word_ir::{format_module, validate_program_ast};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{
    compile_hir_to_ir_with_opt, compile_to_ir, compile_to_ir_with_opt, lower_hir_program,
    lower_program, LowerOptions, OptLevel,
};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const OPTS: LowerOptions = LowerOptions {
    keep_pub_exports: false,
};

const PROGRAMS: &[(&str, i64)] = &[
    (
        "fn main() -> i64 { let a: i32 = 40; let b = a + 2; let c = 1.5 * 2.0; let d = c as i64; ret b + d; }",
        45,
    ),
    (
        "struct P { a: i32, b: i64 } struct Q { p: P, tag: u8 }
         fn main() -> i64 { let q = Q { p: P { a: 1, b: 2 }, tag: 3 }; let p = q.p; ret p.a + p.b + q.tag; }",
        6,
    ),
    (
        "enum E { A(i32), B(i64), C }
         fn pick(n: i64) -> E { if n == 0 { ret E::A(5); } ret E::B(n); }
         fn main() -> i64 { let e = pick(7); match e { E::A(v) => { ret v; } E::B(w) => { ret w + 1; } E::C => { ret 0; } } ret 9; }",
        8,
    ),
    (
        "fn total(s: Slice<u8>) -> i64 { let n = slice.len(s); ret n + slice.get(s, 1); }
         fn main() -> i64 eff { mem } { let p = mem.alloc(24); let s = slice.from_buf(p, 0, 24); slice.store_u8(s, 1, 20); let t = total(s); mem.free(p, 24); ret t; }",
        44,
    ),
    (
        "fn main() -> i64 { let x: u8 = 200; let a = [[1, 2], [3, x]]; let row = a[1]; let v = row[1]; ret v as i64; }",
        200,
    ),
    (
        "struct Cell<T> { v: T } fn get<T>(c: Cell<T>) -> T { ret c.v; }
         fn main() -> i64 { let a = Cell<i32> { v: 3 }; let b = Cell<i64> { v: 4 }; let x = get(a); let y = get(b); ret x + y; }",
        7,
    ),
    (
        "struct T { id: i64 } drop T(self) eff { io } { let n = self.id; io.println(n); }
         fn main() -> i64 eff { io } { let t = T { id: 5 }; ret t.id; }",
        5,
    ),
    (
        "extern \"C\" { fn labs(x: i64) -> i64; }
         fn main() -> i64 eff { ffi } { let a = 3; if a == 4 { let b = labs(a); ret b; } ret a; }",
        3,
    ),
];

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn mono(src: &str) -> Program {
    word_mono::monomorphize_program(&parse(src)).unwrap()
}

fn built(src: &str) -> (Program, HirProgram) {
    let program = mono(src);
    let hir = build_hir(&program);
    (program, hir)
}

fn text(hir: &HirProgram, program: &Program) -> Result<String, String> {
    lower_hir_program(hir, program, OPTS).map(|m| format_module(&m))
}

fn run(src: &str) -> i64 {
    let module = compile_to_ir(&parse(src), OPTS).unwrap_or_else(|e| panic!("{src}: {e}"));
    match interpret_entry(&module)
        .unwrap_or_else(|e| panic!("{src}: {e}"))
        .ret
    {
        InterpVal::Scalar(v) => v,
        other => panic!("{src}: {other:?}"),
    }
}

#[test]
fn lower_program_is_the_hir_path() {
    for (src, want) in PROGRAMS {
        let source = parse(src);
        let (program, hir) = built(src);
        let through_ast =
            format_module(&lower_program(&source, OPTS).unwrap_or_else(|e| panic!("{src}: {e}")));
        assert_eq!(
            text(&hir, &program).as_deref(),
            Ok(through_ast.as_str()),
            "{src}"
        );
        for level in [OptLevel::Fast, OptLevel::Release] {
            let a = compile_to_ir_with_opt(&source, OPTS, level).unwrap();
            let b = compile_hir_to_ir_with_opt(&hir, &program, OPTS, level).unwrap();
            assert_eq!(format_module(&a), format_module(&b), "{src}");
        }
        assert_eq!(run(src), *want, "{src}");
    }
}

#[test]
fn only_valid_wide_u64_bounds_can_supply_runtime_values() {
    let source = parse("fn f(x: u64{0..=18446744073709551615}) -> u64 { ret x }");
    let pred = source.functions[0].params[0].refinement.as_ref().unwrap();
    let ExprKind::BinOp(_, _, hi) = &pred.kind else {
        panic!("missing range comparison");
    };
    let ExprKind::BinOp(_, subject, upper) = &hi.kind else {
        panic!("missing upper bound");
    };
    assert!(matches!(subject.kind, ExprKind::RefSubject(_)));
    assert!(matches!(upper.kind, ExprKind::SpecInt(_)));
    let mut runtime = source.clone();
    runtime.functions[0].body[0].kind = StmtKind::Return(*upper.clone());
    validate_program_ast(&runtime).unwrap();
    for kind in [
        subject.kind.clone(),
        ExprKind::SpecInt(word_ast::BoundLit(0)),
        ExprKind::SpecInt(word_ast::BoundLit(i128::from(u64::MAX) + 1)),
        ExprKind::SpecInt(word_ast::BoundLit(i128::from(i64::MIN) - 1)),
    ] {
        let mut program = source.clone();
        let mut node = *upper.clone();
        node.kind = kind;
        program.functions[0].body[0].kind = StmtKind::Return(node);
        let error = validate_program_ast(&program).unwrap_err();
        assert!(error.contains("runtime value"), "{error}");
        assert!(lower_program(&program, OPTS).is_err());
    }
}

#[test]
fn range_contracts_keep_scalar_and_inout_layouts() {
    let ranged = "struct Cell { tag: u8, n: i32{0..=42} }
                  fn put(inout x: i32{0..=42}, n: i32{0..=42}) -> i32{0..=42} {
                      let y: i32{0..=42} = n; x = y; ret x
                  }
                  fn main() -> i64 {
                      let a: i32{0..=42} = 0;
                      let cells: [Cell; 2] = [Cell { tag: 0, n: 0 }; 2];
                      cells[1].n = put(a, 42);
                      ret cells[1].n as i64
                  }";
    let plain = ranged.replace("{0..=42}", "");
    for level in [OptLevel::Fast, OptLevel::Release] {
        let ir = |source| {
            let (program, hir) = built(source);
            assert!(hir.errors.is_empty(), "{:?}", hir.errors);
            format_module(&compile_hir_to_ir_with_opt(&hir, &program, OPTS, level).unwrap())
        };
        assert_eq!(ir(ranged), ir(&plain));
    }
    assert_eq!(run(ranged), 42);
}

#[test]
fn a_hir_of_another_program_is_rejected() {
    let base = "struct S { a: i64 } extern \"C\" { fn labs(x: i64) -> i64; }
                fn one() -> i64 { ret 1; } fn main() -> i64 { let x = one(); ret x; }";
    let (program, _) = built(base);
    let others = [
        base.replace(
            "fn one() -> i64 { ret 1; }",
            "fn one() -> i64 { ret 1; } fn two() {}",
        ),
        base.replace(
            "fn one() -> i64 { ret 1; }",
            "fn one() -> i64 { let y = 1; ret y; }",
        ),
        base.replace("let x = one(); ret x;", "let x = 1 + 1; ret x;"),
        base.replace("one", "uno"),
        base.replace("labs", "llabs"),
        base.replace("struct S { a: i64 }", "struct S { a: i64 } struct R {}"),
    ];
    for other in others {
        let err = text(&built(&other).1, &program).expect_err(&other);
        assert!(err.contains("E_HIR_MIRROR"), "{other}: {err}");
    }
}

fn edit_let(hir: &mut HirProgram, local: &str, ty: HirTy) {
    let mut edited = 0;
    for f in &mut hir.fns {
        for stmt in &mut f.body {
            if let HirStmtKind::Let { name, ty: held, .. } = &mut stmt.kind {
                if name == local {
                    *held = ty.clone();
                    edited += 1;
                }
            }
        }
    }
    assert_eq!(edited, 1, "{local}");
}

#[test]
fn the_let_type_in_the_hir_decides_the_layout() {
    let (program, hir) = built("fn main() -> i64 { let a = [1, 2]; ret a[1]; }");
    let before = text(&hir, &program).unwrap();
    let mut edited = hir.clone();
    edit_let(&mut edited, "a", HirTy::Array(Box::new(HirTy::U8), 2));
    assert_ne!(text(&edited, &program).unwrap(), before);
}

#[test]
fn an_edited_scalar_let_type_is_never_silently_ignored() {
    let (program, hir) = built("fn main() -> i64 { let a = 40; let n = a + 2; ret n; }");
    let mut unknown = hir.clone();
    edit_let(&mut unknown, "n", HirTy::Unknown("_".to_string()));
    assert_eq!(
        text(&unknown, &program),
        Err("lower: cannot infer the type of 'let n'; annotate it".to_string())
    );
    let mut float = hir.clone();
    edit_let(&mut float, "n", HirTy::F64);
    let err = text(&float, &program).expect_err("i64 value under an f64 local");
    if cfg!(debug_assertions) {
        assert!(
            err.starts_with("lower: internal: HIR/IR type disagreement for 'let n'"),
            "{err}"
        );
    }
}

#[test]
fn the_call_target_in_the_hir_decides_the_callee() {
    let src = "fn one() -> i64 { ret 1; } fn two() -> i64 { ret 2; } fn main() -> i64 { let x = one(); ret x; }";
    let (program, hir) = built(src);
    assert!(text(&hir, &program).is_ok());
    let other = hir.fns[1].def_id;
    let mut edited = hir.clone();
    let main = edited.fns.iter_mut().find(|f| f.name == "main").unwrap();
    let HirStmtKind::Let { value, .. } = &mut main.body[0].kind else {
        panic!("{src}");
    };
    let HirExprKind::Call { target, .. } = &mut value.kind else {
        panic!("{src}");
    };
    *target = HirCallTarget::Direct(other, Vec::new());
    assert!(text(&edited, &program).is_err());
}

#[test]
fn untyped_operands_beside_word_sized_builtins_and_shifts_compute_in_i64() {
    for (value, want) in [
        ("a + max(1, 2)", 129),
        ("max(1, 2) + a", 129),
        ("a + (1 << k)", 383),
        ("(1 << k) + a", 383),
        ("a + max(1, 2) * 2", 131),
        ("max(a, 1 << k)", 256),
    ] {
        let src = format!(
            "fn f(a: i8, k: i64) -> i64 {{ let n = {value}; ret n; }} fn main() -> i64 {{ ret f(127, 8); }}"
        );
        assert_eq!(run(&src), want, "{src}");
    }
}

#[test]
fn a_let_match_takes_the_type_of_the_first_arm_that_has_a_value() {
    for first in ["rt.trap()", "os.exit(1)", "0"] {
        let src = format!(
            "enum E {{ A, B(i32) }} fn main() -> i64 eff {{ os }} {{ let e = E::B(9); let x = match e {{ E::A => {first}, E::B(v) => v }}; ret x; }}"
        );
        assert_eq!(run(&src), 9, "{src}");
    }
}

#[test]
fn builtin_calls_without_a_result_type_stop_before_lowering() {
    let template = parse("fn f(s: Slice<u8>) { g(s); }");
    let call = |name: &str, with_args: bool, type_args: Vec<Type>| {
        let mut program = template.clone();
        let StmtKind::Expr(value) = &mut program.functions[0].body[0].kind else {
            panic!("expected a call statement");
        };
        let ExprKind::Call {
            callee,
            args,
            type_args: held,
        } = &mut value.kind
        else {
            panic!("expected a call");
        };
        *callee = name.to_string();
        *held = type_args;
        if !with_args {
            args.clear();
        }
        validate_program_ast(&program)
    };
    let names = "io.write_str io.write_slice io.write io.print io.println io.print_i64 fmt.float_byte \
        clock.now_ns hw.in hw.out hw.mmio_read64 hw.mmio_write64 hw.rdtsc slice.len \
        slice.ptr slice.from_buf slice.from_str slice.from_array slice.sub slice.subslice \
        slice.get slice.set slice.load_u8 slice.load_i64 slice.store_u8 slice.store_i64 \
        str.ptr str.len mem.alloc mem.free mem.load_u8 mem.load_i64 mem.load_u64 \
        mem.store_u8 mem.store_i64 mem.store_u64 mem.size_of mem.take mem.copy mem.put \
        mem.place mem.slice mem.move_bytes rt.trap atomic.load atomic.store atomic.cas \
        atomic.fetch_add sync.wait sync.wake_one thread.spawn thread.join os.argc os.argv os.env os.env_len \
        os.exit os.exec_sh os.syscall6 fs.open fs.read fs.write fs.close net.tcp_listen \
        net.tcp_accept net.tcp_connect net.send net.recv net.close";
    for name in names.split_whitespace() {
        assert_eq!(call(name, true, vec![Type::I32]), Ok(()), "{name}");
    }
    assert!(call("os.nope", false, vec![])
        .unwrap_err()
        .contains("E_UNKNOWN_FN"));
    for name in ["mem.take", "slice.get"] {
        assert!(
            call(name, false, vec![])
                .unwrap_err()
                .contains("E_ARITY_MISMATCH"),
            "{name}"
        );
    }
}

#[test]
fn identical_call_occurrences_use_independent_targets_after_cloning() {
    let mut program =
        mono("fn one()->i64 {ret 1} fn two()->i64 {ret 2} fn main()->i64 {ret one()+one()}");
    let StmtKind::Return(sum) = &mut program.functions[2].body[0].kind else {
        panic!()
    };
    let ExprKind::BinOp(_, left, right) = &mut sum.kind else {
        panic!()
    };
    *right = left.clone();
    let original = build_hir(&program);
    let cloned = program.clone();
    assert_eq!(
        text(&original, &cloned).unwrap(),
        text(&original, &program).unwrap()
    );
    for i in 0..2 {
        let mut hir = original.clone();
        let HirStmtKind::Return(sum) = &mut hir.fns[2].body[0].kind else {
            panic!()
        };
        let HirExprKind::BinOp(_, left, right) = &mut sum.kind else {
            panic!()
        };
        let HirExprKind::Call { target, .. } = &mut [left, right][i].kind else {
            panic!()
        };
        *target = HirCallTarget::Direct(original.fns[1].def_id, Vec::new());
        assert!(text(&hir, &cloned).is_err());
    }
}
