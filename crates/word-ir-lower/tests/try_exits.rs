use word_ast::{Program, StmtKind};
use word_ir::IrModule;
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_checked, compile_to_ir_with_opt, LowerOptions, OptLevel};
use word_own::{DropAction, ExitIndex, ExitKind, ExitPlan, ExitPlans, TypeTable};
use word_parse::{lexer::tokenize, parser::Parser};

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap()
}

fn fixture(src: &str, drop_body: &str) -> Program {
    parse(&format!(
        r#"
        struct T {{ id: i64 }}
        drop T(self) eff {{ io }} {{ {drop_body} }}
        enum Result<A, E> {{ Err(E) = 7, Ok(A) = 12 }}
        {src}
    "#
    ))
}

fn trace(src: &str, expected: &[i64], result: i64) {
    let program = fixture(src, "io.println(self.id);");
    for level in [OptLevel::Fast, OptLevel::Release] {
        let module = compile_to_ir_with_opt(&program, LowerOptions::default(), level).unwrap();
        let output = interpret_entry(&module).unwrap();
        let events = String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .map(|s| s.parse::<i64>().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(events, expected, "{level:?}");
        assert_eq!(output.ret, InterpVal::Scalar(result), "{level:?}");
    }
}

#[test]
fn owned_try_transfers_once_on_success_and_failure() {
    trace(
        r#"
        fn make(n: i64) -> T eff { io } {
            io.println(100 + n);
            ret T { id: n };
        }
        fn probe(ok: bool) -> Result<T, T> eff { io } {
            io.println(20);
            if ok { ret .Ok(T { id: 2 }); }
            ret .Err(T { id: 3 });
        }
        fn take(a: T, b: T, c: T) -> T eff { io } {
            io.println(40);
            ret b;
        }
        fn route(ok: bool, inout count: i64) -> Result<i64, T> eff { io } {
            let local = make(1);
            count = count + 1;
            let value = take(make(4), probe(ok)?, make(5));
            probe(true)?;
            io.println(50);
            ret .Ok(value.id);
        }
        fn main() -> i64 eff { io } {
            let n = 0;
            let x: i64 = match route(false, n) {
                .Err(e) => { io.println(60); e.id },
                .Ok(v) => 0
            };
            let y: i64 = match route(true, n) {
                .Ok(v) => v,
                .Err(e) => 0
            };
            ret n * 100 + x * 10 + y;
        }
    "#,
        &[
            101, 104, 20, 4, 1, 60, 3, 101, 104, 20, 105, 40, 5, 4, 20, 2, 50, 2, 1,
        ],
        232,
    );
}

#[test]
fn aggregate_uses_source_order_for_transfers_and_layout_order_for_drop() {
    trace(
        r#"
        struct Pair { first: T, second: T }
        fn step(n: i64, fail: bool) -> Result<T, T> eff { io } {
            io.println(10 + n);
            let t = T { id: n };
            if fail { ret .Err(t); }
            ret .Ok(t);
        }
        fn pair(fail: bool) -> Result<Pair, T> eff { io } {
            ret .Ok(Pair { second: step(1, false)?, first: step(2, fail)? });
        }
        fn main() -> i64 eff { io } {
            pair(false);
            pair(true);
            ret 0;
        }
    "#,
        &[11, 12, 2, 1, 11, 12, 1, 2],
        0,
    );
}

#[test]
fn while_test_drops_before_body_exit_and_return() {
    trace(
        r#"
        fn read(n: i64, fail: bool) -> Result<T, T> eff { io } {
            io.println(100 + n);
            if fail { ret .Err(T { id: 8 }); }
            ret .Ok(T { id: n });
        }
        fn run(fail: bool) -> Result<bool, T> eff { io } {
            let local = T { id: 9 };
            let i = 1;
            while read(i, false)?.id + read(i + 2, fail)?.id > 2 {
                io.println(50);
                i = i - 1;
            }
            io.println(60);
            ret .Ok(true);
        }
        fn main() -> i64 eff { io } {
            run(false);
            run(true);
            ret 0;
        }
    "#,
        &[101, 103, 3, 1, 50, 100, 102, 2, 0, 60, 9, 101, 103, 1, 9, 8],
        0,
    );
}

#[test]
fn loop_reinitialization_survives_until_next_test() {
    trace(
        r#"
        fn advance() -> Result<bool, T> { ret .Ok(false); }
        fn test(own r: Result<bool, T>) -> Result<i64, T> eff { io, diverge } {
            while r? { r = advance(); }
            ret .Ok(0);
        }
        fn main() -> i64 eff { io, diverge } {
            let a: Result<bool, T> = .Ok(true);
            let b: Result<bool, T> = .Err(T { id: 4 });
            test(a);
            test(b);
            ret 0;
        }
        "#,
        &[4],
        0,
    );
    let src = r#"
        fn consume_t(t: T) eff { io } {}
        fn next(i: i64, mode: i64) -> Result<bool, T> eff { io } {
            if i == 0 { ret .Ok(true); }
            io.println(8);
            if mode != 0 { ret .Ok(true); }
            ret .Err(T { id: 3 });
        }
        fn run(mode: i64) -> Result<i64, T> eff { io } {
            let a = T { id: 1 };
            consume_t(a);
            let b = T { id: 6 };
            consume_t(b);
            let i = 0;
            while next(i, mode)? {
                if i == 1 {
                    let local = T { id: 4 };
                    if mode == 1 { break; }
                    ret .Err(T { id: 5 });
                }
                a = T { id: 2 };
                b = T { id: 7 };
                consume_t(b);
                i = i + 1;
            }
            io.println(9);
            ret .Ok(0);
        }
        fn main() -> i64 eff { io } { run(0); run(1); run(2); ret 0; }
    "#;
    let failed_test: &[i64] = &[1, 6, 7, 8, 2, 3];
    let body_break = &[1, 6, 7, 8, 4, 9, 2];
    let body_return = &[1, 6, 7, 8, 4, 2, 5];
    trace(src, &[failed_test, body_break, body_return].concat(), 0);

    let program = word_mono::elaborate_program(&fixture(src, "")).unwrap();
    let plans = plans_with_empty_drop(&program);
    checked(&program, &plans).unwrap();
    let run = program.functions.iter().find(|f| f.name == "run").unwrap();
    let binding = run
        .body
        .iter()
        .position(|s| matches!(&s.kind, StmtKind::Let { name, .. } if name == "b"))
        .unwrap();
    let b = ExitIndex::new(run).at(&word_own::HirPath::default().child(binding));
    let (edge, prefix) = plans["run"]
        .iter()
        .find(|(_, p)| p.kind == ExitKind::Return && !p.transfer.is_empty())
        .unwrap();
    assert_eq!(prefix.cleanup_lifo.len(), 1);
    assert_eq!(prefix.cleanup_lifo[0].name, "a");
    assert!(prefix.live_flags.contains(&b));
    let mut extra = prefix.cleanup_lifo.clone();
    extra.insert(
        0,
        DropAction {
            binding: b,
            name: "b".into(),
            type_key: "T".into(),
        },
    );
    for cleanup in [vec![], extra] {
        let mut forged = plans.clone();
        forged
            .get_mut("run")
            .unwrap()
            .get_mut(edge)
            .unwrap()
            .cleanup_lifo = cleanup;
        let error = checked(&program, &forged).unwrap_err();
        assert!(
            error.contains("E_EXIT_PLAN: inconsistent drop flag"),
            "{error}"
        );
    }
}

#[test]
fn conditional_move_and_break_drop_once() {
    trace(
        r#"
        fn take(t: T) eff { io } { io.println(10); }
        fn run(c: bool, arg: T) eff { io } {
            let local = T { id: 1 };
            if c { take(local); }
            while true {
                let local = T { id: 2 };
                let r: Result<T, T> = .Ok(local);
                match r {
                    .Ok(t) => {
                        let last = T { id: 3 };
                        break;
                    }
                    _ => { break; }
                }
            }
            io.println(20);
        }
        fn main() -> i64 eff { io } {
            run(false, T { id: 4 });
            run(true, T { id: 5 });
            ret 0;
        }
    "#,
        &[3, 2, 20, 1, 4, 10, 1, 3, 2, 20, 5],
        0,
    );
}

fn checked(program: &Program, plans: &ExitPlans) -> Result<IrModule, String> {
    compile_checked(
        &word_hir::build_hir(program),
        program,
        plans,
        LowerOptions::default(),
        OptLevel::Fast,
        true,
        &Default::default(),
    )
}

fn plans_with_empty_drop(program: &Program) -> ExitPlans {
    let table = TypeTable::new(program);
    let mut plans: ExitPlans = program
        .functions
        .iter()
        .map(|f| {
            let report = word_own::analyze(&table, f, None);
            if let Some(d) = report.diags.first() {
                panic!("{}: {} in {}", d.code, d.message, f.name);
            }
            (f.name.clone(), report.exits)
        })
        .collect();
    let d = &program.drops[0];
    let fallthrough = ExitPlan {
        edge: ExitIndex::for_body(d.span, &d.body).root(),
        kind: ExitKind::Fallthrough,
        span: d.span,
        transfer: vec![],
        live_flags: vec![],
        cleanup_lifo: vec![],
        writebacks: vec![],
    };
    let drop_plan = [((fallthrough.edge.clone(), fallthrough.kind), fallthrough)].into();
    plans.insert("drop$T".into(), drop_plan);
    plans
}

#[test]
fn checked_lowering_rejects_missing_or_inconsistent_plans() {
    let program = word_mono::elaborate_program(&parse(
        r#"
        struct T { id: i64 }
        drop T(self) {}
        pub fn relay(t: T, inout x: i64, inout y: i64) -> T {
            let a = T { id: 1 };
            let b = T { id: 2 };
            ret t;
        }
    "#,
    ))
    .unwrap();
    let plans = plans_with_empty_drop(&program);
    checked(&program, &plans).unwrap();
    let rejects = |invalid: &ExitPlans| {
        let error = checked(&program, invalid).unwrap_err();
        assert!(error.contains("E_EXIT_PLAN"), "{error}");
    };
    rejects(&ExitPlans::new());
    let mut missing = plans.clone();
    missing.get_mut("relay").unwrap().clear();
    rejects(&missing);
    let mutations: &[fn(&mut ExitPlan)] = &[
        |p| p.edge.lexical_child_path.push(99),
        |p| p.span.line += 1,
        |p| p.kind = ExitKind::Scope,
        |p| p.live_flags.reverse(),
        |p| p.cleanup_lifo.clear(),
        |p| p.cleanup_lifo.reverse(),
        |p| p.cleanup_lifo[0].binding = p.transfer[0].clone(),
        |p| p.cleanup_lifo[0].name.clear(),
        |p| p.cleanup_lifo[0].type_key.clear(),
        |p| p.transfer.clear(),
        |p| p.writebacks.reverse(),
    ];
    for mutate in mutations {
        let mut invalid = plans.clone();
        mutate(
            invalid
                .get_mut("relay")
                .unwrap()
                .values_mut()
                .next()
                .unwrap(),
        );
        rejects(&invalid);
    }
}

#[test]
fn checked_edges_do_not_alias_identical_spans() {
    let mut program = word_mono::elaborate_program(&parse(
        r#"
        enum Option<A> { Some(A), None }
        pub fn run(x: Option<bool>, y: Option<bool>) -> Option<i64> {
            while x? { if y? { break; } }
            ret .Some(1);
        }
    "#,
    ))
    .unwrap();
    let f = &mut program.functions[0];
    f.crate_name = "module".into();
    f.name = "module::run".into();
    let table = TypeTable::new(&program);
    let f = &program.functions[0];
    let exits = word_own::analyze(&table, f, None).exits;
    let key = "module::module::run";
    let plans = ExitPlans::from([(key.to_owned(), exits)]);
    checked(&program, &plans).unwrap();
    for edge in plans[key].keys() {
        let mut missing = plans.clone();
        missing.get_mut(key).unwrap().remove(edge);
        let error = checked(&program, &missing).unwrap_err();
        assert!(error.contains("E_EXIT_PLAN"), "{edge:?} {error}");
    }
}

#[test]
fn checked_lowering_rejects_unexpanded_try() {
    let program = parse("fn main() -> i64 { ret 0; let ignored = 1?; }");
    let error = checked(&program, &ExitPlans::new()).unwrap_err();
    assert!(error.contains("unexpanded Try"), "{error}");
}
