use std::collections::{HashMap, HashSet};
use std::time::{Duration, Instant};

use word_ast::ast::*;

use crate::lexer::{tokenize, tokenize_with_file};
use crate::parser::Parser;

fn raw(src: &str) -> Result<Program, String> {
    Parser::new(tokenize(src)?).parse_program_raw()
}

fn syntax(src: &str) -> Result<Program, String> {
    Parser::new(tokenize(src)?).parse_program_syntax()
}

const WORKER_STACK: usize = 2 << 20;

fn on_stack<T: Send + 'static>(bytes: usize, run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(bytes)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Flow {
    Next,
    Break,
    Continue,
    Return(i64),
}

struct Machine {
    vars: Vec<(String, i64)>,
    fuel: usize,
}

impl Machine {
    fn slot(&mut self, name: &str) -> &mut i64 {
        &mut self
            .vars
            .iter_mut()
            .rev()
            .find(|(n, _)| n == name)
            .expect(name)
            .1
    }

    fn eval(&mut self, e: &Expr) -> Result<i64, Flow> {
        Ok(match &e.kind {
            ExprKind::Int(n) => *n,
            ExprKind::Bool(b) => i64::from(*b),
            ExprKind::Var(name) => *self.slot(name),
            ExprKind::UnOp(UnOp::Not, x) => 1 - self.eval(x)?,
            ExprKind::BinOp(BinOp::Or, l, r) => i64::from(self.eval(l)? != 0 || self.eval(r)? != 0),
            ExprKind::BinOp(op, l, r) => {
                let (l, r) = (self.eval(l)?, self.eval(r)?);
                match op {
                    BinOp::Add => l.checked_add(r).expect("counter must not overflow"),
                    BinOp::Sub => l - r,
                    BinOp::Eq => i64::from(l == r),
                    BinOp::Lt => i64::from(l < r),
                    BinOp::Le => i64::from(l <= r),
                    BinOp::Gt => i64::from(l > r),
                    BinOp::Ge => i64::from(l >= r),
                    other => panic!("unsupported operator {other:?}"),
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let taken = if self.eval(cond)? != 0 {
                    then_body
                } else {
                    else_body
                };
                return self.value_block(taken);
            }
            other => panic!("unsupported expression {other:?}"),
        })
    }

    fn value_block(&mut self, stmts: &[Stmt]) -> Result<i64, Flow> {
        let depth = self.vars.len();
        let (last, init) = stmts.split_last().unwrap();
        for s in init {
            match self.step(s) {
                Flow::Next => {}
                flow => return Err(flow),
            }
        }
        let value = match &last.kind {
            StmtKind::Expr(e) => self.eval(e),
            _ => Err(self.step(last)),
        };
        self.vars.truncate(depth);
        value
    }

    fn block(&mut self, stmts: &[Stmt]) -> Flow {
        let depth = self.vars.len();
        let flow = stmts
            .iter()
            .map(|s| self.step(s))
            .find(|f| *f != Flow::Next);
        self.vars.truncate(depth);
        flow.unwrap_or(Flow::Next)
    }

    fn step(&mut self, s: &Stmt) -> Flow {
        self.fuel = self.fuel.checked_sub(1).expect("loop does not terminate");
        let outcome = match &s.kind {
            StmtKind::Let { name, value, .. } => self.eval(value).map(|v| {
                self.vars.push((name.clone(), v));
                Flow::Next
            }),
            StmtKind::Assign { name, value } => self.eval(value).map(|v| {
                *self.slot(name) = v;
                Flow::Next
            }),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => self
                .eval(cond)
                .map(|c| self.block(if c != 0 { then_body } else { else_body })),
            StmtKind::While { cond, body, .. } => loop {
                match self.eval(cond) {
                    Ok(0) => break Ok(Flow::Next),
                    Ok(_) => {}
                    Err(flow) => break Err(flow),
                }
                match self.block(body) {
                    Flow::Next | Flow::Continue => {}
                    Flow::Break => break Ok(Flow::Next),
                    flow => break Ok(flow),
                }
            },
            StmtKind::Break => Ok(Flow::Break),
            StmtKind::Continue => Ok(Flow::Continue),
            StmtKind::Return(e) => self.eval(e).map(Flow::Return),
            StmtKind::Expr(e) => self.eval(e).map(|_| Flow::Next),
            other => panic!("unsupported statement {other:?}"),
        };
        outcome.unwrap_or_else(|flow| flow)
    }
}

fn run(body: &str) -> i64 {
    let program = raw(&format!("fn main() -> i64 {{ {body} }}")).unwrap();
    let mut machine = Machine {
        vars: Vec::new(),
        fuel: 200_000,
    };
    match machine.block(&program.functions[0].body) {
        Flow::Return(n) => n,
        flow => panic!("main ended with {flow:?}"),
    }
}

fn nesting(stmts: &[Stmt]) -> usize {
    1 + stmts
        .iter()
        .map(|s| match &s.kind {
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => nesting(then_body).max(nesting(else_body)),
            StmtKind::While { body, .. } => nesting(body),
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                arms.iter().map(|a| nesting(&a.body)).max().unwrap_or(0)
            }
            _ => 0,
        })
        .max()
        .unwrap_or(0)
}

fn body_nesting(body: &str) -> usize {
    nesting(
        &raw(&format!("fn main() -> i64 {{ {body} }}"))
            .unwrap()
            .functions[0]
            .body,
    )
}

#[test]
fn loop_variable_is_a_per_iteration_binding() {
    for (range, trips) in [
        ("0..=2", 3),
        ("0..3", 3),
        ("5..=5", 1),
        ("5..5", 0),
        ("3..=1", 0),
    ] {
        for disturb in [
            "let i: i64 = 100;",
            "let i: i64 = 0 - 100;",
            "i = 100;",
            "i = 0 - 100;",
            "if s >= 0 { i = i + 7; }",
            "let i: bool = true;",
            "i = i + 5; let i: i64 = i + 1; i = i + 1;",
            "for i in 0..2 { i = i + 9; }",
            "let q: i64 = if s > 50 { break; } else { 1 }; i = i + q;",
            "if s > 50 { break; } i = 0 - 9; let i: i64 = 60; if i < s { break; }",
            "while i < 40 dec 40 - i { i = i + 1; }",
        ] {
            let got = run(&format!(
                "let s: i64 = 0; for i in {range} {{ {disturb} s = s + 1; }} ret s;"
            ));
            assert_eq!(got, trips, "{range} {disturb}");
        }
    }
    assert_eq!(
        run("let s: i64 = 0; for i in 1..=4 { s = s + i; i = 9; } ret s;"),
        10
    );
    assert_eq!(
        run("let s: i64 = 0; for i in 1..=4 { s = s + i; let i: i64 = i + 10; s = s + i; } ret s;"),
        60
    );
    assert_eq!(run("let s: i64 = 0; for i in 1..=4 { let q: i64 = if i == 3 { break; } else { i }; i = 50; s = s + q; } ret s;"), 3);
    assert_eq!(
        run("let i: i64 = 2; let s: i64 = 0; for i in i..=4 { s = s + i; } ret s + i;"),
        11
    );
    assert_eq!(run("let s: i64 = 0; for i in 0..=2 { for i in 0..=1 { s = s + 1; } if i == 1 { break; } } ret s;"), 4);
    assert_eq!(
        run("let n: i64 = 2; let s: i64 = 0; for i in 0..=n { n = 0; s = s + 1; } ret s;"),
        3
    );
    assert_eq!(
        run("let s: i64 = 0; for i in 9223372036854775806..=9223372036854775807 { s = s + 1; } ret s;"),
        2
    );
}

#[test]
fn breaks_leave_the_loop_from_every_position() {
    for (body, want) in [
        ("if i == 2 { break; } s = s + 1;", 2),
        ("s = s + 1; if i == 2 { break; }", 3),
        ("if i > 5 { break; } let k: i64 = 2; if i == 2 { s = s + 50; break; } let m: i64 = k; s = s + m;", 54),
        ("if i == 1 { if s > 0 { break; } } else { s = s + 3; } s = s + 1;", 4),
        ("let z: i64 = if i == 2 { break; } else { 5 }; s = s + z;", 10),
        ("if i == 9 { break; } let i: i64 = 1; if s == 2 { break; } s = s + i;", 2),
        ("s = s + 1; break;", 1),
        ("if i == 1 { ret 77; } if i == 3 { break; } s = s + 1;", 77),
    ] {
        assert_eq!(run(&format!("let s: i64 = 0; for i in 0..=4 {{ {body} }} ret s;")), want, "{body}");
    }
}

#[test]
fn long_break_chains_keep_constant_nesting() {
    on_stack(WORKER_STACK, || {
        for link in [
            "if s == 900 { break; } ",
            "if s == 900 { break; } let q: i64 = s; ",
            "if s == 900 { s = 0; } else { if s == 901 { break; } } let q: i64 = s; ",
        ] {
            let chain = |n: usize| {
                format!(
                    "let s: i64 = 0; for i in 0..=3 {{ {} s = s + 1; }} ret s;",
                    link.repeat(n)
                )
            };
            assert_eq!(
                body_nesting(&chain(2000)),
                body_nesting(&chain(100)),
                "{link}"
            );
            for n in [1, 10, 70, 80, 2000] {
                let nested = body_nesting(&chain(n));
                assert!(nested <= 82, "{link} x{n}: {nested}");
            }
            assert_eq!(run(&chain(300)), 4, "{link}");
        }
        let hit = format!(
            "let s: i64 = 0; for i in 0..=9 {{ {} s = s + 1; }} ret s;",
            "if i == 6 { break; } let q: i64 = s; ".repeat(300)
        );
        assert_eq!(run(&hit), 6);
        let nested = format!(
            "let s: i64 = 0; {}s = s + 1; {} ret s;",
            "for i in 0..=0 { if s > 9 { break; } ".repeat(15),
            "}".repeat(15)
        );
        assert_eq!(run(&nested), 1);
        let wide = format!(
            "let s: i64 = 0; for i in 0..=1 {{ s = (if i == 9 {{ break; }} else {{ 1 }}){}; }} ret s;",
            " + 1".repeat(2000)
        );
        assert_eq!(run(&wide), 2001);
    });
}

fn user_loops<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a Stmt>) {
    for s in stmts {
        match &s.kind {
            StmtKind::While { body, .. } => {
                out.push(s);
                user_loops(body, out);
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                user_loops(then_body, out);
                user_loops(else_body, out);
            }
            _ => {}
        }
    }
}

#[test]
fn loop_obligations_name_the_users_variable() {
    for range in ["0..n", "0..=n"] {
        for body in [
            "s = s + 1;",
            "i = 9;",
            "if s > 0 { i = i + 3; }",
            "let i: i64 = 7; s = s + i;",
            "let i: bool = true;",
            "i = 4; let i: i64 = i; i = i + 1;",
            "if s > 4 { break; } s = s + 1;",
            "if s > 4 { break; } i = 2; let i: i64 = 3;",
            "let q: i64 = if s > 4 { break; } else { 1 }; i = q;",
            "let q: i64 = match s { 1 => { i = 5; 1 } _ => { 2 } };",
            "for i in 0..3 { s = s + i; }",
            "while s > 0 dec s { i = 0; s = s - 1; }",
        ] {
            let src = format!("fn f(n: i64, s: i64) {{ for i in {range} inv s <= i && g(i, h.i) > 0 inv i + 1 > 0 {{ {body} }} }}");
            let program = raw(&src).unwrap();
            let mut loops = Vec::new();
            user_loops(&program.functions[0].body, &mut loops);
            let StmtKind::While {
                invariants,
                decreases,
                body: lowered,
                ..
            } = &loops[0].kind
            else {
                panic!()
            };
            let shown: Vec<String> = invariants
                .iter()
                .chain(decreases)
                .map(Expr::to_source)
                .collect();
            assert!(
                shown
                    .iter()
                    .any(|text| text == "((s <= i) && (g(i, h.i) > 0))"),
                "{range} {body}: {shown:?}"
            );
            assert!(
                shown.iter().any(|text| text == "((i + 1) > 0)"),
                "{range} {body}: {shown:?}"
            );
            assert!(
                shown.iter().any(|text| text == "(i <= __for_hi_0)"),
                "{range} {body}: {shown:?}"
            );
            assert!(
                shown.iter().any(|text| text == "(__for_hi_0 - i)"),
                "{range} {body}: {shown:?}"
            );
            assert!(
                shown.iter().all(|text| !text.contains("__for_at")),
                "{range} {body}: {shown:?}"
            );
            let StmtKind::Assign { name, value } = &lowered.last().unwrap().kind else {
                panic!()
            };
            assert_eq!(
                (name.as_str(), value.to_source()),
                ("i", "(i + 1)".into()),
                "{range} {body}"
            );
        }
    }
}

#[test]
fn a_shadowing_binding_is_told_apart_from_the_loop_variable() {
    let src = "fn f(n: i64) { for i in 0..n { let a: i64 = i; let i: i64 { v > i } = i + 1; let z: i64 { v > i } = if a > i { i } else { let i: i64 = 2; i }; i = z; x[i] = i; } }";
    let program = raw(src).unwrap();
    let mut loops = Vec::new();
    user_loops(&program.functions[0].body, &mut loops);
    let StmtKind::While { body, .. } = &loops[0].kind else {
        panic!()
    };
    let [first, inner, choice, set, store, step] = body.as_slice() else {
        panic!("{body:?}")
    };
    assert!(matches!(&first.kind, StmtKind::Let { value, .. } if value.to_source() == "i"));
    let StmtKind::Let {
        name,
        refinement: Some(own),
        value,
        ..
    } = &inner.kind
    else {
        panic!()
    };
    assert_eq!(
        (name.as_str(), own.to_source(), value.to_source()),
        ("i~0", "(v > i~0)".into(), "(i + 1)".into())
    );
    let StmtKind::Let {
        refinement: Some(other),
        value,
        ..
    } = &choice.kind
    else {
        panic!()
    };
    assert_eq!(other.to_source(), "(v > i~0)");
    let ExprKind::IfExpr {
        cond,
        then_body,
        else_body,
    } = &value.kind
    else {
        panic!()
    };
    assert_eq!(cond.to_source(), "(a > i~0)");
    assert!(matches!(&then_body[0].kind, StmtKind::Expr(e) if e.to_source() == "i~0"));
    assert!(matches!(&else_body[1].kind, StmtKind::Expr(e) if e.to_source() == "i"));
    assert!(matches!(&set.kind, StmtKind::Assign { name, .. } if name == "i~0"));
    assert!(
        matches!(&store.kind, StmtKind::IndexAssign { index, value, .. }
        if index.to_source() == "i~0" && value.to_source() == "i~0")
    );
    assert!(matches!(&step.kind, StmtKind::Assign { name, .. } if name == "i"));
}

const LADDER: &str = "1 || 1 && 1 | 1 ^ 1 & 1 == 1 << 1 + 1 * ";

#[test]
fn every_depth_limit_fits_half_a_worker_stack() {
    let expr = |open: &str, close: &str, prefix: &str| {
        let (open, close) = (format!("{prefix}{open}").repeat(4_000), close.repeat(4_000));
        format!("struct S {{ a: i64 }} enum O<T> {{ N, V(T) }} fn g<T>(x: i64) -> i64 {{ ret x }} fn f(a: i64) {{ let z = {open}1{close}; }}")
    };
    let mut inputs = Vec::new();
    for (open, close) in [
        ("(", ")"),
        ("a[", "]"),
        ("g(", ")"),
        ("g<i64>(", ")"),
        ("a.m(", ")"),
        ("[", "]"),
        ("[", "; 2]"),
        ("S { a: ", " }"),
        ("O<i64>::V(", ")"),
        ("dep::O::V(", ")"),
        (".V(", ")"),
        ("if a > 0 { ", " } else { 1 }"),
        ("match a { _ => { ", " } }"),
        ("match a { _ => ", ", }"),
        ("match a { _ => { let q: i64 = ", "; q } }"),
        ("match a { _ => { x[1] = ", "; 1 } }"),
    ] {
        inputs.push(expr(open, close, ""));
        inputs.push(expr(open, close, LADDER));
    }
    for (open, close) in [
        ("if a > 0 { ", " }"),
        ("if a > 0 { } else ", ""),
        ("for i in 0..=2 { if i == a { break; } ", " }"),
        (
            "for i in 0..=2 { let q: i64 = if a == i { break; } else { 1 }; i = 3; ",
            " }",
        ),
        ("while a > 0 dec a { ", " }"),
        ("match a { 1 => { ", " } _ => { } }"),
        ("match a { 1 => ", ", _ => { } }"),
        ("let q: i64 = match a { 1 => { ", " 1 } _ => { 2 } };"),
        ("ret match a { 1 => { ", " 1 } _ => { 2 } };"),
    ] {
        inputs.push(format!(
            "fn f(a: i64) {{ {}{} }}",
            open.repeat(4_000),
            close.repeat(4_000)
        ));
    }
    for (open, close) in [("B<", ">"), ("[", "; 1]"), ("Slice<", ">")] {
        let ty = format!("{}i64{}", open.repeat(4_000), close.repeat(4_000));
        inputs.push(format!("struct B<T> {{ v: T }} fn f(a: {ty}) {{ }}"));
    }
    for (token, tail) in [("-", "1"), ("!", "true"), ("a > 0 => ", "true")] {
        inputs.push(format!(
            "fn f(a: i64) req {}{tail} {{ }}",
            token.repeat(4_000)
        ));
    }
    for link in [".b", "[1]", "?", " as i64", ".m()"] {
        inputs.push(format!(
            "fn f(a: i64) {{ let z = a{}; }}",
            link.repeat(4_000)
        ));
    }
    on_stack(WORKER_STACK / 2, move || {
        for src in &inputs {
            let err = raw(src).unwrap_err();
            assert!(
                err.contains("depth exceeds maximum limit"),
                "{err}: {}",
                &src[..120]
            );
        }
    });
}

#[test]
fn iterative_type_walks_agree_with_the_ast() {
    let src =
        "struct B<T> { v: T } struct P<A, C> { a: A, c: C } resource H[Open] const K: i64 = 3; \
               fn f(a: P<B<[i64; K]>, Slice<P<u8, [B<bool>; N]>>>, b: H@Open, c: B<()>) { }";
    let program = raw(src).unwrap();
    for p in &program.functions[0].params {
        assert_eq!(crate::copy::copy_type(&p.ty), p.ty);
        assert_eq!(crate::copy::display_type(&p.ty), p.ty.display());
    }
    let program = raw("struct B<T> { v: T } struct P<A, C> { a: A, c: C } impl P<B<[i64; 2]>, Slice<bool>> { fn m(view self) { } }").unwrap();
    let method = &program.functions[0];
    assert_eq!(
        method.method_of.as_deref(),
        Some("P<B<[i64; 2]>, Slice<bool>>")
    );
    assert_eq!(
        method.name,
        "P__a_19tB__g_11tArr2__3ti64_13tSlice__4tbool__m_m"
    );
}

#[test]
fn copies_are_faithful() {
    let src = "struct S { a: i64 } enum E { A, V(i64) } fn f(x: i64) { \
        let own a: [i64; 2] = [1, x]; let b: i64 { v > 0 } = -x as i64 + g<u8>(1, 2.5) * h.m::<i64>(true)[0]; \
        let c = match x { 1 => { \"s\" } _ => { \"t\" } }; let d = S { a: if !(x > 1) { E::V(1) } else { E::A } }; \
        x = [0; 4][k()?]; y.z = (); y[x] = [0; N]; while x > 0 inv x >= 0 dec x { break; } transition t -> Done; consume t; \
        match x { E::V(q) => { ret q; } _ => { new H@Open; } } }";
    let body = raw(src).unwrap().functions.remove(0).body;
    assert_eq!(
        format!("{:?}", crate::copy::copy_block(&body)),
        format!("{body:?}")
    );
}

#[test]
fn the_longest_accepted_chains_fit_half_a_worker_stack() {
    let chain = |head: &str, n: usize| format!("{head}{}", format!(" + {head}").repeat(n));
    let sources = [
        format!("fn f(a: i64) {{ let z = {}; }}", chain("a", 2_048)),
        format!("const K: i64 = {};", chain("1", 2_048)),
        format!("type P = i64 {{ {} > 0 }} fn f(a: P, b: P) -> P {{ ret a; }}", chain("v", 2_000)),
        format!("fn f(a: i64) {{ let z = if {} > 0 {{ 1 }} else {{ 2 }}; }}", chain("a", 2_000)),
        format!("fn f(a: i64) -> i64 {{ ret match a {{ _ => {{ match {} {{ _ => 1 }} }} }}; }}", chain("a", 2_000)),
        format!("fn f(a: i64) {{ let z = {}{}{}; }}", "(".repeat(40), chain("a", 2_000), ")".repeat(40)),
        format!(
            "fn f(a: i64) {{ for i in 0..=2 inv {0} > 0 inv g(if a > 0 {{ {0} }} else {{ 1 }}) > 0 {{ if {0} > 1 {{ break; }} let q: i64 = if {0} > 0 {{ break; }} else {{ {0} }}; i = {0}; let i: i64 = {0}; }} }}",
            chain("i", 2_000)
        ),
        format!("fn f(a: i64) {{ for i in 0..=2 {{ x[{0}] = {0}; if {0} > 0 {{ break; }} y.z = {0}; }} }}", chain("i", 2_000)),
    ];
    on_stack(WORKER_STACK / 2, move || {
        for src in &sources {
            raw(src).unwrap_or_else(|e| panic!("{e}: {}", &src[..60]));
        }
        let nested = |wrap: &str| {
            let mut src = String::from("struct B<T> { v: T }\ntype T0 = i64;\n");
            for i in 1..=2_047 {
                src.push_str(&format!(
                    "type T{i} = {};\n",
                    wrap.replace('@', &format!("T{}", i - 1))
                ));
            }
            src + "fn f(a: B<T2047>) { let q: T2047 = g<T2047>(a); let r = B<T2047> { v: a }; } fn g<T>(x: T) { } \
                   impl T2047 { fn m(view self, o: Self) -> Self { let q: Self = o; ret q; } } drop B<T>(self) { }"
        };
        for wrap in ["[@; 1]", "[@; N]", "Slice<@>", "B<@>"] {
            raw(&nested(wrap)).unwrap_or_else(|e| panic!("{wrap}: {e}"));
        }
    });
}

#[test]
fn leading_double_underscore_is_reserved_everywhere() {
    for src in [
        "const __if_0: i64 = 100;",
        "fn f() -> i64 { let y: i64 { v >= __if_0 } = 1; ret y; }",
        "fn f() { while true inv __eval_0 == 1 { } }",
        "fn f() -> i64 { let __x: i64 = 1; ret 0; }",
        "fn f() -> i64 { ret __iface; }",
        "fn f() -> i64 { ret __g(1); }",
        "fn f() -> i64 { ret a::__g(1); }",
        "fn f(__p: i64) { }",
        "fn __f() { }",
        "fn f() { __x = 1; }",
        "fn f() { __x.y = 1; }",
        "fn f() { __x[0] = 1; }",
        "fn f() { a.__y = 1; }",
        "fn f() -> i64 { ret a.__y; }",
        "fn f() -> i64 { ret a.__m(1); }",
        "struct S { __a: i64 }",
        "struct __S { a: i64 }",
        "enum E { __A }",
        "type __T = i64;",
        "fn f(x: __T) { }",
        "fn f<__T>(x: i64) { }",
        "fn f() -> S { ret S { __a: 1 }; }",
        "fn f() eff { __io } { }",
        "use dep::__hidden;",
        "use __dep::x;",
        "fn f() { for __i in 0..3 { } }",
        "fn f(x: E) { match x { .A(__p) => { } } }",
        "resource R [__Open]",
        "fn f() { consume __r; }",
        "extern \"C\" fn __libc();",
        "fn f() { let a: i64 = __; }",
    ] {
        for parsed in [raw(src), syntax(src)] {
            let err = parsed.expect_err(src);
            assert!(
                err.contains("E_RESERVED_IDENT") && err.starts_with("line 1:"),
                "{src}: {err}"
            );
        }
    }
    raw("fn _f(_a: i64, a__b: i64, trailing__: i64) -> i64 { let _ = a__b; ret trailing__; } const S: i64 = 1; fn s() -> Slice<u8> { ret \"__x\"; }").unwrap();
}

fn load(
    file_id: u32,
    src: &str,
    known: &Parser,
    consts: &[(&str, ExprKind)],
) -> (Parser, Result<Program, String>) {
    let mut aliases = HashMap::new();
    for name in ["Pos", "Small", "Id", "Buf"] {
        if let Some(bound) = known.bound_alias(name) {
            aliases.insert(name.to_string(), bound.clone());
        }
    }
    let tokens = tokenize_with_file(src, file_id).unwrap();
    let mut parser =
        Parser::with_known_types_and_file(tokens, aliases, HashSet::new(), HashSet::new(), file_id);
    parser.bind_module_consts(consts.iter().map(|(n, v)| (n.to_string(), v.clone())));
    let parsed = parser.parse_program_raw();
    (parser, parsed)
}

const LIB: &str = "type Pos = i64 { v >= 0 }\nconst LIM: i64 = 10;\ntype Small = Pos { v < LIM }\ntype Id = i64;\ntype Buf = [u8; LIM];";

#[test]
fn a_different_declaration_of_an_imported_name_is_an_error() {
    let none = Parser::new(tokenize("").unwrap());
    let (lib, parsed) = load(1, LIB, &none, &[]);
    parsed.unwrap();
    let lim = [("LIM", lib.bound_const("LIM").unwrap().clone())];
    for (src, name) in [
        ("fn f(i: Pos) { }\ntype Pos = i64 { v > 100 }", "Pos"),
        ("fn f(i: Pos) { }\ntype Pos = i64 { v >= 0 }", "Pos"),
        ("fn f(i: Pos) { }\ntype Pos = i64;", "Pos"),
        ("fn f(i: Id) { }\ntype Id = u8;", "Id"),
        ("fn f(i: Id) { }\ntype Id = i64 { v > 0 }", "Id"),
        ("fn f(i: Buf) { }\ntype Buf = [u8; 11];", "Buf"),
        ("fn f(i: Pos) { }\nstruct Pos { a: i64 }", "Pos"),
        ("fn f(i: Pos) { }\nenum Pos { A }", "Pos"),
        ("fn f() { }\nconst LIM: i64 = 50;", "LIM"),
        ("fn f() { }\nconst LIM: u8 = 10;", "LIM"),
    ] {
        let err = load(0, src, &lib, &lim).1.expect_err(src);
        assert!(
            err.starts_with("line 2:") && err.contains(&format!("'{name}': already declared")),
            "{src}: {err}"
        );
        assert!(err.contains("imported source file"), "{src}: {err}");
    }
    let err = load(0, "type Pos = i64 { v > 100 }", &lib, &[])
        .1
        .unwrap_err();
    assert!(
        err.contains("at line 1:20 of imported source file #1"),
        "{err}"
    );
}

#[test]
fn one_declaration_reached_along_two_paths_is_accepted() {
    let none = Parser::new(tokenize("").unwrap());
    let (lib, _) = load(1, LIB, &none, &[]);
    let lim = [("LIM", lib.bound_const("LIM").unwrap().clone())];
    let (again, parsed) = load(1, LIB, &lib, &lim);
    parsed.unwrap();
    let (left, parsed) = load(2, "fn left(i: Pos) -> Small { ret i; }", &again, &lim);
    parsed.unwrap();
    let main = "fn main(a: Pos, b: Small, c: Buf) { }\nconst OTHER: i64 = LIM + 1;";
    let program = load(0, main, &left, &lim).1.unwrap();
    let params = &program.functions[0].params;
    assert_eq!(
        params[1].refinement.as_ref().unwrap().to_source(),
        "((v >= 0) && (v < 10))"
    );
}

#[test]
fn one_file_defines_each_type_and_const_once() {
    for (src, first) in [
        (
            "type T = i64 { v > 0 }\ntype T = i64 { v > 100 }",
            "at line 1:1",
        ),
        ("type T = i64;\ntype T = i64;", "at line 1:1"),
        ("struct T { a: i64 }\ntype T = i64;", "at line 1:1"),
        ("type T = i64;\nenum T { A }", "at line 1:1"),
        ("struct T { a: i64 }\nstruct T { b: i64 }", "at line 1:1"),
        ("enum T { A }\nstruct T { b: i64 }", "at line 1:1"),
        ("const T: i64 = 1;\nconst T: i64 = 1;", "at line 1:1"),
    ] {
        for parsed in [raw(src), syntax(src)] {
            let err = parsed.expect_err(src);
            assert!(
                err.starts_with("line 2:1: duplicate declaration") && err.ends_with(first),
                "{src}: {err}"
            );
        }
    }
    raw("const T: i64 = 1; type T = i64; fn T() { }").unwrap();
}

#[test]
fn generic_argument_scan_is_iterative_and_linear() {
    on_stack(WORKER_STACK, || {
        for deep in [
            "a<".repeat(12_000),
            format!("a{}", "<[a".repeat(12_000)),
            format!("a<{}", "b, a<".repeat(12_000)),
        ] {
            let err = raw(&format!("fn f(a: i64) -> bool {{ ret {deep}")).unwrap_err();
            assert!(err.starts_with("line 1:"), "{err}");
        }
        let chain = format!("fn f(a: i64) -> bool {{ ret {}a; }}", "a<".repeat(12_000));
        assert!(raw(&chain)
            .unwrap_err()
            .contains("depth exceeds maximum limit"));
        for (open, close) in [("B<", ">"), ("[", "; 1]")] {
            let ty = format!("{}i64{}", open.repeat(12_000), close.repeat(12_000));
            let src = format!("struct B<T> {{ v: T }} fn g<T>() {{ }} fn f() {{ g<{ty}>(); }}");
            assert!(
                raw(&src)
                    .unwrap_err()
                    .contains("nesting depth exceeds maximum limit (48)"),
                "{open}"
            );
        }
        let start = Instant::now();
        let wide = format!(
            "fn f(a: i64, b: i64) {{ g([{}]); }}",
            "a < b, ".repeat(20_000)
        );
        raw(&wide).unwrap();
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "{:?}",
            start.elapsed()
        );
    });
}

#[test]
fn generic_argument_scan_keeps_its_verdicts() {
    let prelude =
        "struct B<T> { v: T } struct P<A, B> { a: A, b: B } fn g<T>(x: i64) -> i64 { ret x }";
    for (src, want) in [
        ("g<B<i64>>(1)", "g::<B<i64>>(1)"),
        ("g<[B<i64>; 4]>(1)", "g::<[B<i64>; 4]>(1)"),
        ("g<P<B<i64>, Slice<u8>>>(1)", "g::<P<B<i64>, Slice<u8>>>(1)"),
        ("(a < b) == (b > (a))", "((a < b) == (b > a))"),
        ("a < b >> 1", "(a < (b >> 1))"),
        ("[a < b, b > (a)]", "[(a < b), (b > a)]"),
    ] {
        let program = raw(&format!(
            "{prelude} fn f(a: i64, b: i64) {{ let z = {src}; }}"
        ))
        .unwrap();
        let StmtKind::Let { value, .. } = &program.functions[1].body[0].kind else {
            panic!()
        };
        assert_eq!(value.to_source(), want, "{src}");
    }
}

#[test]
fn alias_chains_and_expansion_are_bounded() {
    on_stack(WORKER_STACK, || {
        for (wrap, want) in [("[@; 1]", "nesting depth"), ("Slice<@>", "nesting depth")] {
            let mut src = String::from("type T0 = i64;\n");
            for i in 1..3000 {
                src.push_str(&format!(
                    "type T{i} = {};\n",
                    wrap.replace('@', &format!("T{}", i - 1))
                ));
            }
            let err = raw(&src).unwrap_err();
            assert!(err.contains(want), "{err}");
        }
        let mut src = String::from("struct P<A, B> { a: A, b: B }\ntype T0 = i64;\n");
        for i in 1..64 {
            src.push_str(&format!("type T{i} = P<T{0}, T{0}>;\n", i - 1));
        }
        assert!(raw(&src).unwrap_err().contains("expanded size"));
    });
}

fn index_tower(prefix: &str, depth: usize) -> String {
    let leaf = format!("[{}][0]", vec!["1"; 500].join(","));
    let mut expr = leaf;
    for _ in 0..depth {
        expr = format!("if c {{ {prefix}x[{expr}] }} else {{ 0 }}");
    }
    format!("fn f(x: Slice<i64>, c: bool) -> i64 {{ {prefix}x[{expr}]; ret 0; }}")
}

#[test]
fn index_statements_parse_their_subtree_once() {
    let start = Instant::now();
    for depth in [12, 14] {
        raw(&index_tower("", depth)).unwrap();
    }
    assert!(
        start.elapsed() < Duration::from_secs(2),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn index_statements_and_expressions_agree() {
    for tail in [
        "x[i]",
        "x[i].f",
        "x[i][j]",
        "x[i].m(1)",
        "x[i]?",
        "x[i] - 1",
        "x[i] - 1 * 2 + y",
        "x[i] as u8 as i64 + 1",
        "x[i] == 1 || x[j] == 2",
        "x[i] => y",
        "x[S { a: 1 }.a]",
    ] {
        let program = raw(&format!(
            "struct S {{ a: i64 }} fn f() {{ {tail}; ({tail}); }}"
        ))
        .unwrap();
        let body = &program.functions[0].body;
        let [StmtKind::Expr(bare), StmtKind::Expr(paren)] = [&body[0].kind, &body[1].kind] else {
            panic!("{tail}: {body:?}");
        };
        assert_eq!(bare.to_source(), paren.to_source(), "{tail}");
    }
    let program = raw("fn f() { x[i + 1] = x[i] - 1; x[g(1)][2]; }").unwrap();
    let StmtKind::IndexAssign {
        fields: _,
        array,
        index,
        value,
    } = &program.functions[0].body[0].kind
    else {
        panic!()
    };
    assert_eq!(
        (array.as_str(), index.to_source(), value.to_source()),
        ("x", "(i + 1)".into(), "(x[i] - 1)".into())
    );
    assert!(raw("fn f() { x[; }").unwrap_err().starts_with("line 1:12"));
    assert_eq!(
        raw("fn f() { x[1 = 2; }").unwrap_err(),
        "line 1:14: expected ']', found '='"
    );
    let deep = format!("fn f() {{ x[{}1{}]; }}", "(".repeat(100), ")".repeat(100));
    assert!(raw(&deep).unwrap_err().contains("nesting depth exceeds"));
}

fn folded(consts: &str, name: &str) -> ExprKind {
    let mut parser = Parser::new(tokenize(consts).unwrap());
    parser.parse_program_raw().unwrap();
    match parser.bound_const(name).unwrap() {
        ExprKind::Cast(inner, _) => inner.kind.clone(),
        other => other.clone(),
    }
}

#[test]
fn float_constants_fold_in_their_operand_type() {
    let decls = "const A: f32 = 0.7; const B: f32 = 10.0; type Real = f32; const R: Real = 0.7; const BIG: f32 = 16777216.0; const ONE: f32 = 1.0; const D: f64 = 0.7; const N: i64 = 16777217;";
    let (a, b) = (
        std::hint::black_box(0.7_f32),
        std::hint::black_box(10.0_f32),
    );
    for (expr, want) in [
        ("(A * B) as i64", (a * b) as i64),
        ("(B * A) as i64", 7),
        ("(R * B) as i64", 7),
        ("(A * 10.0) as i64", 7),
        ("(-A * B) as i64", -7),
        ("(BIG + ONE + ONE) as i64", 16_777_216),
        ("(BIG + (ONE + ONE)) as i64", 16_777_218),
        ("(BIG + 1.0 + 1.0) as i64", 16_777_216),
        ("(N as f32) as i64", 16_777_216),
        ("(9007199791611905 as f32) as i64", 9_007_200_328_482_816),
        (
            "(0.7 * 10.0) as i64",
            (std::hint::black_box(0.7_f64) * 10.0) as i64,
        ),
        (
            "(D * 10.0) as i64",
            (std::hint::black_box(0.7_f64) * 10.0) as i64,
        ),
        ("(16777216.0 + 1.0 + 1.0) as i64", 16_777_218),
        ("((A as f64) * 10.0) as i64", (f64::from(a) * 10.0) as i64),
    ] {
        let value = folded(&format!("{decls} const X: i64 = {expr};"), "X");
        assert!(
            matches!(value, ExprKind::Int(n) if n == want),
            "{expr}: {value:?} != {want}"
        );
    }
    for (expr, want) in [
        ("ONE / B", 1.0_f32 / b),
        ("0.1 + 0.2", (0.1_f64 + 0.2_f64) as f32),
    ] {
        let value = folded(&format!("{decls} const X: f32 = {expr};"), "X");
        assert!(
            matches!(value, ExprKind::Float(bits) if bits == f64::from(want).to_bits()),
            "{expr}: {value:?}"
        );
    }
    for (expr, want) in [
        ("A == 0.7", true),
        ("D == 0.7", true),
        ("A * B == 7.0", true),
        ("A * B > 6.9999999", false),
    ] {
        let value = folded(&format!("{decls} const X: bool = {expr};"), "X");
        assert!(
            matches!(value, ExprKind::Bool(got) if got == want),
            "{expr}: {value:?}"
        );
    }
}

#[test]
fn reversed_const_chains_parse_each_initializer_once() {
    let mut src = String::new();
    let noise = " + 0".repeat(200);
    for i in 0..400 {
        src.push_str(&format!("const C{i}: i64 = C{} + 1{noise};\n", i + 1));
    }
    src.push_str("const C400: i64 = 1;\n");
    let start = Instant::now();
    assert!(matches!(folded(&src, "C0"), ExprKind::Int(401)));
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn syntax_mode_accepts_names_only_resolution_can_know() {
    for src in [
        "import \"shapes.word\"\n\nfn area(view r: Rect) -> i64 {\n    ret r.w;\n}",
        "fn f() -> Rect { let r = Rect { w: 1, h: g(Rect { w: 2 }) }; ret r; }",
        "fn f(a: Map<Key, Slice<Val>>, b: dep::Rect, c: [Rect; dep::N]) -> Option<Rect> { ret Option<Rect>::None; }",
        "type Small = i64 { v < LIM } fn f(x: Small) { }",
        "type Mine = Imported; fn f(x: Mine) -> Mine { ret x; }",
        "type Odd = Imported { v > LIM } fn f(a: Odd) { }",
        "fn f(x: i64, y: i64) -> bool { ret g(x as Meters < y, x > (y)); }",
        "fn f(x: i64) -> i64 { ret x as dep::Meters as i64; }",
        "impl Shape for Rect { fn area(view self) -> i64 { ret self.w; } }",
        "drop Rect(self) { }",
        "fn f(own h: Handle@Open) { transition h -> Closed; consume h; }",
        "fn f() { let p = Pair<A, B>(1); let q = Pair<A, B> { a: 1 }; }",
    ] {
        syntax(src).unwrap_or_else(|e| panic!("{src}: {e}"));
    }
    let program = syntax("fn area(view r: Rect, o: Opt<Rect>) { }").unwrap();
    assert_eq!(
        program.functions[0].params[0].ty,
        Type::Struct("Rect".into())
    );
    assert!(
        matches!(&program.functions[0].params[1].ty, Type::Generic { name, .. } if name == "Opt")
    );
    for src in [
        "fn f(r: Rect) { }",
        "type Small = i64 { v < LIM }",
        "fn f() { let r = Rect { w: 1 }; }",
    ] {
        assert!(raw(src).is_err(), "{src}");
    }
}

#[test]
fn syntax_mode_still_rejects_real_errors() {
    let deep = format!(
        "fn f() -> i64 {{ ret {}1{}; }}",
        "(".repeat(60),
        ")".repeat(60)
    );
    for src in [
        "fn f(r: Rect { }",
        "fn f() { let x = ; }",
        "fn f() -> i64 { ret 1",
        "struct S { a Rect }",
        "fn f(x: Slice<Rect) { }",
        "fn f() { let r = Rect { w 1 }; }",
        "fn f() { let v = 1 as bool; }",
        "type P = i64 { v > 0 } struct S { p: P }",
        "type P = i64 { if v > 0 { true } else { false } }",
        "enum E { A, A }",
        "garbage",
        deep.as_str(),
    ] {
        assert!(syntax(src).is_err(), "{src}");
        assert!(raw(src).is_err(), "{src}");
    }
}

#[test]
fn syntax_mode_accepts_every_std_file() {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "word") {
                out.push(path);
            }
        }
    }
    let std_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let mut files = Vec::new();
    walk(&std_root, &mut files);
    assert!(files
        .iter()
        .any(|f| f.starts_with(std_root.join("word-std"))));
    for file in files {
        let src = std::fs::read_to_string(&file).unwrap();
        syntax(&src).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    }
}

#[test]
fn range_bounds_follow_the_scope_before_the_binding_in_lowered_loops() {
    for name in ["v", "i"] {
        let source = format!(
            "type A = i64{{v >= 0}} fn f() {{
            for {name} in 0..=2 {{
                let {name}: i64{{0..={name}}} = 0
                let j: A{{0..={name}}} = match {name} {{ _ => 0 }}
                break
            }}
        }}"
        );
        let program = raw(&source).unwrap();
        let mut loops = Vec::new();
        user_loops(&program.functions[0].body, &mut loops);
        let StmtKind::While { body, .. } = &loops[0].kind else {
            panic!()
        };
        let StmtKind::Let {
            refinement: Some(own),
            ..
        } = &body[0].kind
        else {
            panic!()
        };
        let StmtKind::LetMatch {
            refinement: Some(next),
            ..
        } = &body[1].kind
        else {
            panic!()
        };
        assert_eq!(own.to_source(), format!("0..={name}"));
        assert_eq!(next.to_source(), format!("((v >= 0) && 0..={name}~0)"));
    }
}

#[test]
fn continue_advances_only_the_target_for_counter() {
    assert_eq!(
        run("let s = 0; for i in 0..5 { if i == 2 { i = 99; continue } s = s + i } ret s"),
        8
    );
    assert_eq!(run("let s = 0; for i in 0..=5 { if i == 4 { break } if i == 1 { let i = 99; continue } s = s + i } ret s"),5);
    assert_eq!(run("let s = 0; for i in 0..=2 { for j in 0..=2 { if j == 1 { continue } s = s + 1 } continue } ret s"),6);
    assert_eq!(run("let s = 0; for i in 1..=3 { let q = if i == 2 { continue } else { i }; s = s + q } ret s"),4);
    assert_eq!(
        run("for i in 9223372036854775806..=9223372036854775807 { continue } ret 3"),
        3
    );
}
