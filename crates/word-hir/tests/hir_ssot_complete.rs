use std::collections::HashMap;
use std::path::{Path, PathBuf};

use word_ast::ast::{Expr, ExprKind, FnDecl, MatchArm, Program, Span, Stmt, StmtKind, Type};
use word_hir::const_eval::fold_named_arrays_in_type;
use word_hir::{
    build_hir, eval_program_consts, DefId, HirCallTarget, HirExprKind, HirFn, HirNodeIndex,
    HirProgram, HirStmtKind, HirTy,
};
use word_ir::layout;

const SINGLE_FILES: [&str; 5] = [
    "examples/verified_showcase.word",
    "examples/v2_1_showcase.word",
    "examples/v3_phase2_showcase.word",
    "examples/http_loopback_demo.word",
    "selfhost/wordc_bootstrap.word",
];
const WORKSPACES: [&str; 2] = ["std/word-std", "std/word-ui"];
const SHOWN: usize = 20;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn parse_file(path: &str) -> Program {
    let src = std::fs::read_to_string(repo().join(path)).unwrap();
    let tokens = word_parse::lexer::tokenize(&src).unwrap();
    word_parse::parser::Parser::new(tokens)
        .parse_program_raw()
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn corpus() -> Vec<(String, Program)> {
    let mut out: Vec<(String, Program)> = SINGLE_FILES
        .iter()
        .map(|p| (p.to_string(), parse_file(p)))
        .collect();
    for workspace in WORKSPACES {
        let dir = repo().join(workspace);
        let std_root = word_pkg::find_std_root(&dir, None);
        let ws =
            word_pkg::ResolvedWorkspace::load_for_target(&dir, "linux-x64", std_root.as_deref())
                .unwrap_or_else(|e| panic!("{workspace}: {e:?}"));
        for (name, rc) in &ws.crates {
            out.push((
                format!("{workspace}:{name}:verify"),
                rc.verify_program.clone(),
            ));
            let linked = ws
                .linked_program(name, "linux-x64")
                .unwrap_or_else(|e| panic!("{workspace}:{name}: {e:?}"));
            assert!(rc.resolved_program.functions.len() <= linked.functions.len());
            out.push((format!("{workspace}:{name}:resolved+deps"), linked));
        }
    }
    out
}

fn mono(label: &str, program: &Program) -> Program {
    word_mono::elaborate_program(program).unwrap_or_else(|e| panic!("{label}: {e}"))
}

fn completeness(label: &str, hir: &HirProgram) -> Option<String> {
    let issues = hir.validate_complete().err()?;
    let lines: Vec<String> = issues
        .iter()
        .take(SHOWN)
        .map(|i| {
            format!(
                "  [{:?}] {}::{} {}:{} {}",
                i.kind, i.owner_crate, i.function, i.span.line, i.span.col, i.detail
            )
        })
        .collect();
    Some(format!(
        "{label}: {} issues (opaque {}, unknown {}, unresolved {})\n{}",
        issues.len(),
        hir.count_opaque_nodes(),
        hir.count_unknown_types(),
        hir.count_unresolved_calls(),
        lines.join("\n")
    ))
}

#[derive(Default)]
struct Ast<'a> {
    exprs: Vec<&'a Expr>,
    lets: Vec<(&'a Stmt, &'a Type)>,
}

impl<'a> Ast<'a> {
    fn block(&mut self, stmts: &'a [Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn arms(&mut self, arms: &'a [MatchArm]) {
        for arm in arms {
            if let Some(p) = &arm.pattern {
                self.expr(p);
            }
            self.block(&arm.body);
        }
    }

    fn stmt(&mut self, s: &'a Stmt) {
        match &s.kind {
            StmtKind::GhostLet { ty, value, .. } => {
                self.lets.push((s, ty));
                self.expr(value);
            }
            StmtKind::Let {
                ty,
                refinement,
                value,
                ..
            } => {
                self.lets.push((s, ty));
                refinement.iter().for_each(|e| self.expr(e));
                self.expr(value);
            }
            StmtKind::LetMatch {
                ty,
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                self.lets.push((s, ty));
                refinement.iter().for_each(|e| self.expr(e));
                self.expr(scrutinee);
                self.arms(arms);
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                self.expr(value)
            }
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                self.expr(index);
                self.expr(value);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body);
                self.block(else_body);
            }
            StmtKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                self.block(test_prefix);
                self.expr(cond);
                invariants.iter().for_each(|e| self.expr(e));
                decreases.iter().for_each(|e| self.expr(e));
                self.block(body);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => self.expr(e),
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }

    fn expr(&mut self, e: &'a Expr) {
        self.exprs.push(e);
        match &e.kind {
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => {
                for term in [lower, upper, body] {
                    self.expr(term);
                }
            }
            ExprKind::Int(_)
            | ExprKind::RefSubject(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => {}
            ExprKind::Closure(c) => match &c.body {
                word_ast::ClosureBody::Expr(e) => self.expr(e),
                word_ast::ClosureBody::Block(body) => self.block(body),
            },
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::Try(x) => self.expr(x),
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                self.expr(l);
                self.expr(r);
            }
            ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
                args.iter().for_each(|a| self.expr(a))
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                args.iter().for_each(|a| self.expr(a));
            }
            ExprKind::StructLit { fields, .. } => fields.iter().for_each(|(_, v)| self.expr(v)),
            ExprKind::EnumVariant { payload, .. } => payload.iter().for_each(|p| self.expr(p)),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body);
                self.block(else_body);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
        }
    }

    fn function(f: &'a FnDecl) -> Self {
        let mut ast = Ast::default();
        f.params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(&f.requires)
            .chain(&f.ensures)
            .chain(&f.decreases)
            .chain(&f.ret_refinement)
            .for_each(|e| ast.expr(e));
        ast.block(&f.body);
        ast
    }
}

fn anchoring(label: &str, program: &Program, hir: &HirProgram) -> Option<String> {
    let mut problems = Vec::new();
    assert_eq!(program.functions.len(), hir.fns.len(), "{label}");
    assert_eq!(program.drops.len(), hir.drops.len(), "{label}");
    for (decl, f) in program.functions.iter().zip(&hir.fns) {
        match HirNodeIndex::for_fn(decl, f) {
            Ok(index) => {
                for (i, e) in Ast::function(decl).exprs.into_iter().enumerate() {
                    if index.expr(word_hir::HirExprId(i)).map(|h| h.span) != Some(e.span) {
                        problems.push(format!(
                            "  {} {}:{} unanchored",
                            decl.name, e.span.line, e.span.col
                        ));
                    }
                }
            }
            Err(e) => problems.push(format!(
                "  {} {}:{} {}",
                decl.name, e.span.line, e.span.col, e.code
            )),
        }
    }
    for (decl, d) in program.drops.iter().zip(&hir.drops) {
        let index = HirNodeIndex::for_drop(decl, d);
        let mut ast = Ast::default();
        ast.block(&decl.body);
        match index {
            Ok(index) => assert!(
                ast.exprs
                    .iter()
                    .map(|e| e.span)
                    .eq(index.expressions().map(|(_, h)| h.span)),
                "{label}"
            ),
            Err(e) => problems.push(format!("  drop {} {}", decl.type_name, e.code)),
        }
    }
    problems.truncate(SHOWN);
    (!problems.is_empty()).then(|| format!("{label}: index\n{}", problems.join("\n")))
}

fn spelled(ty: &Type) -> Type {
    match ty {
        Type::Enum(n) => Type::Struct(n.clone()),
        Type::Array(e, n) => Type::Array(Box::new(spelled(e)), *n),
        Type::Slice(e) => Type::Slice(Box::new(spelled(e))),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(spelled).collect(),
        },
        other => other.clone(),
    }
}

fn untyped_literal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::ArrayLit(elems) => elems.iter().all(untyped_literal),
        ExprKind::ArrayRepeat(v, _) | ExprKind::ArrayRepeatConst(v, _) => untyped_literal(v),
        _ => layout::is_numeric_literal(e),
    }
}

fn shape(ty: &Type) -> Type {
    match ty {
        Type::Array(e, n) => Type::Array(Box::new(shape(e)), *n),
        t if t.is_numeric() => Type::I64,
        other => other.clone(),
    }
}

fn typing(
    label: &str,
    program: &Program,
    hir: &HirProgram,
    checked: &mut [usize; 2],
) -> Option<String> {
    let mut mismatches = Vec::new();
    let report =
        |mismatches: &mut Vec<String>, f: &str, span: Span, what: &str, got: &Type, want: &Type| {
            mismatches.push(format!(
                "  {f} {}:{} {what}: hir `{}` expected `{}`",
                span.line,
                span.col,
                got.display(),
                want.display()
            ));
        };
    let returns: HashMap<DefId, (&FnDecl, &HirFn)> = program
        .functions
        .iter()
        .zip(&hir.fns)
        .map(|(decl, f)| (f.def_id, (decl, f)))
        .collect();
    for (decl, f) in program.functions.iter().zip(&hir.fns) {
        let Ok(index) = HirNodeIndex::for_fn(decl, f) else {
            continue;
        };
        for (e, node) in index.expressions() {
            let got = node.ty.to_ast(&hir.defs);
            match (&e.kind, &node.kind) {
                (ExprKind::ArrayLit(elems), HirExprKind::ArrayLit(typed)) => {
                    let joined = layout::join_element_types(
                        elems
                            .iter()
                            .zip(typed)
                            .map(|(e, t)| (e, Some(t.ty.to_ast(&hir.defs)))),
                    );
                    let Some(joined) = joined else {
                        continue;
                    };
                    checked[0] += 1;
                    let want = Type::Array(Box::new(joined), elems.len());
                    let agrees = if untyped_literal(e) {
                        matches!(got, Type::Slice(_)) || shape(&got) == shape(&want)
                    } else {
                        spelled(&got) == spelled(&want)
                    };
                    if !agrees {
                        report(
                            &mut mismatches,
                            &decl.name,
                            e.span,
                            &e.to_source(),
                            &got,
                            &want,
                        );
                    }
                }
                (
                    ExprKind::Call { .. },
                    HirExprKind::Call {
                        target: HirCallTarget::Direct(id, _),
                        ..
                    },
                ) => {
                    let Some((callee, _)) = returns.get(id) else {
                        continue;
                    };
                    if !callee.type_params.is_empty() {
                        continue;
                    }
                    checked[1] += 1;
                    let want =
                        fold_named_arrays_in_type(&callee.ret_ty, &callee.crate_name, &hir.consts);
                    if spelled(&got) != spelled(&want) {
                        report(
                            &mut mismatches,
                            &decl.name,
                            e.span,
                            &e.to_source(),
                            &got,
                            &want,
                        );
                    }
                }
                _ => {}
            }
        }
        for (s, node) in index.statements() {
            let (StmtKind::GhostLet { ty: declared, .. }
            | StmtKind::Let { ty: declared, .. }
            | StmtKind::LetMatch { ty: declared, .. }) = &s.kind
            else {
                continue;
            };
            if *declared == Type::Infer {
                continue;
            }
            let (HirStmtKind::GhostLet { ty, name, .. }
            | HirStmtKind::Let { ty, name, .. }
            | HirStmtKind::LetMatch { ty, name, .. }) = &node.kind
            else {
                continue;
            };
            let got = ty.to_ast(&hir.defs);
            let want = fold_named_arrays_in_type(declared, &decl.crate_name, &hir.consts);
            if spelled(&got) != spelled(&want) {
                report(&mut mismatches, &decl.name, s.span, name, &got, &want);
            }
        }
    }
    let total = mismatches.len();
    mismatches.truncate(SHOWN);
    (total > 0).then(|| format!("{label}: {total} mismatches\n{}", mismatches.join("\n")))
}

fn declared_types(hir: &HirProgram) -> Vec<&HirTy> {
    let fields = hir
        .structs
        .iter()
        .flat_map(|s| s.fields.iter().map(|f| &f.1));
    let payloads = hir
        .enums
        .iter()
        .flat_map(|e| e.variants.iter().filter_map(|v| v.payload.as_ref()));
    let functions = hir.fns.iter().flat_map(|f| {
        f.locals
            .iter()
            .map(|l| &l.ty)
            .chain(std::iter::once(&f.ret_ty))
    });
    fields.chain(payloads).chain(functions).collect()
}

fn round_trip(label: &str, program: &Program, hir: &HirProgram) -> Option<String> {
    let consts = eval_program_consts(program);
    let mut types = declared_types(hir);
    for (decl, f) in program.functions.iter().zip(&hir.fns) {
        let Ok(index) = HirNodeIndex::for_fn(decl, f) else {
            continue;
        };
        types.extend(index.expressions().map(|(_, e)| &e.ty));
    }
    types.into_iter().find_map(|ty| {
        let back = HirTy::from_ast(&ty.to_ast(&hir.defs), "", &hir.defs, &consts);
        (back.as_ref() != Ok(ty)).then(|| format!("{label}: to_ast round trip {ty:?} -> {back:?}"))
    })
}

fn check(label: &str, program: &Program, failures: &mut Vec<String>) -> HirProgram {
    let hir = build_hir(program);
    failures.extend(completeness(label, &hir));
    failures.extend(anchoring(label, program, &hir));
    hir
}

#[test]
fn corpus_is_complete_anchored_and_typed_consistently() {
    let mut failures = Vec::new();
    let mut checked = [0; 2];
    for (label, program) in corpus() {
        let templates =
            word_mono::elaborate_templates(&program).unwrap_or_else(|e| panic!("{label}: {e}"));
        let generic = check(&label, &templates, &mut failures);
        failures.extend(round_trip(&label, &templates, &generic));
        let concrete = mono(&label, &program);
        let label = format!("{label} [mono]");
        let hir = check(&label, &concrete, &mut failures);
        failures.extend(typing(&label, &concrete, &hir, &mut checked));
        failures.extend(round_trip(&label, &concrete, &hir));
    }
    let total = failures.len();
    failures.truncate(12);
    assert!(total == 0, "{total} failures\n{}", failures.join("\n"));
    assert!(checked.iter().all(|n| *n > 0), "{checked:?}");
}

#[test]
fn rejected_programs_build_without_panicking() {
    for path in [
        "examples/v1_soundness_regressions.word",
        "examples/bug_counterexamples.word",
    ] {
        let program = parse_file(path);
        let hir = build_hir(&program);
        assert_eq!(hir.fns.len(), program.functions.len(), "{path}");
        let _ = hir.validate_complete();
    }
}
