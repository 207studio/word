mod callback;
mod capture;
mod sites;

use std::collections::BTreeSet;

use word_ast::{
    Bound, CallableBound, CallableKind, CallableParam, CallableResult, ClosureBody, ClosureExpr,
    DropInfo, Expr, Ownership, Program, Span, Type,
};

use super::{Builder, Env, Owner};
use crate::hir::HirClosureBody;
use crate::visit::{self, Node};
use crate::{
    canonical_key, eval_program_consts, typeck, Capture, ClosureKey, ClosurePlan, DefKind,
    DefTable, Elaboration, HirCallTarget, HirExpr, HirExprKind, HirStmtKind, HirTy, LocalId,
    StaticApply,
};

type CalleeEffects<'a> = dyn Fn(&str, &word_ast::FnDecl) -> Option<BTreeSet<String>> + 'a;

pub(super) struct Planning<'a> {
    owner: String,
    out: &'a mut Elaboration,
    drops: &'a DropInfo,
    summaries: &'a std::cell::OnceCell<crate::SummaryStore>,
    callee_effects: &'a CalleeEffects<'a>,
    frames: Vec<Frame>,
    next: u32,
}

struct Frame {
    key: ClosureKey,
    first_local: LocalId,
    captures: Vec<Capture>,
    effects: BTreeSet<String>,
    kind: CallableKind,
    moved: bool,
}

impl<'a> Planning<'a> {
    pub(super) fn captures(&self, id: LocalId) -> bool {
        self.frames
            .last()
            .is_some_and(|frame| id < frame.first_local)
    }

    pub(super) fn source(
        f: &word_ast::FnDecl,
        out: &'a mut Elaboration,
        drops: &'a std::cell::OnceCell<DropInfo>,
        summaries: &'a std::cell::OnceCell<crate::SummaryStore>,
        program: &Program,
    ) -> Option<Box<Self>> {
        if !sites::present(&f.body)
            && !f
                .type_bounds
                .iter()
                .any(|(_, bs)| bs.iter().any(|b| b.callable().is_some()))
        {
            return None;
        }
        Some(Box::new(Self {
            owner: canonical_key(&f.crate_name, &f.name),
            out,
            drops: drops.get_or_init(|| DropInfo::new(program)),
            summaries,
            callee_effects: &|_, _| None,
            frames: Vec::new(),
            next: 0,
        }))
    }

    pub(super) fn argument_offsets(&self, args: &[&Expr]) -> Vec<u32> {
        sites::arguments(args, self.next)
    }

    pub(super) fn seek(&mut self, ordinal: u32) {
        self.next = ordinal;
    }

    fn enter(&mut self, first_local: LocalId, c: &ClosureExpr, params: &[String]) {
        let mut path = self
            .frames
            .last()
            .map(|f| f.key.lexical_path.clone())
            .unwrap_or_default();
        path.push(std::mem::take(&mut self.next));
        self.frames.push(Frame {
            key: ClosureKey {
                owner_template: self.owner.clone(),
                lexical_path: path,
                outer_substitution: params.iter().cloned().map(Type::TypeParam).collect(),
            },
            first_local,
            captures: Vec::new(),
            effects: BTreeSet::new(),
            kind: CallableKind::Fn,
            moved: c.move_kw,
        });
    }

    fn local(&self, id: LocalId) -> Option<&ClosurePlan> {
        let key = self.out.locals.get(&(self.owner.clone(), id))?;
        self.out.closures.get(key)
    }
}

pub fn plan_closures(program: &Program) -> Result<Elaboration, String> {
    plan_closures_with_effects(program, &|_, _| None)
}

pub fn plan_closures_with_effects(
    program: &Program,
    callee_effects: &CalleeEffects<'_>,
) -> Result<Elaboration, String> {
    let mut issues = Vec::new();
    let plans = collect_closure_plans(program, callee_effects, &mut issues);
    issues.into_iter().next().map_or(Ok(plans), Err)
}

pub fn collect_closure_plans(
    program: &Program,
    callee_effects: &CalleeEffects<'_>,
    issues: &mut Vec<String>,
) -> Elaboration {
    let mut out = Elaboration::default();
    let sites = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(i, f)| sites::present(&f.body).then_some(i))
        .collect::<Vec<_>>();
    if sites.is_empty() {
        return out;
    }
    let mut errors = Vec::new();
    let mut env = Env::declare(
        program,
        DefTable::from_program(program),
        eval_program_consts(program),
        &mut errors,
    );
    env.declare_functions(&mut errors);
    let drops = DropInfo::new(program);
    let summaries = std::cell::OnceCell::new();
    let defs = env.defs.ids_of_kind(DefKind::Fn);
    for index in sites {
        let f = &program.functions[index];
        let def = defs[index];
        let mut builder = Builder::new(&env, Owner::function(f, def));
        builder.check_declaration(f);
        builder.params(&f.params);
        builder.ret_ty = builder.ty(&f.ret_ty, f.span);
        builder.planning = Some(Box::new(Planning {
            owner: canonical_key(&f.crate_name, &f.name),
            out: &mut out,
            drops: &drops,
            summaries: &summaries,
            callee_effects,
            frames: Vec::new(),
            next: 0,
        }));
        builder.block(&f.body, None);
        for err in builder
            .errors
            .into_iter()
            .filter(|e| e.code == "E_CLOSURE_INFER" || e.code.starts_with("E_PROOF"))
        {
            issues.push(format!(
                "line {}:{}: {}: {} in {} [file_id={}]",
                err.span.line,
                err.span.col,
                err.code,
                err.message,
                canonical_key(&f.crate_name, &f.name),
                err.span.file_id
            ));
        }
    }
    out.applies
        .sort_by_key(|a| (a.origin.file_id, a.origin.line, a.origin.col));
    out
}

fn callable<'a>(bounds: &'a [(String, Vec<Bound>)], ty: &HirTy) -> Option<&'a CallableBound> {
    let HirTy::TypeParam(name) = ty else {
        return None;
    };
    let mut matches = bounds
        .iter()
        .filter(|(n, _)| n == name)
        .flat_map(|(_, bs)| bs)
        .filter_map(Bound::callable);
    let sig = matches.next()?;
    matches.next().is_none().then_some(sig)
}

impl Builder<'_, '_> {
    pub(super) fn infer_error(&mut self, span: Span, message: impl Into<String>) {
        self.error("E_CLOSURE_INFER", span, message.into());
    }

    fn closure_mismatch(&mut self, span: Span, context: &str, expected: &HirTy, actual: &HirTy) {
        self.infer_error(
            span,
            format!(
                "{context}: expected `{}`, found `{}`",
                expected.diagnostic_name(&self.env.defs),
                actual.diagnostic_name(&self.env.defs),
            ),
        );
    }

    fn local_callable(&self, name: &str) -> Option<(&CallableBound, Option<&ClosurePlan>)> {
        let local = self.locals.lookup(name)?;
        if let Some(plan) = self.planning.as_ref()?.local(local.id) {
            return Some((&plan.signature, Some(plan)));
        }
        Some((callable(self.bounds, &local.ty)?, None))
    }

    pub(super) fn local_call(
        &mut self,
        name: &str,
        args: &[&Expr],
        span: Span,
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let Some((sig, plan)) = self.local_callable(name) else {
            if self.planning.is_some() {
                self.infer_error(span, format!("local `{name}` is not callable"));
            }
            let values = args.iter().map(|a| self.expr(a, None)).collect();
            let target = HirCallTarget::Unresolved(name.to_owned(), Vec::new());
            return (target, values, typeck::unknown(name));
        };
        let sig = sig.clone();
        let plan = plan.cloned();
        let callee = self.locals.lookup(name).unwrap().id;
        let state = self.planning.as_mut().unwrap();
        if let Some(plan) = plan {
            state.out.applies.push(StaticApply {
                key: plan.key,
                origin: span,
            });
            if let Some(frame) = state.frames.last_mut() {
                frame.effects.extend(plan.effects);
                if callee < frame.first_local {
                    frame.kind = frame.kind.max(plan.call_kind);
                    for capture in plan.captures {
                        frame.inherit(capture, state.drops);
                    }
                }
            }
        } else if let Some(frame) = state.frames.last_mut() {
            frame.effects.extend(sig.allowed_effects);
            if callee < frame.first_local {
                frame.kind = frame.kind.max(sig.kind);
            }
        }
        let nested = !state.frames.is_empty();
        let values = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let want = sig.inputs.get(i).map(|p| self.ty(&p.ty, span));
                self.expr(a, want.as_ref())
            })
            .collect::<Vec<_>>();
        if nested {
            for (arg, param) in values.iter().zip(&sig.inputs) {
                if matches!(param.ownership, Ownership::Own | Ownership::Inout) {
                    self.capture_expr(arg, param.ownership);
                }
            }
        }
        (
            HirCallTarget::Static(callee),
            values,
            self.ty(&sig.result.ty, span),
        )
    }

    fn closure_type(
        &mut self,
        hint: Option<&Type>,
        expected: Option<&Type>,
        span: Span,
    ) -> Option<HirTy> {
        let explicit = hint.map(|t| self.ty(t, span));
        let inferred = expected
            .filter(|t| **t != Type::Infer)
            .map(|t| self.ty(t, span));
        if let (Some(x), Some(y)) = (&explicit, &inferred) {
            if x != y {
                self.closure_mismatch(
                    span,
                    "closure annotation conflicts with the expected signature",
                    y,
                    x,
                );
            }
        }
        explicit.or(inferred)
    }

    pub(super) fn closure_value(
        &mut self,
        c: &ClosureExpr,
        expected: Option<&CallableBound>,
        local: Option<LocalId>,
    ) -> (HirExpr, CallableBound) {
        if self.site != super::proof::Site::Runtime {
            self.error(
                "E_PROOF_PURITY",
                c.origin,
                "closures are not allowed in proof expressions".into(),
            );
        }
        let mark = self.locals.mark();
        self.planning
            .as_mut()
            .unwrap()
            .enter(self.locals.next_id(), c, self.type_params);
        if expected.is_some_and(|sig| sig.inputs.len() != c.params.len()) {
            self.infer_error(c.origin, "closure arity does not match callable bound");
        }
        let mut inputs = Vec::new();
        let mut names = BTreeSet::new();
        for (i, p) in c.params.iter().enumerate() {
            let want = expected.and_then(|s| s.inputs.get(i));
            let ty = self
                .closure_type(p.ty.as_ref(), want.map(|w| &w.ty), p.origin)
                .unwrap_or_else(|| typeck::unknown(&p.name));
            if typeck::is_unknown(&ty) {
                self.infer_error(p.origin, format!("annotate closure parameter `{}`", p.name));
            }
            if !names.insert(&p.name) {
                self.infer_error(
                    p.origin,
                    format!("duplicate closure parameter `{}`", p.name),
                );
            }
            inputs.push(CallableParam {
                ty: ty.to_ast_in(&self.env.defs, self.crate_name),
                ownership: if p.ownership == Ownership::Copy {
                    want.map_or(p.ownership, |w| w.ownership)
                } else {
                    p.ownership
                },
                refinement: p.refinement.or_else(|| want.and_then(|w| w.refinement)),
            });
            self.locals.declare(&p.name, ty, p.origin);
        }
        let want = self.closure_type(
            c.result_hint.as_ref().map(|h| &h.ty),
            expected.map(|s| &s.result.ty),
            c.origin,
        );
        let outer = std::mem::replace(
            &mut self.ret_ty,
            want.clone()
                .unwrap_or_else(|| typeck::unknown("closure result")),
        );
        let (ty, body) = self.closure_body(c, want.as_ref());
        self.ret_ty = outer;
        self.locals.release(mark);
        let result = CallableResult {
            ty: ty.to_ast_in(&self.env.defs, self.crate_name),
            refinement: c
                .result_hint
                .as_ref()
                .and_then(|r| r.refinement)
                .or_else(|| expected.and_then(|s| s.result.refinement)),
        };
        let state = self.planning.as_mut().unwrap();
        let mut frame = state.frames.pop().unwrap();
        state.next = frame.key.lexical_path.last().expect("closure path") + 1;
        frame.normalize();
        if let Some(parent) = state.frames.last_mut() {
            for capture in &frame.captures {
                parent.inherit(capture.clone(), state.drops);
            }
        }
        let key = frame.key;
        let signature = CallableBound {
            inputs,
            result,
            span: c.origin,
            kind: expected.map_or(frame.kind, |s| s.kind),
            allowed_effects: expected.map_or_else(
                || frame.effects.iter().cloned().collect(),
                |s| s.allowed_effects.clone(),
            ),
        };
        let path = key
            .lexical_path
            .iter()
            .map(u32::to_string)
            .collect::<Vec<_>>()
            .join("_");
        let plan = ClosurePlan {
            origin: c.origin,
            key: key.clone(),
            signature: signature.clone(),
            captures: frame.captures,
            call_kind: frame.kind,
            effects: frame.effects.into_iter().collect(),
            body_definition: format!("{}__closure_{}", state.owner, path),
        };
        if let Some(id) = local {
            state
                .out
                .locals
                .insert((state.owner.clone(), id), key.clone());
        }
        let ty = HirTy::TypeParam(format!("${}", plan.body_definition));
        state.out.closures.insert(key, plan.clone());
        if plan
            .captures
            .iter()
            .any(|c| self.ghosts.contains(&c.source.root))
        {
            self.error(
                "E_PROOF_ESCAPE",
                c.origin,
                "a closure cannot capture a proof binding".into(),
            );
        }
        (
            HirExpr {
                kind: HirExprKind::Closure {
                    plan: Box::new(plan),
                    body,
                },
                ty,
                span: c.origin,
            },
            signature,
        )
    }

    fn closure_body(&mut self, c: &ClosureExpr, want: Option<&HirTy>) -> (HirTy, HirClosureBody) {
        let mut exits = Vec::new();
        let body = match &c.body {
            ClosureBody::Expr(e) => HirClosureBody::Expr(Box::new(self.expr(e, want))),
            ClosureBody::Block(stmts) => HirClosureBody::Block(self.block(stmts, want)),
        };
        let roots = match &body {
            HirClosureBody::Expr(expr) => {
                exits.push(expr.as_ref());
                vec![Node::Expr(expr)]
            }
            HirClosureBody::Block(body) => {
                self.check_value_tail(body);
                if let Some(HirStmtKind::Expr(tail)) = body.last().map(|s| &s.kind) {
                    exits.push(tail);
                }
                body.iter().map(Node::Stmt).collect()
            }
        };
        visit::walk_pruned(roots, |node| {
            if let Node::Stmt(s) = node {
                if let HirStmtKind::Return(e) = &s.kind {
                    exits.push(e);
                }
            }
            if let Node::Expr(e) = node {
                if want.is_none() && matches!(e.kind, HirExprKind::Try(_)) {
                    self.infer_error(e.span, "annotate the closure result before using `?`");
                }
            }
            self.capture_node(node)
        });
        for exit in &exits {
            self.capture_expr(exit, Ownership::Own);
        }
        let inferred = exits
            .iter()
            .find(|e| !typeck::literal_of(e).numeric)
            .or_else(|| exits.first())
            .map_or(HirTy::Unit, |e| e.ty.clone());
        let ty = want.cloned().unwrap_or(inferred);
        if typeck::is_unknown(&ty) {
            self.infer_error(c.origin, "annotate closure result");
        } else if exits.is_empty() && ty != HirTy::Unit {
            self.closure_mismatch(c.origin, "closure body has no result", &ty, &HirTy::Unit);
        }
        for e in exits {
            if typeck::is_unknown(&e.ty) || !typeck::flows_into(e, &ty) {
                self.closure_mismatch(
                    e.span,
                    "cannot infer a consistent closure result",
                    &ty,
                    &e.ty,
                );
            }
        }
        (ty, body)
    }
}
