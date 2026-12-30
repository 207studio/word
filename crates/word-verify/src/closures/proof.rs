use super::{error, Effects};
use crate::unit::UnitId;
use crate::{UnitCx, Verifier};
use word_ast::*;
use word_cap::callable_bound;
use word_hir::{CaptureMode, ClosurePlan};

fn signature(crate_name: &str, name: String, sig: &CallableBound) -> FnDecl {
    let span = sig.span;
    FnDecl {
        is_lemma: false,
        is_ghost: false,
        is_pub: false,
        crate_name: crate_name.to_owned(),
        name,
        params: sig
            .inputs
            .iter()
            .enumerate()
            .map(|(i, p)| Param {
                name: format!("arg{i}"),
                ownership: p.ownership,
                ty: p.ty.clone(),
                span,
                refinement: p.refinement.map(|r| r.predicate(Subject::Param(()), span)),
            })
            .collect(),
        ret_ty: sig.result.ty.clone(),
        ret_ownership: Ownership::Copy,
        ret_refinement: sig
            .result
            .refinement
            .map(|r| r.predicate(Subject::Return(()), span)),
        effects: sig.allowed_effects.clone(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body: Vec::new(),
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_extern_c: false,
        span,
    }
}

pub(crate) fn parameter_signature(f: &FnDecl, callee: &str) -> Option<FnDecl> {
    let p = f.params.iter().find(|p| p.name == callee)?;
    let sig = callable_bound(f, &p.ty)?;
    Some(signature(
        &f.crate_name,
        format!("{}$callback${callee}", f.name),
        sig,
    ))
}

#[derive(Default)]
pub(super) struct Proofs {
    bodies: Vec<(String, usize, FnDecl)>,
    templates: std::collections::BTreeSet<String>,
}

fn forward(d: &crate::Diagnostic, code: &str) -> String {
    let message = d
        .message
        .strip_prefix(&format!("line {}:{}: ", d.line, d.col))
        .unwrap_or(&d.message);
    let message = message
        .strip_prefix(&format!("{}: ", d.code))
        .unwrap_or(message);
    let message = message
        .strip_prefix(&format!("{code}: "))
        .unwrap_or(message);
    let message = message
        .strip_suffix(&format!(" [file_id={}]", d.span.file_id))
        .unwrap_or(message);
    error(d.span, &format!("{code}: {message}"))
}

impl Proofs {
    pub(super) fn template(&mut self, f: &FnDecl) {
        if f.params.iter().any(|p| {
            callable_bound(f, &p.ty)
                .is_some_and(|sig| sig.inputs.iter().any(|i| i.refinement.is_some()))
        }) {
            self.templates.insert(word_cap::fn_canonical_key(f));
        }
    }

    pub(super) fn body(
        &mut self,
        f: &FnDecl,
        plan: &ClosurePlan,
        closure: &ClosureExpr,
        effects: &Effects,
    ) {
        if plan.captures.iter().any(|c| !c.fields.is_empty()) {
            return;
        }
        let mut decl = signature(
            &f.crate_name,
            format!("{}$proof{}", f.name, self.bodies.len()),
            &plan.signature,
        );
        decl.effects = effects.iter().cloned().collect();
        for (param, p) in decl.params.iter_mut().zip(&closure.params) {
            param.name.clone_from(&p.name);
            param.span = p.origin;
        }
        for capture in &plan.captures {
            let ownership = match capture.mode {
                CaptureMode::Move if plan.call_kind == CallableKind::FnOnce => Ownership::Own,
                CaptureMode::Move if plan.call_kind == CallableKind::FnMut => Ownership::Inout,
                CaptureMode::Shared | CaptureMode::Move => Ownership::View,
                CaptureMode::Unique => Ownership::Inout,
                CaptureMode::Copy => Ownership::Copy,
            };
            decl.params.push(Param {
                name: capture.name.clone(),
                ty: capture.ty.clone(),
                ownership,
                refinement: None,
                span: capture.first_use,
            });
        }
        decl.body = match &closure.body {
            ClosureBody::Expr(e) => vec![Stmt {
                kind: StmtKind::Return(e.clone()),
                span: e.span,
            }],
            ClosureBody::Block(stmts) => stmts.clone(),
        };
        if decl.ret_ty != Type::Unit {
            if let Some(Stmt { kind, .. }) = decl.body.last_mut() {
                if let StmtKind::Expr(e) = kind {
                    *kind = StmtKind::Return(e.clone());
                }
            }
        }
        if !decl.has_generics() {
            self.bodies
                .push((word_cap::fn_canonical_key(f), closure.params.len(), decl));
        }
    }

    pub(super) fn verify(
        self,
        program: &Program,
        policy: &word_cap::CrateCapPolicy,
        options: &crate::ProofOptions,
        issues: &mut Vec<String>,
    ) {
        if self.bodies.is_empty() && self.templates.is_empty() {
            return;
        }
        let mut checks = program.clone();
        let start = checks.functions.len();
        let owners: std::collections::HashMap<String, &FnDecl> = program
            .functions
            .iter()
            .map(|f| (word_cap::fn_canonical_key(f), f))
            .collect();
        for (owner_key, param_count, mut decl) in self.bodies {
            if let Some(owner) = owners.get(&owner_key) {
                attach_owner_capture_requires(program, owner, param_count, &mut decl);
            }
            checks.functions.push(decl);
        }
        let mut verifier = Verifier::new(&checks)
            .with_options(options)
            .with_cap_policy(policy.clone());
        if let Err(issue) = &verifier.frozen.view.contracts {
            issues.push(error(issue.span, &issue.message));
            return;
        }
        verifier.prepare();
        for d in &verifier.preparation_diags {
            if d.code == "E_VERIFY_BUDGET" {
                issues.push(forward(d, d.code));
                return;
            }
        }
        for (i, f) in checks.functions.iter().enumerate() {
            let unit = if i >= start {
                UnitId::Function(i)
            } else if self.templates.contains(&word_cap::fn_canonical_key(f)) {
                UnitId::Modular(i)
            } else {
                continue;
            };
            let mut cx = UnitCx::new(&verifier.frozen);
            cx.verify_fn(unit);
            for d in cx.diagnostics {
                if i >= start && d.code == "E_EFFECT_DENIED" {
                    issues.push(forward(&d, "E_CLOSURE_EFFECT"));
                }
                if matches!(d.code, "E_PRECOND_FAIL" | "E_VERIFY_BUDGET")
                    || i >= start
                        && matches!(
                            d.code,
                            "E_POSTCOND_FAIL"
                                | "E_POSTCOND_UNPROVEN"
                                | "E_INT_OVERFLOW"
                                | "E_STACK_ESCAPE"
                                | "E_PARTIAL_MOVE"
                                | "E_RESOURCE_LEAK"
                                | "E_RANGE_WRITE"
                                | "E_RANGE_BOUND"
                        )
                {
                    issues.push(forward(&d, d.code));
                }
            }
        }
    }
}

fn attach_owner_capture_requires(
    program: &Program,
    owner: &FnDecl,
    closure_param_count: usize,
    decl: &mut FnDecl,
) {
    let mut mutated = std::collections::BTreeSet::<String>::new();
    let mut locals = std::collections::BTreeMap::<String, i128>::new();
    let mut seen_names: std::collections::BTreeSet<String> =
        owner.params.iter().map(|p| p.name.clone()).collect();
    let mut blocks = vec![owner.body.as_slice()];
    while let Some(block) = blocks.pop() {
        for stmt in block {
            blocks.extend(word_cap::items::child_blocks(stmt));
            match &stmt.kind {
                StmtKind::Let { name, value, .. } => {
                    if !seen_names.insert(name.clone()) {
                        mutated.insert(name.clone());
                    } else if let Some(n) = value.pattern_integer() {
                        locals.insert(name.clone(), n);
                    }
                }
                StmtKind::Assign { name, .. }
                | StmtKind::FieldAssign { target: name, .. }
                | StmtKind::LetMatch { name, .. } => {
                    mutated.insert(name.clone());
                }
                StmtKind::IndexAssign { array, .. } => {
                    mutated.insert(array.clone());
                }
                StmtKind::PlaceAssign { target, .. } => {
                    if let Some(root) = crate::summary::place_root_var(target) {
                        mutated.insert(root.to_owned());
                    }
                }
                _ => {}
            }
            let mut exprs = Vec::new();
            word_verify_contracts::contract_stmt_exprs(std::slice::from_ref(stmt), &mut exprs);
            while let Some(e) = exprs.pop() {
                exprs.extend(crate::own::children(e));
                if let ExprKind::Call { callee, args, .. } = &e.kind {
                    let inout_positions: Option<Vec<bool>> = program
                        .functions
                        .iter()
                        .find(|cand| {
                            cand.name == *callee
                                && (cand.crate_name == owner.crate_name
                                    || cand.crate_name.is_empty())
                        })
                        .map(|cand| {
                            cand.params
                                .iter()
                                .map(|p| p.ownership == Ownership::Inout)
                                .collect()
                        });
                    for (idx, arg) in args.iter().enumerate() {
                        let may_mutate = inout_positions
                            .as_ref()
                            .is_none_or(|bits| bits.get(idx).copied().unwrap_or(true));
                        if may_mutate {
                            if let Some(root) = crate::summary::place_root_var(arg) {
                                mutated.insert(root.to_owned());
                            }
                        }
                    }
                }
            }
        }
    }
    let owner_params: std::collections::BTreeMap<&str, &Param> =
        owner.params.iter().map(|p| (p.name.as_str(), p)).collect();
    let shadowed: std::collections::BTreeSet<String> = decl
        .params
        .iter()
        .take(closure_param_count)
        .map(|p| p.name.clone())
        .collect();
    let mut stable_params = std::collections::BTreeSet::<String>::new();
    for p in decl.params.iter_mut().skip(closure_param_count) {
        if shadowed.contains(&p.name) || mutated.contains(&p.name) {
            continue;
        }
        if let Some(op) = owner_params.get(p.name.as_str()) {
            if op.ownership != Ownership::Inout {
                stable_params.insert(p.name.clone());
                if p.refinement.is_none() {
                    p.refinement = op.refinement.clone();
                }
            }
        } else if let Some(&n) = locals.get(&p.name) {
            if let Ok(v) = i64::try_from(n) {
                let span = p.span;
                decl.requires.push(Expr {
                    span,
                    kind: ExprKind::BinOp(
                        BinOp::Eq,
                        Box::new(Expr {
                            span,
                            kind: ExprKind::Var(p.name.clone()),
                        }),
                        Box::new(Expr {
                            span,
                            kind: ExprKind::Int(v),
                        }),
                    ),
                });
            }
        }
    }
    if stable_params.is_empty() {
        return;
    }
    for req in word_verify_contracts::requirements(&owner.requires) {
        let mut vars = std::collections::BTreeSet::new();
        let mut stack = vec![req];
        let mut ok = true;
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::Var(name) => {
                    vars.insert(name.as_str());
                }
                ExprKind::Call { callee, .. } if callee == "old" => {
                    ok = false;
                    break;
                }
                ExprKind::Quantifier { .. } => {
                    ok = false;
                    break;
                }
                _ => stack.extend(crate::own::children(e)),
            }
        }
        if ok && !vars.is_empty() && vars.iter().all(|v| stable_params.contains(*v)) {
            decl.requires.push(req.clone());
        }
    }
}
