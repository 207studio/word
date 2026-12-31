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
    bodies: Vec<FnDecl>,
    facts: super::lengths::Bounds,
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
    let detail = if code == "E_POSTCOND_FAIL" {
        let values = d
            .counterexample
            .iter()
            .flatten()
            .filter(|(name, _)| !name.starts_with('$'))
            .map(|(name, value)| format!("{name} = {value}"))
            .collect::<Vec<_>>();
        if values.is_empty() {
            format!(". {}", d.hint())
        } else {
            format!(" ({})", values.join(", "))
        }
    } else {
        String::new()
    };
    error(d.span, &format!("{code}: {message}{detail}"))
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
        snapshot: Option<&super::lengths::Snapshot>,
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
            if let Some(state) = snapshot {
                let n = closure.params.len();
                attach_owner_capture_requires(state, f, n, &mut decl);
                self.facts.insert(
                    word_cap::fn_canonical_key(&decl),
                    state.captures(&decl.params[n..]),
                );
            }
            self.bodies.push(decl);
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
        checks.functions.extend(self.bodies);
        let mut verifier = Verifier::new(&checks)
            .with_options(options)
            .with_cap_policy(policy.clone());
        if let Err(issue) = &verifier.frozen.view.contracts {
            issues.push(error(issue.span, &issue.message));
            return;
        }
        verifier.frozen.capture_lengths.extend(self.facts);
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
    state: &super::lengths::Snapshot,
    owner: &FnDecl,
    closure_param_count: usize,
    decl: &mut FnDecl,
) {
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
        if shadowed.contains(&p.name)
            || !state.unchanged(&p.name)
            || p.ownership == Ownership::Inout
        {
            continue;
        }
        if let Some(op) = owner_params.get(p.name.as_str()) {
            if op.ownership != Ownership::Inout {
                stable_params.insert(p.name.clone());
                if p.refinement.is_none() {
                    p.refinement = op.refinement.clone();
                }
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
