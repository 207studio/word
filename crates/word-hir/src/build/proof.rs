use std::collections::{HashMap, HashSet};

use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, Span, Type, UnOp};

use super::{call::Goal, Builder, Env};
use crate::visit::{self, Node};
use crate::{
    typeck, DefId, HirCallTarget as Target, HirError, HirExpr, HirExprKind as E, HirFn,
    HirStmtKind as S, HirTy as Ty, HirVarRef, IntrinsicKind as K, SummaryStore,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {
    Runtime,
    Contract,
    Proof,
}

fn writable(mode: Ownership) -> bool {
    matches!(mode, Ownership::Inout | Ownership::Own)
}

fn mutates(stmt: &S) -> bool {
    matches!(
        stmt,
        S::Assign { .. }
            | S::FieldAssign { .. }
            | S::ElemStore { .. }
            | S::PlaceAssign { .. }
            | S::Transition { .. }
            | S::Consume { .. }
    )
}

fn pure_builtin(kind: K, name: &str) -> bool {
    matches!(
        kind,
        K::SliceLen
            | K::SliceGet
            | K::Min
            | K::Max
            | K::SatSub
            | K::Wrapping
            | K::Old
            | K::SqrtF64
            | K::BitCount
    ) || kind == K::Other
        && (word_ast::is_spec_collection_call(name)
            || matches!(
                name,
                "bits_i64_to_u64" | "bits_u64_to_i64" | "assert" | "vec_at" | "map_value"
            ))
}

impl Builder<'_, '_> {
    pub(super) fn enter_contract(&mut self) -> Site {
        let saved = self.site;
        if saved == Site::Runtime {
            self.site = Site::Contract;
        }
        saved
    }

    pub(super) fn enter_proof(&mut self) -> Site {
        std::mem::replace(&mut self.site, Site::Proof)
    }

    pub(super) fn check_declaration(&mut self, f: &FnDecl) {
        if f.is_lemma {
            self.enter_proof();
            if f.ret_ty != Type::Unit
                || f.ret_ownership != Ownership::Copy
                || f.is_extern_c
                || f.name == "main"
            {
                self.error(
                    "E_PROOF_TYPE",
                    f.span,
                    "a lemma must be a unit-returning proof function".into(),
                );
            }
            if !f.effects.is_empty() || f.params.iter().any(|p| writable(p.ownership)) {
                self.error(
                    "E_PROOF_PURITY",
                    f.span,
                    "lemmas cannot have effects or owning or inout parameters".into(),
                );
            }
        }
    }

    pub(super) fn require_type(&mut self, value: &HirExpr, want: &Ty) {
        if value.ty != *want {
            self.error(
                "E_PROOF_TYPE",
                value.span,
                format!("expected {want:?} in proof, found {:?}", value.ty),
            );
        }
    }

    fn lemma(&self, id: DefId) -> bool {
        self.env
            .sigs
            .get(&id)
            .and_then(|s| s.decl)
            .is_some_and(|f| f.is_lemma)
    }

    pub(super) fn statement_expr(&mut self, e: &Expr, tail: Option<&Ty>) -> HirExpr {
        if let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &e.kind
        {
            if callee == "assert"
                || self
                    .env
                    .defs
                    .lookup_fn(self.crate_name, callee)
                    .is_some_and(|id| self.lemma(id))
            {
                let saved = self.enter_proof();
                let (kind, ty) = self.call(Goal::new(e, tail, type_args), callee, args);
                let expr = HirExpr {
                    kind,
                    ty,
                    span: e.span,
                };
                self.check_position(&expr, true);
                self.site = saved;
                return expr;
            }
        }
        self.expr(e, tail)
    }

    fn standalone_only(&self, target: &Target) -> bool {
        match target {
            Target::Direct(id, _) => self.lemma(*id),
            Target::Intrinsic(K::Other, name, _) => name == "assert",
            _ => false,
        }
    }

    pub(super) fn check_value_tail(&mut self, block: &[crate::HirStmt]) {
        if let Some(S::Expr(HirExpr {
            kind: E::Call { target, .. },
            span,
            ..
        })) = block.last().map(|s| &s.kind)
        {
            if self.standalone_only(target) {
                self.error(
                    "E_PROOF_ESCAPE",
                    *span,
                    "a proof statement cannot supply a branch value".into(),
                );
            }
        }
    }

    pub(super) fn proof_term(&self, e: &HirExpr) -> bool {
        match &e.kind {
            E::Quantifier { .. } => true,
            E::Call {
                target: Target::Intrinsic(K::Other, name, _),
                ..
            } => !matches!(name.as_str(), "bits_i64_to_u64" | "bits_u64_to_i64"),
            E::Call {
                target: Target::Intrinsic(K::Old, _, _),
                args,
            } => args
                .first()
                .is_some_and(|a| matches!(a.kind, E::ElemLoad { .. }) || self.proof_term(a)),
            E::Var {
                res: HirVarRef::Local(id),
                ..
            } => self.ghosts.contains(id),
            _ => false,
        }
    }

    pub(super) fn check_statement(&mut self, stmt: &S, span: Span) {
        if let S::LetMatch { arms, .. } = stmt {
            for arm in arms {
                self.check_value_tail(&arm.body);
            }
        }
        let root = match stmt {
            S::PlaceAssign { target, .. } => match &target.place_base().kind {
                E::Var {
                    res: res @ HirVarRef::Local(_),
                    ..
                } => Some(res),
                _ => {
                    self.error(
                        "E_HIR_PLACE",
                        span,
                        "assignment requires a local place".into(),
                    );
                    None
                }
            },
            S::Assign { target, .. }
            | S::FieldAssign { root: target, .. }
            | S::ElemStore { root: target, .. }
            | S::Transition { root: target, .. }
            | S::Consume { root: target, .. } => Some(target),
            _ => None,
        };
        if matches!(root, Some(HirVarRef::Local(id)) if self.ghosts.contains(id)) {
            self.error(
                "E_PROOF_ESCAPE",
                span,
                "proof bindings are immutable".into(),
            );
        }
        if self.site != Site::Proof {
            return;
        }
        if mutates(stmt) {
            self.error(
                "E_PROOF_PURITY",
                span,
                "mutation is forbidden in a proof".into(),
            );
        }
        match stmt {
            S::Return(e) => self.require_type(e, &Ty::Unit),
            S::Let { ty, value, .. } => self.require_type(value, ty),
            _ => {}
        }
    }

    pub(super) fn check_operands(&mut self, op: BinOp, l: &HirExpr, r: &HirExpr, span: Span) {
        if self.site == Site::Runtime
            || (self.site == Site::Contract && !self.proof_term(l) && !self.proof_term(r))
        {
            return;
        }
        let compatible = typeck::can_widen(&l.ty, &r.ty) || typeck::can_widen(&r.ty, &l.ty);
        let valid = match op {
            BinOp::And | BinOp::Or => l.ty == Ty::Bool && r.ty == Ty::Bool,
            BinOp::Eq | BinOp::Ne => compatible,
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Mod => {
                typeck::is_integer(&l.ty) && typeck::is_integer(&r.ty)
            }
            _ => compatible && typeck::is_numeric(&l.ty) && typeck::is_numeric(&r.ty),
        };
        if !valid {
            self.error(
                "E_PROOF_TYPE",
                span,
                format!("invalid proof operands {:?} {} {:?}", l.ty, op.sym(), r.ty),
            );
        }
    }

    pub(super) fn check_position(&mut self, e: &HirExpr, standalone: bool) {
        match &e.kind {
            E::Var {
                res: HirVarRef::Unresolved,
                name,
            } if self
                .ghosts
                .iter()
                .any(|id| self.locals.get(*id).name == *name) =>
            {
                self.error(
                    "E_PROOF_ESCAPE",
                    e.span,
                    format!("proof binding {name} is out of scope"),
                );
            }
            E::Var {
                res: HirVarRef::Local(id),
                ..
            } if self.site == Site::Runtime && self.ghosts.contains(id) => {
                self.error(
                    "E_PROOF_ESCAPE",
                    e.span,
                    "a ghost value cannot be used at runtime".into(),
                );
            }
            E::Var {
                res: HirVarRef::Const(id),
                ..
            } if self.lemma(*id) => {
                self.error(
                    "E_PROOF_ESCAPE",
                    e.span,
                    "a lemma is not a runtime value".into(),
                );
            }
            E::Call { target, args } | E::MethodCall { target, args, .. } => {
                if self.standalone_only(target) && !standalone {
                    self.error(
                        "E_PROOF_ESCAPE",
                        e.span,
                        "assertions and lemma calls must be standalone statements".into(),
                    );
                }
                if self.site != Site::Proof {
                    return;
                }
                match target {
                    Target::Direct(id, types) => {
                        let Some(sig) = self.env.sigs.get(id) else {
                            self.error("E_PROOF_TYPE", e.span, "unresolved proof signature".into());
                            return;
                        };
                        let subst = typeck::zip_subst(&sig.type_params, types);
                        let receiver = match &e.kind {
                            E::MethodCall { receiver, .. } => Some(receiver.as_ref()),
                            _ => None,
                        };
                        if sig.params.len() != args.len() + usize::from(receiver.is_some())
                            || receiver
                                .into_iter()
                                .chain(args)
                                .zip(&sig.params)
                                .any(|(arg, ty)| {
                                    !typeck::can_widen(&arg.ty, &typeck::substitute(ty, &subst))
                                })
                        {
                            self.error(
                                "E_PROOF_TYPE",
                                e.span,
                                "incorrect arguments to proof call".into(),
                            );
                        }
                        self.env
                            .proof_calls
                            .borrow_mut()
                            .push((self.def, *id, e.span));
                    }
                    Target::Intrinsic(kind, name, _) if pure_builtin(*kind, name) => {
                        if !valid_intrinsic(*kind, args) {
                            self.error(
                                "E_PROOF_TYPE",
                                e.span,
                                format!("invalid arguments to {name}"),
                            );
                        }
                    }
                    _ => self.error(
                        "E_PROOF_PURITY",
                        e.span,
                        "proof calls require a statically known pure function".into(),
                    ),
                }
            }
            _ if self.site != Site::Proof => {}
            E::UnOp(UnOp::Not, v) => self.require_type(v, &Ty::Bool),
            E::UnOp(UnOp::Neg, v) if !typeck::is_numeric(&v.ty) => self.error(
                "E_PROOF_TYPE",
                e.span,
                "expected numeric proof operand".into(),
            ),
            E::ElemLoad { index, .. } => self.require_type(index, &Ty::I64),
            E::NewResource { .. }
            | E::Closure { .. }
            | E::Opaque
            | E::Try(_)
            | E::If { .. }
            | E::Match { .. } => self.error(
                "E_PROOF_PURITY",
                e.span,
                "unsupported control flow, resource or closure in a proof expression".into(),
            ),
            _ if typeck::is_unknown(&e.ty) => {
                self.error("E_PROOF_TYPE", e.span, "unresolved proof expression".into())
            }
            _ => {}
        }
    }

    pub(super) fn proof_builtin(
        &mut self,
        goal: Goal<'_>,
        callee: &str,
        args: &[&Expr],
    ) -> Option<(Target, Vec<HirExpr>, Ty)> {
        let name = match callee {
            "assert" | "map_value" => callee,
            "map_get"
                if self.site == Site::Runtime
                    && self.env.defs.lookup_fn(self.crate_name, callee).is_some() =>
            {
                return None
            }
            "std_collections__map_get" if self.site != Site::Runtime => "map_get",
            name if word_ast::is_spec_collection_call(name) => name,
            "vec_at" | "std_collections__vec_at" if self.site != Site::Runtime => "vec_at",
            _ if self.site != Site::Runtime && callee.starts_with("std_collections__vec_at__") => {
                let source = self
                    .env
                    .defs
                    .lookup_fn(self.crate_name, callee)
                    .and_then(|id| self.env.sigs.get(&id))
                    .and_then(|sig| sig.decl)
                    .and_then(|decl| decl.mono_origin.as_deref());
                if !matches!(source, Some("vec_at" | "std_collections__vec_at")) {
                    self.error(
                        "E_PROOF_PURITY",
                        goal.span,
                        "unrecognized vector projection in proof".into(),
                    );
                }
                "vec_at"
            }
            _ => return None,
        };
        if self.site == Site::Runtime {
            self.error(
                "E_PROOF_ESCAPE",
                goal.span,
                format!("{name} requires a specification position"),
            );
        }
        if self.locals.lookup(callee).is_some()
            || self
                .env
                .defs
                .lookup_fn(self.crate_name, callee)
                .is_some_and(|id| {
                    let decl = self.env.defs.get(id);
                    !matches!(name, "vec_at" | "map_get")
                        || !matches!(
                            decl.crate_name.as_str(),
                            "std-collections" | "std_collections"
                        )
                })
        {
            self.error(
                "E_PROOF_PURITY",
                goal.span,
                format!("shadowed proof operation {name}"),
            );
        }
        let saved = self.enter_proof();
        let mut values = Vec::new();
        let ty = match (name, args) {
            ("assert", [predicate]) if goal.type_args.is_empty() => {
                let value = self.condition(predicate);
                values.push(value);
                Ty::Unit
            }
            (name, _) if word_ast::is_spec_collection_call(name) && goal.type_args.is_empty() => {
                let (args, result) = self.spec_collection(goal, name, args);
                values = args;
                result
            }
            ("vec_at" | "map_value", [base, index]) if goal.type_args.is_empty() => {
                let base = self.expr(base, None);
                let (key, result) = self.collection_types(&base.ty, name).unwrap_or_else(|| {
                    self.error(
                        "E_PROOF_TYPE",
                        base.span,
                        format!("invalid collection type for {name}"),
                    );
                    (Ty::I64, typeck::unknown(name))
                });
                let index = self.expr(index, Some(&key));
                self.require_type(&index, &key);
                values.extend([base, index]);
                result
            }
            _ => {
                self.error(
                    "E_PROOF_TYPE",
                    goal.span,
                    format!("invalid arguments to {name}"),
                );
                values.extend(args.iter().map(|a| self.expr(a, None)));
                typeck::unknown(name)
            }
        };
        self.site = saved;
        Some((
            Target::Intrinsic(K::Other, name.into(), Vec::new()),
            values,
            ty,
        ))
    }

    pub(super) fn collection_types(&self, ty: &Ty, name: &str) -> Option<(Ty, Ty)> {
        let Ty::Struct(id, args) = ty else {
            return None;
        };
        let def = self.env.defs.get(*id);
        if def.crate_name != "std-collections"
            || self.env.defs.lookup_type("std-collections", &def.name) != Some(*id)
        {
            return None;
        }
        let decl = self
            .env
            .program
            .structs
            .iter()
            .find(|s| s.name == def.name && s.crate_name == def.crate_name)?;
        let origin = decl.mono_origin.as_deref().unwrap_or(&decl.name);
        let base = if name == "vec_at" { "Vec" } else { "HashMap" };
        if origin != base && origin != format!("std_collections__{base}") {
            return None;
        }
        let scalar = |ty: &Ty| ty.is_scalar() && ty != &Ty::Unit;
        let concrete = |s| {
            let ty = match s {
                "i64" => Type::I64,
                "bool" => Type::Bool,
                "u8" => Type::U8,
                other => Type::from_contextual_numeric(other)?,
            };
            self.env.resolve(&ty, &decl.crate_name, &[]).ok()
        };
        if decl.mono_origin.is_some() {
            let suffix = decl.name.strip_prefix(origin)?.strip_prefix("__")?;
            if name == "vec_at" {
                return Some((Ty::I64, concrete(suffix)?));
            }
            let (key, value) = suffix.split_once("__")?;
            let result = if name == "map_has" {
                Ty::Bool
            } else {
                concrete(value)?
            };
            return Some((concrete(key)?, result));
        }
        if args.len() != decl.type_params.len() {
            return None;
        }
        match (name, args.as_slice()) {
            ("vec_at", [value]) if scalar(value) => Some((Ty::I64, value.clone())),
            ("map_has", [key, _]) if scalar(key) => Some((key.clone(), Ty::Bool)),
            ("map_value", [key, value]) if scalar(key) && scalar(value) => {
                Some((key.clone(), value.clone()))
            }
            _ => None,
        }
    }
}

fn valid_intrinsic(kind: K, args: &[HirExpr]) -> bool {
    match (kind, args) {
        (K::Old, [_]) | (K::Other, _) => true,
        (K::SqrtF64, [v]) => v.ty == Ty::F64,
        (K::BitCount, [v]) => matches!(v.ty, Ty::I64 | Ty::U64),
        (K::SliceLen, [v]) => typeck::element(&v.ty).is_some(),
        (K::SliceGet, [v, i]) => typeck::element(&v.ty).is_some() && i.ty == Ty::I64,
        (K::Min | K::Max | K::SatSub | K::Wrapping, [a, b]) => {
            typeck::is_numeric(&a.ty) && a.ty == b.ty
        }
        _ => false,
    }
}

pub(super) fn validate_calls(
    env: &Env<'_>,
    fns: &[HirFn],
    summaries: &SummaryStore,
    errors: &mut Vec<HirError>,
) {
    let calls = env.proof_calls.borrow();
    if calls.is_empty() && !fns.iter().any(|f| f.is_lemma) {
        return;
    }
    let mut impure = HashSet::new();
    let mut callers: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (&id, sig) in &env.sigs {
        if sig.decl.is_none_or(|f| f.is_extern_c)
            || !sig.effects.is_empty()
            || sig.source_params.iter().any(|p| writable(p.ownership))
        {
            impure.insert(id);
        }
    }
    for f in fns {
        if summaries
            .get_for_callee(&f.crate_name, &f.name)
            .is_some_and(|s| !s.transitive_effects.is_empty() || !s.mutates_params.is_empty())
        {
            impure.insert(f.def_id);
        }
        visit::walk(f.body.iter().map(Node::Stmt), |node| {
            let unsafe_for_proof = match node {
                Node::Stmt(s) => mutates(&s.kind),
                Node::Expr(e) => match &e.kind {
                    E::NewResource { .. } | E::Closure { .. } | E::Opaque | E::Try(_) => true,
                    E::Call { target, .. } | E::MethodCall { target, .. } => match target {
                        Target::Direct(id, _) => {
                            callers.entry(*id).or_default().push(f.def_id);
                            false
                        }
                        Target::Intrinsic(kind, name, _) => !pure_builtin(*kind, name),
                        _ => true,
                    },
                    _ => false,
                },
            };
            if unsafe_for_proof {
                impure.insert(f.def_id);
            }
        });
    }
    let mut pending: Vec<_> = impure.iter().copied().collect();
    while let Some(id) = pending.pop() {
        for &caller in callers.get(&id).into_iter().flatten() {
            if impure.insert(caller) {
                pending.push(caller);
            }
        }
    }
    let lemmas = fns
        .iter()
        .filter(|f| f.is_lemma)
        .map(|f| (f.def_id, f.def_id, f.span));
    for (owner, id, span) in calls.iter().copied().chain(lemmas) {
        if impure.contains(&id) {
            let decl = env.defs.get(owner);
            errors.push(HirError {
                code: "E_PROOF_PURITY",
                owner_crate: decl.crate_name.clone(),
                function: decl.name.clone(),
                span,
                message: format!("proof depends on impure function {}", env.defs.get(id).name),
            });
        }
    }
}
