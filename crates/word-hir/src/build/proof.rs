use std::collections::{HashMap, HashSet};

use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, Span, SpecRead, Type, UnOp};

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

pub(super) fn returns_value(body: &[crate::HirStmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        S::Return(_) => true,
        S::If {
            then_body,
            else_body,
            ..
        } => returns_value(then_body) && returns_value(else_body),
        S::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|a| returns_value(&a.body)),
        _ => false,
    })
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
        && (is_proof_builtin(name) || matches!(name, "bits_i64_to_u64" | "bits_u64_to_i64"))
}

pub(super) enum ProofType {
    Value,
    Identity,
    Invalid,
}

impl Env<'_> {
    pub(super) fn proof_value(&self, ty: &Ty) -> bool {
        matches!(self.proof_type(ty), ProofType::Value)
    }

    pub(super) fn proof_type(&self, ty: &Ty) -> ProofType {
        let mut kind = ProofType::Value;
        let mut pending = vec![ty];
        let mut expanded = HashSet::new();
        while let Some(ty) = pending.pop() {
            match ty {
                Ty::Resource { .. } => kind = ProofType::Identity,
                Ty::Unknown(_) => return ProofType::Invalid,
                Ty::Seq(t) | Ty::Slice(t) | Ty::Array(t, _) => pending.push(t),
                Ty::Map(k, v) => pending.extend([k.as_ref(), v.as_ref()]),
                Ty::Struct(id, args) => {
                    let Some(decl) = self.struct_of(*id) else {
                        return ProofType::Invalid;
                    };
                    if args.len() != decl.type_params.len() {
                        return ProofType::Invalid;
                    }
                    pending.extend(args);
                    if expanded.insert(*id) {
                        pending.extend(decl.fields.iter().map(|(_, t)| t));
                    }
                }
                Ty::Enum(id, args) => {
                    let Some(decl) = self.enum_of(*id) else {
                        return ProofType::Invalid;
                    };
                    if args.len() != decl.type_params.len() {
                        return ProofType::Invalid;
                    }
                    pending.extend(args);
                    if expanded.insert(*id) {
                        pending.extend(decl.variants.iter().filter_map(|v| v.payload.as_ref()));
                    }
                }
                _ => {}
            }
        }
        kind
    }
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
        if f.is_proof() {
            self.enter_proof();
            if f.is_lemma && f.ret_ty != Type::Unit
                || f.ret_ownership != Ownership::Copy
                || f.is_extern_c
                || f.name == "main"
            {
                self.error(
                    "E_PROOF_TYPE",
                    f.span,
                    "invalid proof function signature".into(),
                );
            }
            if !f.effects.is_empty()
                || f.params.iter().any(|p| writable(p.ownership))
                || self.env.sigs.get(&self.def).is_none_or(|sig| {
                    !self.env.proof_value(&sig.ret)
                        || sig.params.iter().any(|ty| !self.env.proof_value(ty))
                })
            {
                self.error(
                    "E_PROOF_PURITY",
                    f.span,
                    "proof functions cannot use effects, resources or writable parameters".into(),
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

    pub(super) fn check_model_access(&mut self, base: &Ty, field: &str, span: Span) {
        if self.site == Site::Runtime {
            if self.env.model(base, field).is_some() {
                self.error(
                    "E_PROOF_ESCAPE",
                    span,
                    format!("model {field} is only available in specifications"),
                );
            }
            return;
        }
        if self.crate_name.is_empty() {
            return;
        }
        let private_field = |ty: &Ty| {
            let Ty::Struct(id, _) = ty else {
                return None;
            };
            let index = self.env.structs.binary_search_by_key(id, |s| s.def).ok()?;
            let decl = &self.env.program.structs[index];
            (decl.is_opaque
                && !decl.crate_name.is_empty()
                && decl.crate_name != self.crate_name
                && decl.fields.iter().any(|(name, _)| name == field))
            .then_some(decl)
        };
        let private = match base {
            Ty::TypeParam(name) => self
                .privacy_instances
                .iter()
                .filter_map(|subst| subst.get(name))
                .filter_map(private_field)
                .min_by_key(|decl| (&decl.crate_name, &decl.name)),
            _ => private_field(base),
        };
        if let Some(decl) = private {
            self.error(
                "E_OPAQUE_FIELD_IN_CONTRACT",
                span,
                format!(
                    "contract in '{}' accesses private field `{field}` of opaque struct `{}` from crate `{}`",
                    self.function, decl.name, decl.crate_name
                ),
            );
        }
    }

    fn writable_model(&self, mut base: Ty, path: &str) -> Option<Ty> {
        let mut fields = path.split('.').peekable();
        while let Some(field) = fields.next() {
            let Ty::Struct(id, args) = &base else {
                return None;
            };
            let decl = self.env.struct_of(*id)?;
            if decl.crate_name != self.crate_name
                || args.len() != decl.type_params.len()
                || decl.view_fields.iter().any(|n| n == field)
            {
                return None;
            }
            let ty = self.env.field_ty(&base, field)?;
            if let Some(model) = self.env.model(&base, field) {
                return (model.is_ghost && fields.peek().is_none()).then_some(ty);
            }
            base = ty;
        }
        None
    }

    pub(super) fn ghost_target(&mut self, name: &str, span: Span) -> (crate::LocalId, Ty) {
        let (root, path) = name
            .split_once('.')
            .map_or((name, None), |(root, path)| (root, Some(path)));
        if let Some(binding) = self.locals.lookup(root).filter(|b| {
            self.writable.contains(&b.id)
                && !self.planning.as_ref().is_some_and(|p| p.captures(b.id))
        }) {
            let ghost = self.ghosts.contains(&binding.id);
            match path {
                None if ghost => return (binding.id, binding.ty.clone()),
                Some(path) if !ghost && self.site == Site::Runtime => {
                    if let Some(ty) = self.writable_model(binding.ty.clone(), path) {
                        return (binding.id, ty);
                    }
                }
                _ => {}
            }
        }
        self.error(
            "E_PROOF_ESCAPE",
            span,
            format!("expected a writable ghost binding or field, found {name}"),
        );
        (self.locals.reserve(root, span), typeck::unknown(name))
    }

    pub(super) fn check_statement(&mut self, stmt: &S, span: Span) {
        if let S::Let {
            local, ownership, ..
        }
        | S::LetMatch {
            local, ownership, ..
        } = stmt
        {
            if *ownership != Ownership::View {
                self.writable.insert(*local);
            }
        }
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
                "proof bindings require a ghost update".into(),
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
            S::Return(e) => self.require_type(e, &self.ret_ty.clone()),
            S::Match { scrutinee, arms } => self.check_proof_patterns(scrutinee, arms),
            S::LetMatch {
                scrutinee,
                arms,
                ty,
                ..
            } => {
                self.check_proof_patterns(scrutinee, arms);
                for arm in arms {
                    match arm.body.last().map(|s| &s.kind) {
                        Some(S::Expr(e)) => self.require_type(e, ty),
                        _ if returns_value(&arm.body) => {}
                        _ => self.error("E_PROOF_TYPE", span, "missing proof match value".into()),
                    }
                }
            }
            S::Let { ty, value, .. } => self.require_type(value, ty),
            _ => {}
        }
    }

    pub(super) fn check_operands(&mut self, op: BinOp, l: &HirExpr, r: &HirExpr, span: Span) {
        if self.site == Site::Runtime {
            return;
        }
        let valid = |l: &Ty, r: &Ty| {
            let compatible = typeck::can_widen(l, r) || typeck::can_widen(r, l);
            match op {
                BinOp::And | BinOp::Or => *l == Ty::Bool && *r == Ty::Bool,
                BinOp::Eq | BinOp::Ne => compatible,
                BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Mod => {
                    typeck::is_integer(l)
                        && typeck::is_integer(r)
                        && (compatible || matches!(op, BinOp::Shl | BinOp::Shr))
                }
                _ => compatible && typeck::is_numeric(l) && typeck::is_numeric(r),
            }
        };
        if valid(&l.ty, &r.ty)
            || !self.instances.is_empty()
                && self.instances.iter().all(|subst| {
                    valid(
                        &typeck::substitute(&l.ty, subst),
                        &typeck::substitute(&r.ty, subst),
                    )
                })
        {
            return;
        }
        let entry = |expr: &HirExpr| {
            matches!(
                expr.kind,
                E::Call {
                    target: Target::Intrinsic(K::Old, ..),
                    ..
                }
            )
        };
        let code = if entry(l) || entry(r) {
            "E_OLD_POSITION"
        } else if self.site == Site::Contract
            && matches!(op, BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge)
            && l.ty == r.ty
        {
            "E_TYPE_MISMATCH"
        } else {
            "E_PROOF_TYPE"
        };
        self.error(
            code,
            span,
            format!("invalid proof operands {:?} {} {:?}", l.ty, op.sym(), r.ty),
        );
    }

    fn parameter_identity(&self, e: &HirExpr) -> bool {
        self.ret_visible
            && matches!(
                &e.kind,
                E::Var {
                    res: HirVarRef::Local(_),
                    ..
                } | E::Call {
                    target: Target::Intrinsic(K::Old, ..),
                    ..
                }
            )
            && self.env.sigs.get(&self.def).is_some_and(|sig| {
                sig.params.contains(&e.ty)
                    && sig
                        .decl
                        .is_some_and(|f| f.mono_origin.is_some() && !f.is_proof())
            })
    }

    pub(super) fn check_position(&mut self, e: &HirExpr, standalone: bool) {
        if self.site == Site::Proof
            && matches!(e.ty, Ty::Resource { .. })
            && !self.parameter_identity(e)
        {
            self.error(
                "E_PROOF_PURITY",
                e.span,
                "resources are forbidden in proofs".into(),
            );
        }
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
                res: HirVarRef::Unresolved,
                name,
            } if self.site != Site::Runtime => {
                let code = if self.in_invariant {
                    "E_CONTRACT_UNDECIDABLE"
                } else if self.ret_visible {
                    "E_POSTCOND_UNPROVEN"
                } else {
                    "E_PROOF_TYPE"
                };
                self.error(
                    code,
                    e.span,
                    format!("undefined name `{name}` in proof expression"),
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
            } if self.env.sigs.get(id).is_some_and(|sig| {
                self.site != Site::Runtime || sig.decl.is_some_and(FnDecl::is_proof)
            }) =>
            {
                self.error(
                    "E_PROOF_ESCAPE",
                    e.span,
                    "function values cannot cross the proof boundary".into(),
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
                if self.site == Site::Runtime {
                    if matches!(target, Target::Direct(id,_) if self.env.sigs.get(id).and_then(|s|s.decl).is_some_and(FnDecl::is_proof))
                    {
                        self.error(
                            "E_PROOF_ESCAPE",
                            e.span,
                            "proof call in runtime expression".into(),
                        );
                    }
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
                        if types.len() != sig.type_params.len()
                            || types.iter().any(|t| !self.env.proof_value(t))
                            || sig.params.len() != args.len() + usize::from(receiver.is_some())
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
            _ if self.site == Site::Runtime => {}
            E::Cast(from, to)
                if !(typeck::is_numeric(&from.ty) && typeck::is_numeric(to)
                    || from.ty == Ty::Bool && typeck::is_integer(to)) =>
            {
                self.error("E_PROOF_TYPE", e.span, "invalid proof cast".into());
            }
            E::StructLit {
                fields,
                def: Some(id),
                ..
            } => {
                if self
                    .env
                    .struct_of(*id)
                    .is_none_or(|decl| decl.fields.len() != fields.len())
                {
                    self.error(
                        "E_PROOF_TYPE",
                        e.span,
                        "incomplete proof struct literal".into(),
                    );
                }
                let mut seen = HashSet::new();
                for (name, value) in fields {
                    if !seen.insert(name)
                        || !self
                            .env
                            .field_ty(&e.ty, name)
                            .is_some_and(|ty| typeck::flows_into(value, &ty))
                    {
                        self.error(
                            "E_PROOF_TYPE",
                            value.span,
                            format!("invalid value for field {name}"),
                        );
                    }
                }
            }
            E::EnumVariant {
                variant, payload, ..
            } => {
                let valid = match (self.env.payload_ty(&e.ty, variant), payload) {
                    (None, None) => true,
                    (Some(ty), Some(value)) => typeck::flows_into(value, &ty),
                    _ => false,
                };
                if !valid {
                    self.error(
                        "E_PROOF_TYPE",
                        e.span,
                        "invalid proof variant payload".into(),
                    );
                }
            }
            E::UnOp(UnOp::Not, v) => self.require_type(v, &Ty::Bool),
            E::UnOp(UnOp::Neg, v) if !typeck::is_numeric(&v.ty) => self.error(
                "E_PROOF_TYPE",
                e.span,
                "expected numeric proof operand".into(),
            ),
            E::ElemLoad { index, .. } => self.require_type(index, &Ty::I64),
            E::NewResource { .. } | E::Closure { .. } | E::Opaque | E::Try(_) | E::If { .. } => {
                self.error(
                    "E_PROOF_PURITY",
                    e.span,
                    "unsupported control flow, resource or closure in a proof expression".into(),
                )
            }
            _ if typeck::is_unknown(&e.ty) => {
                self.error("E_PROOF_TYPE", e.span, "unresolved proof expression".into())
            }
            _ => {}
        }
    }

    fn runtime_collection_function(&self, id: DefId, read: SpecRead) -> bool {
        let Some(sig) = self.env.sigs.get(&id) else {
            return false;
        };
        let Some(decl) = sig.decl else { return false };
        let [base, key] = sig.params.as_slice() else {
            return false;
        };
        if decl.is_proof() || decl.params[0].ownership != Ownership::View {
            return false;
        }
        match read {
            SpecRead::Sequence => self
                .collection_types(base, SpecRead::LEGACY_SEQUENCE)
                .is_some_and(|(index, item)| {
                    *key == index && sig.ret == item && decl.ret_ownership == Ownership::View
                }),
            SpecRead::CheckedValue => self
                .collection_types(base, SpecRead::Value.name())
                .is_some_and(|(k, _)| *key == k),
            _ => false,
        }
    }

    pub(super) fn proof_builtin(
        &mut self,
        goal: Goal<'_>,
        callee: &str,
        args: &[&Expr],
    ) -> Option<(Target, Vec<HirExpr>, Ty)> {
        let function = self.env.defs.lookup_fn(self.crate_name, callee);
        let local = self.locals.lookup(callee).is_some();
        if self.site != Site::Runtime && callee == "old" && (function.is_some() || local) {
            self.error(
                "E_PROOF_PURITY",
                goal.span,
                "shadowed proof operation old".into(),
            );
        }
        let alias = SpecRead::runtime_alias(callee);
        if self.site == Site::Runtime && alias.is_some() && (function.is_some() || local) {
            return None;
        }
        if !is_proof_builtin(callee) {
            if self.site != Site::Runtime && callee.split("__").any(is_proof_builtin) {
                self.error(
                    "E_PROOF_PURITY",
                    goal.span,
                    format!("noncanonical proof operation {callee}"),
                );
            }
            return None;
        }
        let name = callee;
        if self.site == Site::Runtime {
            self.error(
                "E_PROOF_ESCAPE",
                goal.span,
                format!("{name} requires a specification position"),
            );
        }
        if local
            || self
                .env
                .defs
                .lookup(crate::DefKind::Const, self.crate_name, callee)
                .is_some()
            || function.is_some_and(|id| {
                alias.is_none_or(|read| !self.runtime_collection_function(id, read))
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
            ("trusted_model", [predicate]) if goal.type_args.is_empty() => {
                if let Some(ty @ (Ty::Seq(_) | Ty::Map(..))) = goal.want {
                    let len = self.expr(predicate, Some(&Ty::I64));
                    self.require_type(&len, &Ty::I64);
                    values.push(len);
                    ty.clone()
                } else {
                    values.push(self.condition(predicate));
                    Ty::Bool
                }
            }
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
            (_, [base, index]) if SpecRead::model_only(name) && goal.type_args.is_empty() => {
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
                self.require_key(&index, &key);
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
        let name = SpecRead::parse(name).map_or(name, |read| read.name());
        Some((
            Target::Intrinsic(K::Other, name.into(), Vec::new()),
            values,
            ty,
        ))
    }
}

fn is_proof_builtin(name: &str) -> bool {
    word_ast::is_proof_collection_call(name) || name == "assert"
}

fn valid_intrinsic(kind: K, args: &[HirExpr]) -> bool {
    match (kind, args) {
        (K::Old, [_]) | (K::Other, _) => true,
        (K::SqrtF64, [v]) => v.ty == Ty::F64,
        (K::BitCount, [v]) => matches!(v.ty, Ty::I64 | Ty::U64),
        (K::SliceLen, [v]) => typeck::element(&v.ty).is_some(),
        (K::SliceGet, [v, i]) => typeck::element(&v.ty).is_some() && i.ty == Ty::I64,
        (K::Wrapping, [a, b]) if a.ty == Ty::U8 || b.ty == Ty::U8 => {
            typeck::can_widen(&a.ty, &b.ty) || typeck::can_widen(&b.ty, &a.ty)
        }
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
    if calls.is_empty() && !fns.iter().any(HirFn::is_proof) {
        return;
    }
    let mut impure = HashSet::new();
    let mut unsupported = HashSet::new();
    let mut callers: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (&id, sig) in &env.sigs {
        if sig.decl.is_none_or(|f| f.is_extern_c)
            || !sig.effects.is_empty()
            || sig.source_params.iter().any(|p| writable(p.ownership))
            || !env.proof_value(&sig.ret)
            || sig.params.iter().any(|ty| !env.proof_value(ty))
        {
            impure.insert(id);
        }
    }
    for f in fns {
        let summary = summaries.get_for_callee(&f.crate_name, &f.name);
        if summary.is_some_and(|s| !s.transitive_effects.is_empty() || !s.mutates_params.is_empty())
        {
            impure.insert(f.def_id);
        }
        if !f.is_proof()
            && (summary.is_some_and(|s| s.in_recursive_scc)
                || !matches!(f.body.as_slice(), [stmt] if matches!(stmt.kind, S::Return(_))))
        {
            unsupported.insert(f.def_id);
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
    for rejected in [&mut impure, &mut unsupported] {
        let mut pending: Vec<_> = rejected.iter().copied().collect();
        while let Some(id) = pending.pop() {
            for &caller in callers.get(&id).into_iter().flatten() {
                if rejected.insert(caller) {
                    pending.push(caller);
                }
            }
        }
    }
    let proofs = fns
        .iter()
        .filter(|f| f.is_proof())
        .map(|f| (f.def_id, f.def_id, f.span));
    for (owner, id, span) in calls.iter().copied().chain(proofs) {
        let name = &env.defs.get(id).name;
        let runtime = env
            .sigs
            .get(&id)
            .and_then(|s| s.decl)
            .is_some_and(|f| !f.is_proof());
        let message = if impure.contains(&id) {
            let mut message = format!("proof depends on impure function {name}");
            if runtime {
                message.push_str("; remove effects and mutations, then mark helper as `ghost fn`");
            }
            message
        } else if runtime && unsupported.contains(&id) {
            format!(
                "proof requires {name} and its runtime helpers to be non-recursive with a single \
                 `ret` expression; simplify the body or mark helper as `ghost fn`"
            )
        } else {
            continue;
        };
        let decl = env.defs.get(owner);
        errors.push(HirError {
            code: "E_PROOF_PURITY",
            owner_crate: decl.crate_name.clone(),
            function: decl.name.clone(),
            span,
            message,
        });
    }
}

#[cfg(test)]
mod privacy_tests {
    use crate::build_hir;
    use std::collections::BTreeSet;
    use word_parse::{lexer::tokenize, Parser};

    fn check(source: &str, expected: &[&str]) {
        let mut program = Parser::new(tokenize(source).unwrap())
            .parse_program()
            .unwrap();
        program.structs[0].crate_name = "library".into();
        for s in &mut program.structs[1..] {
            s.crate_name = "client".into();
        }
        for f in &mut program.functions {
            f.crate_name = "client".into();
        }
        for i in &mut program.ifaces {
            i.crate_name = "client".into();
        }
        for i in &mut program.iface_impls {
            i.crate_name = "client".into();
        }
        let hir = build_hir(&program);
        assert_eq!(
            hir.errors.iter().map(|e| e.code).collect::<BTreeSet<_>>(),
            expected.iter().copied().collect(),
            "{source}\n{:?}",
            hir.errors
        );
        assert_eq!(
            hir.validate_complete().is_ok(),
            expected.is_empty(),
            "{source}"
        );
    }

    #[test]
    fn quantified_implication_accepts_adjacent_slice_indices() {
        let source = "fn sorted(view xs: Slice<i64>, n: i64)
            req forall j in 0..n => (j + 1 < n ==> xs[j] <= xs[j + 1]) {}";
        let program = Parser::new(tokenize(source).unwrap())
            .parse_program()
            .unwrap();
        let hir = build_hir(&program);
        assert!(hir.errors.is_empty(), "{:?}", hir.errors);
        hir.validate_complete().unwrap();
    }

    #[test]
    fn proof_sites_accept_single_return_helpers_and_ghost_bodies() {
        let program = Parser::new(
            tokenize(
                "fn positive(x: i64) -> bool { ret x > 0; }
                 fn helper(x: i64) -> bool { ret positive(x); }
                 ghost fn spec(x: i64) -> bool { let ok = helper(x); ret ok; }
                 fn f(x: i64) -> i64 req helper(x) ens helper(ret) {
                     while false inv helper(x) {}
                     assert(helper(x) && spec(x));
                     ret x;
                 }",
            )
            .unwrap(),
        )
        .parse_program()
        .unwrap();
        let hir = build_hir(&program);
        assert!(hir.errors.is_empty(), "{:?}", hir.errors);
        hir.validate_complete().unwrap();
    }

    #[test]
    fn unsupported_contract_call_suggests_ghost_helper() {
        for helper in [
            "fn helper() -> bool eff { clock } { ret true; }",
            "fn helper() -> bool { let ok = true; ret ok; }",
            "fn helper() -> bool { ret helper(); }",
            "fn helper() -> bool { ret other(); } fn other() -> bool { ret helper(); }",
            "fn helper() -> bool { ret other(); } fn other() -> bool { ret other(); }",
        ] {
            let source = format!("{helper} fn f() req helper() {{}}");
            let program = Parser::new(tokenize(&source).unwrap())
                .parse_program()
                .unwrap();
            let hir = build_hir(&program);
            assert!(
                hir.errors.iter().any(|e| e.code == "E_PROOF_PURITY"
                    && e.function == "f"
                    && e.message.contains("mark helper as `ghost fn`")),
                "{source}\n{:?}",
                hir.errors
            );
        }
    }

    #[test]
    fn proof_privacy_uses_the_receiver_declaration() {
        let declarations = "pub opaque struct Cell<T> { inner: T }
            model value: T = inner
            opaque struct Local { inner: i64 }
            fn read(view c: Cell<i64>, view other: Local) -> i64";
        check(
            &format!("{declarations} req c.value == other.inner {{ ret 0; }}"),
            &[],
        );
        for (expr, expected) in [
            (
                "c.inner",
                &["E_OPAQUE_FIELD_IN_CONTRACT", "E_PROOF_PURITY"][..],
            ),
            ("c.value", &["E_PROOF_PURITY"][..]),
            ("other.inner", &["E_PROOF_PURITY"][..]),
        ] {
            check(
                &format!(
                    "{declarations} req if true {{ {expr} >= 0 }} else {{ false }} {{ ret 0; }}"
                ),
                expected,
            );
        }
    }

    #[test]
    fn proof_privacy_checks_all_receiver_instances() {
        let declarations = "pub opaque struct Hidden { n: i64 }
            struct Visible { n: i64 }
            iface Read { fn read(view self) -> i64 req if true { self.n >= 0 } else { false }; }
            impl Read for Visible { fn read(view s: Visible) -> i64 { ret 0; } }";
        check(declarations, &["E_PROOF_PURITY"]);
        let hidden = "impl Read for Hidden { fn read(view s: Hidden) -> i64 { ret 0; } }";
        check(
            &format!("{declarations} {hidden}"),
            &["E_OPAQUE_FIELD_IN_CONTRACT", "E_PROOF_PURITY"],
        );
    }

    #[test]
    fn model_privacy_does_not_enable_unbounded_projections() {
        let declarations = "pub opaque struct Hidden { n: i64 }
            struct Visible { n: i64 }
            struct Wrapper<T> { item: T }
            model projected: i64 = item.n
            fn visible(view w: Wrapper<Visible>) {}";
        check(declarations, &["E_HIR_FIELD", "E_PROOF_TYPE"]);
        check(
            &format!("{declarations} fn hidden(view w: Wrapper<Hidden>) {{}}"),
            &["E_OPAQUE_FIELD_IN_CONTRACT", "E_HIR_FIELD", "E_PROOF_TYPE"],
        );
    }
}
