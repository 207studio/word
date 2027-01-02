use word_ast::ast::{Expr, ExprKind, Span, Type};

use crate::hir::{HirCallTarget, HirExpr, HirExprKind, IntrinsicKind};
use crate::ids::{DefId, DefKind};
use crate::intrinsics::{self, Intrinsic, ResultRule};
use crate::ty::HirTy;
use crate::typeck::{self, substitute, zip_subst, Solver, Subst};

use super::Builder;

type Typed = (HirExprKind, HirTy);

#[derive(Clone, Copy)]
pub(crate) struct Goal<'a> {
    pub span: Span,
    pub want: Option<&'a HirTy>,
    pub type_args: &'a [Type],
}

impl<'a> Goal<'a> {
    pub(crate) fn new(e: &Expr, want: Option<&'a HirTy>, type_args: &'a [Type]) -> Self {
        Self {
            span: e.span,
            want,
            type_args,
        }
    }
}

struct Signature<'s> {
    decl: Option<&'s word_ast::FnDecl>,
    type_params: &'s [String],
    params: &'s [HirTy],
    ret: &'s HirTy,
}

struct Solution {
    type_args: Vec<HirTy>,
    values: Vec<HirExpr>,
    ret: HirTy,
}

struct Seed {
    bound: Subst,
    explicit: Vec<HirTy>,
}

fn base_name(name: &str) -> &str {
    let head = name.split('<').next().unwrap_or(name);
    let head = head.rsplit("::").next().unwrap_or(head);
    head.rsplit_once("__").map_or(head, |(_, tail)| tail)
}

impl Builder<'_, '_> {
    fn needs_context(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                args.is_empty()
                    && type_args.is_empty()
                    && self
                        .env
                        .defs
                        .lookup_fn(self.crate_name, callee)
                        .and_then(|id| self.env.sigs.get(&id))
                        .is_some_and(|s| !s.type_params.is_empty())
            }
            _ => typeck::needs_context(e),
        }
    }

    fn solve(
        &mut self,
        sig: &Signature<'_>,
        args: &[&Expr],
        want: Option<&HirTy>,
        seed: Seed,
    ) -> Solution {
        let mut solver = Solver::new(sig.type_params);
        solver.found = seed.bound;
        let open = sig
            .type_params
            .iter()
            .filter(|p| !solver.found.contains_key(*p))
            .filter(|p| {
                self.planning.is_none()
                    || !sig.decl.is_some_and(|f| {
                        f.type_bounds.iter().any(|(name, bounds)| {
                            name == *p && bounds.iter().any(|b| b.callable().is_some())
                        })
                    })
            })
            .cloned()
            .collect::<Vec<_>>();
        if self.site != super::proof::Site::Runtime && seed.explicit.len() > open.len() {
            let span = args
                .first()
                .map_or_else(|| self.env.defs.get(self.def).span, |a| a.span);
            self.error("E_PROOF_TYPE", span, "too many proof type arguments".into());
        }
        solver.found.extend(zip_subst(&open, &seed.explicit));
        let nominal = matches!(sig.ret, HirTy::Struct(_, a) | HirTy::Enum(_, a) if !a.is_empty())
            || matches!(sig.ret, HirTy::Seq(_) | HirTy::Map(..));
        if let Some(want) = want.filter(|_| nominal) {
            solver.unify(sig.ret, want);
        }
        let offsets = self.planning.as_ref().map(|p| p.argument_offsets(args));
        let callbacks = self.callback_arguments(sig.decl, sig.params, args, &mut solver);
        let mut values: Vec<Option<HirExpr>> = args.iter().map(|_| None).collect();
        for deferred in [false, true] {
            if deferred && !solver.solved(sig.ret) {
                if let Some(want) = want {
                    solver.unify(sig.ret, want);
                }
            }
            for (i, arg) in args.iter().enumerate() {
                if callbacks.iter().any(|c| c.index == i) || self.needs_context(arg) != deferred {
                    continue;
                }
                let pattern = sig.params.get(i);
                let expected = pattern.and_then(|p| solver.expectation(p));
                if let (Some(planning), Some(offsets)) = (&mut self.planning, &offsets) {
                    planning.seek(offsets[i]);
                }
                let value = self.expr(arg, expected.as_ref());
                if let Some(p) = pattern {
                    solver.unify(p, &value.ty);
                }
                values[i] = Some(value);
            }
        }
        if let Some(want) = want {
            solver.unify(sig.ret, want);
        }
        if !callbacks.is_empty() {
            for (pattern, value) in sig.params.iter().zip(&values) {
                if let (Some(ty), Some(value)) = (solver.expectation(pattern), value) {
                    if !typeck::is_unknown(&value.ty) && !typeck::flows_into(value, &ty) {
                        self.infer_error(value.span, "conflicting argument types for callback");
                    }
                }
            }
            self.solve_callbacks(
                callbacks,
                &mut solver,
                &mut values,
                offsets.as_deref().expect("callback sites"),
            );
        }
        if let (Some(planning), Some(offsets)) = (&mut self.planning, offsets) {
            planning.seek(offsets[args.len()]);
        }
        let type_args = solver.args();
        let subst = zip_subst(sig.type_params, &type_args);
        let mut values: Vec<HirExpr> = values.into_iter().flatten().collect();
        for (i, value) in values.iter_mut().enumerate() {
            if let (Some(p), true) = (sig.params.get(i), self.needs_context(args[i])) {
                let target = substitute(p, &subst);
                if !typeck::is_unknown(&target) {
                    typeck::adapt(value, &target);
                }
            }
        }
        let ret = substitute(sig.ret, &subst);
        Solution {
            ret,
            type_args,
            values,
        }
    }

    fn bounded(&mut self, ty: HirTy, span: Span) -> HirTy {
        if typeck::within_budget(&ty) {
            return ty;
        }
        let message = "inferred type is too large".to_string();
        self.error("E_HIR_TYPE", span, message);
        typeck::unknown("oversized type")
    }

    fn explicit_types(&mut self, goal: &Goal<'_>) -> Vec<HirTy> {
        goal.type_args
            .iter()
            .map(|t| self.ty(t, goal.span))
            .collect()
    }

    pub(crate) fn struct_lit(
        &mut self,
        goal: Goal<'_>,
        name: &str,
        fields: &[(String, Expr)],
    ) -> Typed {
        let env = self.env;
        let def = env.defs.lookup(DefKind::Struct, self.crate_name, name);
        let decl = def.and_then(|id| env.struct_of(id));
        let mut params = Vec::with_capacity(fields.len());
        for (field, _) in fields {
            let declared = decl.and_then(|d| d.fields.iter().find(|(n, _)| n == field));
            if declared.is_none() {
                self.error(
                    "E_HIR_FIELD",
                    goal.span,
                    format!("unknown field `{}`", field),
                );
            }
            params.push(declared.map_or_else(|| typeck::unknown(field), |(_, t)| t.clone()));
        }
        let type_params = decl.map_or(&[][..], |d| d.type_params.as_slice());
        let ret = def.map_or_else(
            || typeck::unknown(name),
            |id| {
                HirTy::Struct(
                    id,
                    type_params.iter().cloned().map(HirTy::TypeParam).collect(),
                )
            },
        );
        if def.is_none() {
            self.error(
                "E_HIR_NAME",
                goal.span,
                format!("unknown struct `{}`", name),
            );
        }
        let seed = Seed {
            bound: Subst::new(),
            explicit: self.explicit_types(&goal),
        };
        let args: Vec<&Expr> = fields.iter().map(|(_, v)| v).collect();
        let tuple = word_ast::tuple_arity(name) == Some(fields.len());
        if tuple && !type_params.is_empty() {
            let context = match goal.want {
                Some(HirTy::Struct(id, args)) if Some(*id) == def => args.as_slice(),
                _ => &seed.explicit,
            };
            let targets = zip_subst(type_params, context);
            for param in &mut params {
                *param = substitute(param, &targets);
            }
        }
        let sig = Signature {
            decl: None,
            type_params,
            params: &params,
            ret: &ret,
        };
        let mut solved = self.solve(&sig, &args, goal.want, seed);
        if tuple {
            for ((field, _), (target, value)) in
                fields.iter().zip(params.iter().zip(&solved.values))
            {
                if matches!(target, HirTy::TypeParam(p) if type_params.contains(p))
                    || typeck::is_unknown(target)
                    || typeck::is_unknown(&value.ty)
                    || &value.ty == target
                    || typeck::literal_of(value).numeric && typeck::flows_into(value, target)
                {
                    continue;
                }
                let display = |ty: &HirTy| ty.to_ast_in(&env.defs, self.crate_name).display();
                self.error(
                    "E_TYPE_MISMATCH",
                    value.span,
                    format!(
                        "tuple element {field} expects `{}`, found `{}`",
                        display(target),
                        display(&value.ty)
                    ),
                );
            }
        }
        solved.ret = self.bounded(solved.ret, goal.span);
        let fields = fields
            .iter()
            .map(|(n, _)| n.clone())
            .zip(solved.values)
            .collect();
        (
            HirExprKind::StructLit {
                def,
                name: name.to_string(),
                fields,
            },
            solved.ret,
        )
    }

    pub(crate) fn enum_variant(
        &mut self,
        goal: Goal<'_>,
        enum_name: &str,
        variant: &str,
        payload: Option<&Expr>,
    ) -> Typed {
        let env = self.env;
        let def = if enum_name.is_empty() {
            match goal.want {
                Some(HirTy::Enum(id, _)) => Some(*id),
                _ => None,
            }
        } else {
            env.defs.lookup(DefKind::Enum, self.crate_name, enum_name)
        };
        let decl = def.and_then(|id| env.enum_of(id));
        let declared = decl.and_then(|d| d.variants.iter().find(|v| v.name == variant));
        if declared.is_none() {
            let message = format!("unknown variant `{}::{}`", enum_name, variant);
            let code = if self.site == super::proof::Site::Runtime {
                "E_HIR_NAME"
            } else {
                "E_PROOF_TYPE"
            };
            self.error(code, goal.span, message);
        }
        let type_params = decl.map_or(&[][..], |d| d.type_params.as_slice());
        let ret = def.map_or_else(
            || typeck::unknown(enum_name),
            |id| {
                HirTy::Enum(
                    id,
                    type_params.iter().cloned().map(HirTy::TypeParam).collect(),
                )
            },
        );
        let params: Vec<HirTy> = declared
            .and_then(|v| v.payload.clone())
            .into_iter()
            .collect();
        let seed = Seed {
            bound: Subst::new(),
            explicit: self.explicit_types(&goal),
        };
        let args: Vec<&Expr> = payload.into_iter().collect();
        let sig = Signature {
            decl: None,
            type_params,
            params: &params,
            ret: &ret,
        };
        let mut solved = self.solve(&sig, &args, goal.want, seed);
        solved.ret = self.bounded(solved.ret, goal.span);
        (
            HirExprKind::EnumVariant {
                def,
                enum_name: enum_name.to_string(),
                variant: variant.to_string(),
                payload: solved.values.into_iter().next().map(Box::new),
            },
            solved.ret,
        )
    }

    pub(crate) fn call(&mut self, goal: Goal<'_>, callee: &str, args: &[Expr]) -> Typed {
        let refs: Vec<&Expr> = args.iter().collect();
        let (target, values, ty) = self.call_target(goal, callee, &refs);
        (
            HirExprKind::Call {
                target,
                args: values,
            },
            ty,
        )
    }

    fn call_target(
        &mut self,
        goal: Goal<'_>,
        callee: &str,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        if let Some(result) = self.proof_builtin(goal, callee, args) {
            return result;
        }
        if let Some(local) = self.locals.lookup(callee) {
            if self.ghosts.contains(&local.id) {
                self.error(
                    "E_PROOF_ESCAPE",
                    goal.span,
                    "a proof binding is not callable".into(),
                );
            }
            return self.local_call(callee, args, goal.span);
        }
        if let Some(rest) = callee.strip_prefix("__iface::") {
            if let Some((iface, method)) = rest.rsplit_once("::") {
                if let Some(id) = self.env.defs.lookup(DefKind::Iface, self.crate_name, iface) {
                    let types = self.explicit_types(&goal);
                    return self.iface_call(id, method, types, args);
                }
            }
        }
        if let Some(id) = self.env.defs.lookup_fn(self.crate_name, callee) {
            let explicit = self.explicit_types(&goal);
            return self.direct_call(
                id,
                args,
                goal.want,
                Seed {
                    bound: Subst::new(),
                    explicit,
                },
            );
        }
        if let Some(intrinsic) = intrinsics::lookup(callee) {
            return self.intrinsic_call(goal, intrinsic, callee, args);
        }
        if let Some((owner, method)) = callee.rsplit_once("::") {
            if let Some(found) = self.qualified_call(goal, owner, method, args) {
                return found;
            }
        }
        self.unresolved_call(goal, callee, args)
    }

    fn unresolved_call(
        &mut self,
        goal: Goal<'_>,
        callee: &str,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let types = self.explicit_types(&goal);
        let values = args.iter().map(|a| self.expr(a, None)).collect();
        self.error(
            "E_HIR_CALL",
            goal.span,
            format!("unknown function `{}`", callee),
        );
        (
            HirCallTarget::Unresolved(callee.to_string(), types),
            values,
            typeck::unknown(callee),
        )
    }

    fn direct_call(
        &mut self,
        id: DefId,
        args: &[&Expr],
        want: Option<&HirTy>,
        seed: Seed,
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let env = self.env;
        let Some(sig) = env.sigs.get(&id) else {
            let values = args.iter().map(|a| self.expr(a, None)).collect();
            return (
                HirCallTarget::Direct(id, Vec::new()),
                values,
                typeck::unknown("signature"),
            );
        };
        let sig = Signature {
            decl: sig.decl,
            type_params: &sig.type_params,
            params: &sig.params,
            ret: &sig.ret,
        };
        let solved = self.solve(&sig, args, want, seed);
        let span = args.first().map_or(Span::new(0, 0), |a| a.span);
        (
            HirCallTarget::Direct(id, solved.type_args),
            solved.values,
            self.bounded(solved.ret, span),
        )
    }

    fn iface_call(
        &mut self,
        iface: DefId,
        method: &str,
        type_args: Vec<HirTy>,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let (params, ret) = self.iface_signature(iface, method, &type_args);
        let mut values = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            values.push(self.expr(arg, params.get(i)));
        }
        let target = HirCallTarget::Iface {
            iface,
            method_name: method.to_string(),
            type_args,
        };
        (target, values, ret)
    }

    fn iface_signature(
        &mut self,
        iface: DefId,
        method: &str,
        type_args: &[HirTy],
    ) -> (Vec<HirTy>, HirTy) {
        let env = self.env;
        let found = env
            .ifaces
            .get(&iface)
            .and_then(|d| d.methods.iter().find(|m| m.name == method).map(|m| (d, m)));
        let Some((decl, m)) = found else {
            return (Vec::new(), typeck::unknown(method));
        };
        let names: Vec<String> = std::iter::once("Self".to_string())
            .chain(decl.type_params.iter().cloned())
            .collect();
        let subst = zip_subst(&names, type_args);
        let resolve = |ty: &Type| {
            let ty = env
                .resolve(ty, &decl.crate_name, &names)
                .unwrap_or_else(typeck::unknown);
            substitute(&ty, &subst)
        };
        let params = m.params.iter().map(|p| resolve(&p.ty)).collect();
        (params, resolve(&m.ret_ty))
    }

    fn qualified_call(
        &mut self,
        goal: Goal<'_>,
        owner: &str,
        method: &str,
        args: &[&Expr],
    ) -> Option<(HirCallTarget, Vec<HirExpr>, HirTy)> {
        let env = self.env;
        let bounds = self.bounds;
        if let Some((iface, iface_args)) = env.bound_method(self.crate_name, bounds, owner, method)
        {
            let mut types = vec![HirTy::TypeParam(owner.to_string())];
            types.extend(iface_args.iter().map(|t| self.ty(t, goal.span)));
            return Some(self.iface_call(iface, method, types, args));
        }
        let mut candidates = env
            .methods
            .get(method)?
            .iter()
            .filter(|m| base_name(&m.owner) == base_name(owner));
        let id = candidates.next()?.def;
        if self.planning.is_some() && candidates.next().is_some() {
            return None;
        }
        let explicit = self.explicit_types(&goal);
        Some(self.direct_call(
            id,
            args,
            goal.want,
            Seed {
                bound: Subst::new(),
                explicit,
            },
        ))
    }

    pub(crate) fn method_call(
        &mut self,
        goal: Goal<'_>,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
    ) -> Typed {
        let receiver_value = self.boxed(receiver, None);
        let refs: Vec<&Expr> = args.iter().collect();
        let (target, values, ty) = self.method_target(goal, &receiver_value.ty, method, &refs);
        (
            HirExprKind::MethodCall {
                receiver: receiver_value,
                method: method.to_string(),
                target,
                args: values,
            },
            ty,
        )
    }

    fn method_target(
        &mut self,
        goal: Goal<'_>,
        receiver: &HirTy,
        method: &str,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let env = self.env;
        let bounds = self.bounds;
        if let HirTy::TypeParam(param) = receiver {
            if let Some((iface, iface_args)) =
                env.bound_method(self.crate_name, bounds, param, method)
            {
                let mut types = vec![receiver.clone()];
                types.extend(iface_args.iter().map(|t| self.ty(t, goal.span)));
                let (params, ret) = self.iface_signature(iface, method, &types);
                let values = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| self.expr(a, params.get(i + 1)))
                    .collect();
                let target = HirCallTarget::Iface {
                    iface,
                    method_name: method.to_string(),
                    type_args: types,
                };
                return (target, values, ret);
            }
        }
        if matches!(receiver, HirTy::Slice(_)) && args.is_empty() {
            let builtin = match method {
                "len" => Some(("slice.len", HirTy::I64)),
                "is_empty" => Some(("slice.is_empty", HirTy::Bool)),
                _ => None,
            };
            if let Some((name, ty)) = builtin {
                let target =
                    HirCallTarget::Intrinsic(IntrinsicKind::SliceLen, name.to_string(), Vec::new());
                return (target, Vec::new(), ty);
            }
        }
        if let Some((id, bound)) = self.find_method(receiver, method) {
            return self.method_direct(goal, id, bound, args);
        }
        self.unresolved_call(goal, method, args)
    }

    fn find_method(&self, receiver: &HirTy, method: &str) -> Option<(DefId, Subst)> {
        let env = self.env;
        let unify = |id: DefId| {
            let sig = env.sigs.get(&id)?;
            let first = sig.params.first()?;
            let mut solver = Solver::new(&sig.type_params);
            solver.unify(first, receiver);
            (&substitute(first, &solver.found) == receiver).then_some((id, solver.found))
        };
        let mut candidates = env
            .methods
            .get(method)
            .into_iter()
            .flatten()
            .filter_map(|m| unify(m.def));
        let found = candidates.next();
        if self.planning.is_some() && candidates.next().is_some() {
            return None;
        }
        found.or_else(|| unify(env.defs.lookup_fn(self.crate_name, method)?))
    }

    fn method_direct(
        &mut self,
        goal: Goal<'_>,
        id: DefId,
        bound: Subst,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let env = self.env;
        let explicit = self.explicit_types(&goal);
        let Some(sig) = env.sigs.get(&id) else {
            return self.direct_call(id, args, goal.want, Seed { bound, explicit });
        };
        let rest = Signature {
            decl: sig.decl,
            type_params: &sig.type_params,
            params: sig.params.get(1..).unwrap_or(&[]),
            ret: &sig.ret,
        };
        let solved = self.solve(&rest, args, goal.want, Seed { bound, explicit });
        (
            HirCallTarget::Direct(id, solved.type_args),
            solved.values,
            self.bounded(solved.ret, goal.span),
        )
    }

    fn intrinsic_call(
        &mut self,
        goal: Goal<'_>,
        intrinsic: Intrinsic,
        callee: &str,
        args: &[&Expr],
    ) -> (HirCallTarget, Vec<HirExpr>, HirTy) {
        let types = self.explicit_types(&goal);
        let (values, ty) = match intrinsic.result {
            rule if intrinsic.kind == IntrinsicKind::Other => {
                let input = if rule == ResultRule::UnsignedWord {
                    HirTy::I64
                } else {
                    HirTy::U64
                };
                let values: Vec<_> = args.iter().map(|a| self.expr(a, Some(&input))).collect();
                if !types.is_empty() || !matches!(values.as_slice(), [arg] if arg.ty == input) {
                    self.error("E_HIR_CALL",goal.span,format!("builtin `{callee}` requires one {input:?} argument and no type arguments"));
                }
                let ty = self.intrinsic_result(rule, &types, &values);
                (values, ty)
            }
            ResultRule::Numeric if args.len() == 2 => self.numeric_args(args, goal.want),
            ResultRule::Old => {
                let site = self.site;
                if self.in_loop_invariant {
                    self.error(
                        "E_OLD_POSITION",
                        goal.span,
                        "old(...) is only allowed in `ens` postconditions; bind a local variable before the loop to reference pre-loop values in `inv`".into(),
                    );
                } else if !self.ret_visible || !types.is_empty() || args.len() != 1 {
                    self.error(
                        "E_OLD_POSITION",
                        goal.span,
                        "old requires one argument in a postcondition".into(),
                    );
                }
                self.enter_proof();
                let values: Vec<HirExpr> = args.iter().map(|a| self.expr(a, goal.want)).collect();
                self.site = site;
                let ty = first_type(&values);
                (values, ty)
            }
            rule => {
                let values = self.intrinsic_args(intrinsic.kind, &types, args);
                let ty = self.intrinsic_result(rule, &types, &values);
                (values, ty)
            }
        };
        if typeck::is_unknown(&ty) && !values.iter().any(|v| typeck::is_unknown(&v.ty)) {
            let message = format!("cannot type builtin `{}`", callee);
            self.error("E_HIR_CALL", goal.span, message);
        }
        (
            HirCallTarget::Intrinsic(intrinsic.kind, callee.to_string(), types),
            values,
            ty,
        )
    }

    fn numeric_args(&mut self, args: &[&Expr], want: Option<&HirTy>) -> (Vec<HirExpr>, HirTy) {
        let mut a = self.expr(args[0], None);
        let literal = typeck::literal_of(&a);
        let hint = if literal.numeric || self.computes_in_word(args[1]) {
            want.cloned()
        } else {
            Some(a.ty.clone())
        };
        let mut b = self.expr(args[1], hint.as_ref());
        let ty = typeck::binop_type(word_ast::ast::BinOp::Add, &mut a, literal, &mut b, want);
        (vec![a, b], ty)
    }

    fn intrinsic_args(
        &mut self,
        kind: IntrinsicKind,
        types: &[HirTy],
        args: &[&Expr],
    ) -> Vec<HirExpr> {
        let mut values: Vec<HirExpr> = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let want = match (kind, i) {
                (IntrinsicKind::SliceSet, 2) => {
                    values.first().and_then(|c| typeck::element(&c.ty)).cloned()
                }
                (IntrinsicKind::MemPut, 2) => types.first().cloned(),
                (IntrinsicKind::FloatByte, 1) => Some(HirTy::I64),
                (IntrinsicKind::Thread, 1) => self.spawn_param(values.first()),
                _ => None,
            };
            values.push(self.expr(arg, want.as_ref()));
        }
        values
    }

    fn spawn_param(&self, target: Option<&HirExpr>) -> Option<HirTy> {
        let HirExprKind::Var {
            res: crate::hir::HirVarRef::Const(id),
            ..
        } = &target?.kind
        else {
            return None;
        };
        self.env.sigs.get(id)?.params.first().cloned()
    }

    fn intrinsic_result(&self, rule: ResultRule, types: &[HirTy], values: &[HirExpr]) -> HirTy {
        let missing = || typeck::unknown("builtin result");
        let elem = || values.first().and_then(|v| typeck::element(&v.ty)).cloned();
        match rule {
            ResultRule::UnsignedWord => HirTy::U64,
            ResultRule::Float64 => HirTy::F64,
            ResultRule::Word => HirTy::I64,
            ResultRule::Byte => HirTy::U8,
            ResultRule::Unit => HirTy::Unit,
            ResultRule::Bytes => typeck::bytes(),
            ResultRule::ThreadRunning => {
                self.env
                    .resource_named(self.crate_name, "Thread", "Running")
            }
            ResultRule::OsResult(name) => self.env.enum_named(self.crate_name, name),
            ResultRule::SameAsFirst | ResultRule::Old => first_type(values),
            ResultRule::ElemOfFirst => elem().unwrap_or_else(missing),
            ResultRule::SliceOfFirstElem => {
                elem().map_or_else(missing, |e| HirTy::Slice(Box::new(e)))
            }
            ResultRule::TypeArg => types.first().cloned().unwrap_or_else(missing),
            ResultRule::SliceOfTypeArg => types
                .first()
                .map_or_else(missing, |t| HirTy::Slice(Box::new(t.clone()))),
            ResultRule::Numeric => missing(),
        }
    }
}

fn first_type(values: &[HirExpr]) -> HirTy {
    values
        .first()
        .map_or_else(|| typeck::unknown("builtin argument"), |v| v.ty.clone())
}
