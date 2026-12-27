use super::{entry_bindings, storage_extent, Column, Subst};
use crate::state::VerifyState;
use crate::summary::field_path;
use crate::UnitCx;
use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, StructDecl, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

pub(crate) fn trusted_clause(expr: &Expr) -> Option<&Expr> {
    storage_extent(expr)
}

impl UnitCx<'_, '_> {
    fn bridge_owner(&self, decl: &StructDecl) -> bool {
        let sealed = |name: &str| {
            self.cap_policy
                .sealed
                .get(name)
                .is_some_and(|effects| effects.contains("raw_mem"))
        };
        if !decl.is_opaque {
            return false;
        }
        if sealed(&decl.crate_name) {
            return true;
        }
        let Some(sources) = self.cap_policy.model_sources.get(&decl.crate_name) else {
            return false;
        };
        decl.fields.iter().any(|(_, ty)| {
            let (Type::Struct(name) | Type::Generic { name, .. }) = ty else {
                return false;
            };
            self.types
                .struct_decl(&decl.crate_name, name)
                .is_some_and(|inner| {
                    inner.is_opaque
                        && sources.contains(&inner.crate_name)
                        && sealed(&inner.crate_name)
                })
        })
    }

    pub(crate) fn model_item_errors(&self) -> Vec<word_verify_contracts::ItemIssue> {
        let mut errors = Vec::new();
        for decl in &self.program.structs {
            for field in &decl.models {
                if let Some(size) = storage_extent(&field.expr) {
                    if field.is_ghost
                        || !self.bridge_owner(decl)
                        || !matches!(&field.ty, Type::Generic{name,..} if matches!(name.as_str(),"Seq"|"Map"))
                        || field_path(size).is_none()
                    {
                        errors.push(("E_MODEL_AUTHORITY",decl.name.clone(),decl.crate_name.clone(),field.span,
                            "a storage model requires an opaque owner with a sealed raw memory representation and a length field".into()));
                    }
                }
            }
        }
        for f in &self.program.functions {
            for clause in &f.ensures {
                let Some(predicate) = trusted_clause(clause) else {
                    continue;
                };
                if !self.permitted_bridge(f, predicate) {
                    errors.push(("E_MODEL_AUTHORITY",f.name.clone(),f.crate_name.clone(),clause.span,
                        "a trusted model clause must relate a declared storage model of its own representation".into()));
                }
            }
        }
        errors
    }

    fn permitted_bridge(&self, f: &FnDecl, predicate: &Expr) -> bool {
        if f.is_proof() {
            return false;
        }
        f.params
            .iter()
            .map(|p| (p.name.as_str(), &p.ty))
            .chain([("ret", &f.ret_ty)])
            .any(|(name, ty)| {
                let (Type::Struct(owner) | Type::Generic { name: owner, .. }) = ty else {
                    return false;
                };
                let Some(decl) = self.types.struct_decl(&f.crate_name, owner) else {
                    return false;
                };
                if decl.crate_name != f.crate_name || !self.bridge_owner(decl) {
                    return false;
                }
                decl.models
                    .iter()
                    .filter(|m| storage_extent(&m.expr).is_some())
                    .any(|m| {
                        let target = format!("{name}.{}", m.name);
                        let mut pending = vec![predicate];
                        while let Some(expr) = pending.pop() {
                            if field_path(expr).as_ref() == Some(&target) {
                                return true;
                            }
                            pending.extend(crate::own::children(expr));
                        }
                        false
                    })
            })
    }

    fn collection_operand(&self, e: &Expr, st: &VerifyState) -> Option<Type> {
        let path = field_path(e)?;
        let path = crate::old::old_path(&path).unwrap_or(&path);
        let ty = self.resolve_ssa_key_type(st, path).or_else(|| {
            self.resolve_model_path(st, st.var_types.get("ret"), path, e.span)
                .map(|(t, _)| t)
        })?;
        matches!(&ty,Type::Generic{name,..} if matches!(name.as_str(),"Seq"|"Map")).then_some(ty)
    }

    pub(super) fn sequence_equality(
        &self,
        a: &Expr,
        b: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Formula> {
        let (xs, n) = self.sequence_model(a, st, subst)?;
        let (ys, m) = self.sequence_model(b, st, subst)?;
        let size = Formula::eq(n.clone(), m);
        if xs == ys {
            return Some(size);
        }
        let mut th = self.theory.borrow_mut();
        let binder = th.binder();
        let at = LinExpr::var(&binder);
        let same = Formula::eq(th.select(&xs, at.clone()), th.select(&ys, at));
        let range = Range {
            lower: LinExpr::constant(0),
            upper: n,
            inclusive: false,
        };
        let all = th.quantify(true, binder, range, same);
        Some(Formula::And(vec![size, all]))
    }

    pub(crate) fn assume_sequence_identity(&self, st: &mut VerifyState, clause: &Expr) {
        let ExprKind::BinOp(BinOp::Eq, l, r) = &clause.kind else {
            return;
        };
        let is_seq = |e: &Expr| {
            self.collection_operand(e, st)
                .is_some_and(|t| t.collection_kind() == Some(word_ast::CollectionKind::Vector))
        };
        if !is_seq(l) && !is_seq(r) {
            return;
        }
        let atom = |e| {
            self.sequence_model(e, st, &Subst::new())
                .map(|(array, n)| self.sequence_atom(st, &array, n))
        };
        if let (Some(a), Some(b)) = (atom(l), atom(r)) {
            st.path_conds.push(Formula::eq(a, b));
        }
    }

    pub(crate) fn model_equality(
        &self,
        op: BinOp,
        a: &Expr,
        b: &Expr,
        st: &VerifyState,
        subst: &Subst,
    ) -> Option<Option<(Formula, Formula)>> {
        let model = self
            .collection_operand(a, st)
            .or_else(|| self.collection_operand(b, st))?;
        let Type::Generic { name, .. } = model else {
            return None;
        };
        let equal = || {
            if name == "Seq" {
                return self.sequence_equality(a, b, st, subst);
            }
            let x = self.map_model(a, st, subst)?;
            let y = self.map_model(b, st, subst)?;
            if x.domain == y.domain && (x.values == y.values || x.domain == "$empty_domain") {
                return Some(Formula::eq(x.len, y.len));
            }
            None
        };
        Some(equal().map(|same| {
            let other = Formula::negation(same.clone());
            if op == BinOp::Eq {
                (same, other)
            } else {
                (other, same)
            }
        }))
    }

    pub(crate) fn assume_model_update(
        &self,
        sig: &FnDecl,
        clause: &Expr,
        st: &mut VerifyState,
        view: &mut VerifyState,
        subst: &Subst,
    ) -> Option<Formula> {
        let ExprKind::BinOp(BinOp::Eq, l, r) = &clause.kind else {
            return None;
        };
        let (target, value) = [(&**l, &**r), (&**r, &**l)]
            .into_iter()
            .find(|(target, _)| {
                let Some(path) = field_path(target) else {
                    return false;
                };
                let root = path.split('.').next();
                (root == Some("ret")
                    || sig
                        .params
                        .iter()
                        .any(|p| p.ownership == Ownership::Inout && Some(p.name.as_str()) == root))
                    && (self.collection_operand(target, view).is_some()
                        || self
                            .resolve_ssa_key_type(view, &path)
                            .is_some_and(|ty| self.key_model(&view.crate_name, &ty).is_some()))
            })?;
        let dest = self.location(target, view, subst)?;
        if entry_bindings(subst)?
            .values()
            .any(|v| crate::state::single_var(v) == Some(dest.id.as_str()))
        {
            return None;
        }
        let Type::Generic { name, .. } = dest.ty else {
            return None;
        };
        let len = LinExpr::var(&dest.id);
        if name == "Seq" {
            let (array, n) = self.sequence_model(value, view, subst)?;
            if let ExprKind::Call { callee, .. } = &value.kind {
                if callee == "seq_push" {
                    st.content
                        .insert(format!("$append:{array}"), dest.id.clone());
                }
            }
            let extent = if field_path(value).is_some()
                || matches!(&value.kind,ExprKind::Call {callee,..} if callee=="seq_view")
            {
                n.clone()
            } else {
                len.clone()
            };
            for state in [st, view] {
                state
                    .sequences
                    .insert(dest.id.clone(), (array.clone(), extent.clone()));
            }
            Some(Formula::eq(len, n))
        } else if name == "Map" {
            let map = self.map_model(value, view, subst)?;
            for state in [st, view] {
                state
                    .content
                    .insert(Column::Present.key(&dest.id), map.domain.clone());
                state
                    .content
                    .insert(Column::Values.key(&dest.id), map.values.clone());
            }
            Some(Formula::eq(len, map.len))
        } else {
            None
        }
    }
}
