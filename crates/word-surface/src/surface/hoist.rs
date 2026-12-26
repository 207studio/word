use std::collections::{HashMap, HashSet};

use word_ast::ast::*;

use super::{
    classify_try_ret, expr_has_control, expr_mutates_var_with_map, is_copyable_ty,
    is_pod_hoistable_ty, is_pure_value_pod, known_ty, needs_value_hoist, place_root_name,
    ControlDesugar, Mutations, ParamPlaceMap,
};

impl<'a> ControlDesugar<'a> {
    pub(super) fn new(
        ret_ty: &Type,
        places: &'a ParamPlaceMap,
        item_names: &'a HashSet<String>,
        used_names: HashSet<String>,
        copy_tps: HashSet<String>,
        var_tys: HashMap<String, Type>,
    ) -> Self {
        Self {
            next_id: 0,
            ret_try: classify_try_ret(ret_ty),
            places,
            item_names,
            used_names,
            copy_tps,
            var_tys,
        }
    }

    pub(super) fn infer_value_ty(&self, expr: &Expr) -> Option<Type> {
        self.places.types.infer_expr_ty(expr, &self.var_tys)
    }

    pub(super) fn caller_place_is_scalar(&self, expr: &Expr) -> bool {
        self.infer_value_ty(expr)
            .is_some_and(|t| t.is_numeric() || t == Type::Bool)
    }

    pub(super) fn caller_place_is_pod(&self, expr: &Expr) -> bool {
        self.infer_value_ty(expr).is_some_and(|t| match &t {
            Type::TypeParam(tp) => self.copy_tps.contains(tp),
            other => is_pod_hoistable_ty(other, &self.places.non_pod),
        })
    }

    pub(super) fn caller_place_is_pure_pod(&self, expr: &Expr) -> bool {
        self.infer_value_ty(expr).is_some_and(|t| {
            is_pure_value_pod(&t, &self.places.non_pod, &self.places.slice_carrying)
        })
    }

    pub(super) fn caller_place_is_type_param(&self, expr: &Expr) -> bool {
        self.infer_value_ty(expr)
            .is_some_and(|t| matches!(t, Type::TypeParam(_)))
    }

    fn place_is_copyable(&self, expr: &Expr) -> bool {
        self.infer_value_ty(expr)
            .is_some_and(|t| is_copyable_ty(&t, &self.places.non_pod, &self.copy_tps))
    }

    fn may_mutate(&self, name: &str, later: &[&Expr], elements: bool) -> bool {
        let mutations = Mutations {
            params: &self.places.fn_inout,
            elements,
        };
        later
            .iter()
            .any(|e| expr_mutates_var_with_map(e, name, mutations))
    }

    pub(super) fn hoist_index_base(
        &mut self,
        base: Expr,
        index: &Expr,
        out: &mut Vec<Stmt>,
    ) -> Expr {
        if !needs_value_hoist(&base) {
            return base;
        }
        let must_snapshot = match place_root_name(&base) {
            None => true,
            Some(root) => self.place_is_copyable(&base) || self.may_mutate(root, &[index], true),
        };
        if must_snapshot {
            self.hoist_expr(base, out)
        } else {
            self.hoist_place_indices(base, out)
        }
    }

    pub(super) fn hoist_index_target(
        &mut self,
        array: String,
        later: &[&Expr],
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> Result<String, String> {
        if !later.iter().any(|e| expr_has_control(e)) || !self.may_mutate(&array, later, false) {
            return Ok(array);
        }
        match known_ty(&self.var_tys, &array) {
            Some(Type::Slice(_)) => {
                let tmp = self.fresh("eval");
                out.push(Stmt {
                    kind: StmtKind::Let {
                        name: tmp.clone(),
                        ownership: Ownership::Copy,
                        ty: Type::Infer,
                        refinement: None,
                        value: Expr {
                            kind: ExprKind::Var(array),
                            span,
                        },
                    },
                    span,
                });
                Ok(tmp)
            }
            Some(_) => Ok(array),
            None => Err(format!(
                "line {}:{}: `{array}` is reassigned while its element is being assigned and its type is unknown here; add a type annotation to `{array}`",
                span.line, span.col
            )),
        }
    }

    pub(super) fn hoist_place_indices(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Expr {
        let span = expr.span;
        match expr.kind {
            ExprKind::Index(base, idx) => {
                let base = self.hoist_place_indices(*base, out);
                let idx = if needs_value_hoist(&idx) {
                    self.hoist_expr(*idx, out)
                } else {
                    *idx
                };
                Expr {
                    kind: ExprKind::Index(Box::new(base), Box::new(idx)),
                    span,
                }
            }
            ExprKind::FieldAccess(base, field) => {
                let base = self.hoist_place_indices(*base, out);
                Expr {
                    kind: ExprKind::FieldAccess(Box::new(base), field),
                    span,
                }
            }
            other => Expr { kind: other, span },
        }
    }

    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let id = self.next_id;
            self.next_id += 1;
            let cand = format!("__{}_{}", prefix, id);
            if !self.item_names.contains(&cand) && self.used_names.insert(cand.clone()) {
                return cand;
            }
        }
    }

    pub(super) fn hoist_expr(&mut self, expr: Expr, out: &mut Vec<Stmt>) -> Expr {
        let span = expr.span;
        let tmp = self.fresh("eval");
        out.push(Stmt {
            kind: StmtKind::Let {
                name: tmp.clone(),
                ownership: Ownership::Copy,
                ty: Type::Infer,
                refinement: None,
                value: expr,
            },
            span,
        });
        Expr {
            kind: ExprKind::Var(tmp),
            span,
        }
    }

    pub(super) fn desugar_stmts(&mut self, stmts: Vec<Stmt>) -> Result<Vec<Stmt>, String> {
        let mut out = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            self.desugar_stmt(stmt, &mut out)?;
        }
        Ok(out)
    }

    pub(super) fn desugar_value_stmts(&mut self, stmts: Vec<Stmt>) -> Result<Vec<Stmt>, String> {
        let saved = self.var_tys.clone();
        let len = stmts.len();
        let mut out = Vec::with_capacity(len);
        for (idx, stmt) in stmts.into_iter().enumerate() {
            if idx + 1 == len {
                if let StmtKind::Expr(expr) = stmt.kind {
                    let span = stmt.span;
                    let val = self.desugar_expr(expr, &mut out)?;
                    out.push(Stmt {
                        kind: StmtKind::Expr(val),
                        span,
                    });
                    continue;
                }
            }
            self.desugar_stmt(stmt, &mut out)?;
        }
        self.var_tys = saved;
        Ok(out)
    }
}
