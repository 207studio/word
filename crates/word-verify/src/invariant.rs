use crate::array_ssa::flat_element;
use crate::own::children;
use crate::quantified::cells;
use crate::shapes::type_key;
use crate::smt_bridge::Obligation;
use crate::state::{single_var, VerifyState};
use crate::struct_ssa::RetFields;
use crate::struct_ssa::StructTy;
use crate::summary::{field_path, field_root};
use crate::UnitCx;
use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

type InvariantValue<'a> = dyn Fn(&VerifyState, &str) -> Option<LinExpr> + 'a;

mod spec;
pub(crate) use spec::has_definition;

#[cfg(test)]
mod tests;

pub(crate) fn nonzero_guard(e: &Expr) -> Option<(&Expr, &Expr)> {
    let ExprKind::BinOp(BinOp::Or, a, b) = &e.kind else {
        return None;
    };
    let ExprKind::BinOp(left @ (BinOp::Lt | BinOp::Gt), x, zero) = &a.kind else {
        return None;
    };
    let ExprKind::BinOp(right @ (BinOp::Lt | BinOp::Gt), y, other) = &b.kind else {
        return None;
    };
    if left == right
        || zero.pattern_integer() != Some(0)
        || other.pattern_integer() != Some(0)
        || field_path(x)? != field_path(y)?
    {
        return None;
    }
    Some((x, zero))
}

fn nonlinear(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::BinOp(BinOp::Mul | BinOp::Div | BinOp::Mod, ..)
    ) || children(e).into_iter().any(nonlinear)
}

fn join(prefix: &str, field: &str) -> String {
    if prefix.is_empty() {
        field.to_string()
    } else {
        format!("{}.{}", prefix, field)
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn contracts(&self) -> word_verify_contracts::Contracts<'_, 'a> {
        self.view.contracts()
    }

    pub(crate) fn resolve_model_path(
        &self,
        st: &VerifyState,
        ret_ty: Option<&Type>,
        path: &str,
        span: Span,
    ) -> Option<(Type, Expr)> {
        self.contracts()
            .resolve_model_path(&st.crate_name, &st.var_types, ret_ty, path, span)
    }

    pub(crate) fn check_contract_opaque_privacy(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        expr: &Expr,
    ) {
        self.check_contract_opaque_privacy_with_v(f, st, ret_ty, None, expr);
    }

    pub(crate) fn check_contract_opaque_privacy_with_v(
        &mut self,
        f: &FnDecl,
        st: &VerifyState,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        expr: &Expr,
    ) {
        let issues = self.contracts().check_privacy(
            f,
            &st.var_types,
            ret_ty,
            v_ty,
            expr,
            word_verify_contracts::privacy::Queries {
                typed: &|e| self.place_type(st, e),
                comparison: &|op, l, r| {
                    if crate::content::model_comparison(op, l.1, r.1)
                        || (matches!(op, BinOp::Eq | BinOp::Ne)
                            && l.0 == r.0
                            && l.0
                                .is_some_and(|ty| self.key_model(&f.crate_name, ty).is_some()))
                    {
                        return None;
                    }
                    if let Some(Err(why)) = self.struct_comparison(&f.crate_name, op, l.0, r.0) {
                        return Some((why.into(), "compare supported fields explicitly"));
                    }
                    self.enum_comparison_error(&f.crate_name, op, l, r, true)
                },
            },
        );
        for issue in issues {
            self.emit_fn_diag(
                f,
                issue.code,
                &issue.span,
                issue.message,
                issue.contract,
                issue.hint,
            );
        }
    }

    fn bind_invariant_paths<'e>(
        &self,
        st: &VerifyState,
        e: &'e Expr,
        paths: &mut BTreeMap<String, Type>,
        bound: &mut Vec<&'e str>,
    ) -> Option<()> {
        if let Some(path) = field_path(e) {
            if bound.contains(&field_root(e)?) {
                return matches!(e.kind, ExprKind::Var(_)).then_some(());
            }
            if let Some(base) = path.strip_suffix(".len") {
                if matches!(self.resolve_ssa_key_type(st, base), Some(Type::Array(..))) {
                    return Some(());
                }
            }
            if let Some(ty) = self.resolve_ssa_key_type(st, &path) {
                if !flat_element(&ty) {
                    return None;
                }
                paths.insert(path, ty);
                return Some(());
            }
            return (matches!(e.kind, ExprKind::Var(_))
                && self.const_value(&st.crate_name, &path).is_some())
            .then_some(());
        }
        match &e.kind {
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                self.bind_invariant_paths(st, lower, paths, bound)?;
                self.bind_invariant_paths(st, upper, paths, bound)?;
                bound.push(binder);
                self.bind_invariant_paths(st, body, paths, bound)?;
                bound.pop();
                Some(())
            }
            ExprKind::Index(base, index) => {
                let path = field_path(base)?;
                let ty = self.resolve_ssa_key_type(st, &path)?;
                if bound.contains(&field_root(base)?)
                    || !matches!(&ty, Type::Array(t, _) if flat_element(t))
                {
                    return None;
                }
                paths.insert(cells(&path), ty);
                self.bind_invariant_paths(st, index, paths, bound)
            }
            ExprKind::Call { callee, args, .. } => {
                let (base, rest) = args.split_first()?;
                let path = field_path(base)?;
                let ty = self.resolve_ssa_key_type(st, &path)?;
                if bound.contains(&field_root(base)?) {
                    return None;
                }
                match (callee.as_str(), rest) {
                    ("seq_len", []) if ty.collection_kind() == Some(CollectionKind::Vector) => {}
                    ("map_len_spec", []) if ty.collection_kind() == Some(CollectionKind::Map) => {}
                    (_, [key]) => {
                        let read = SpecRead::parse(callee)?;
                        if SpecRead::model_only(callee)
                            || !flat_element(&read.result(Some(ty.clone()))?)
                        {
                            return None;
                        }
                        self.bind_invariant_paths(st, key, paths, bound)?;
                    }
                    _ => return None,
                }
                paths.insert(path, ty);
                Some(())
            }
            ExprKind::BinOp(..)
            | ExprKind::UnOp(..)
            | ExprKind::Cast(..)
            | ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Bool(_) => children(e)
                .into_iter()
                .try_for_each(|c| self.bind_invariant_paths(st, c, paths, bound)),
            _ => None,
        }
    }

    fn invariant_formula(
        &self,
        st: &mut VerifyState,
        decl: &StructDecl,
        inv: &Expr,
        value: Option<&InvariantValue<'_>>,
    ) -> Option<Formula> {
        let mut view = st.clone();
        view.crate_name = decl.crate_name.clone();
        view.var_types = Default::default();
        view.ssa_map = Default::default();
        view.var_types.extend(decl.fields.iter().cloned());
        view.var_types.extend(
            decl.models
                .iter()
                .filter(|m| m.is_ghost)
                .map(|m| (m.name.clone(), m.ty.clone())),
        );
        let with_models = self.contracts().expand_decl_models(decl, inv, 0)?;
        let without_calls = self.expand_calls(&with_models, &decl.crate_name, 0)?;
        let expanded = self
            .contracts()
            .expand_decl_models(decl, &without_calls, 0)?;
        let mut paths = BTreeMap::new();
        self.bind_invariant_paths(&view, &expanded, &mut paths, &mut Vec::new())?;
        let mut subst = HashMap::new();
        for (path, ty) in paths {
            let term = if let Some(value) = value {
                value(st, &path)?
            } else {
                self.assume_range_for_type(st, &ty, &path);
                LinExpr::var(&path)
            };
            if ty == Type::Bool {
                view.bool_ssas.insert(single_var(&term)?.to_owned());
            }
            subst.insert(path, term);
        }
        view.path_conds = st.path_conds.clone();
        if let ExprKind::BinOp(op @ (BinOp::Ge | BinOp::Le | BinOp::Gt | BinOp::Lt), l, r) =
            &expanded.kind
        {
            let bound = |field: &Expr, product: &Expr| {
                field_path(field).is_some()
                    && matches!(product.kind, ExprKind::BinOp(BinOp::Mul, ..))
                    && self.contract_integer_ty(field, &view, &subst) == Some(Type::I64)
                    && self.contract_integer_ty(product, &view, &subst) == Some(Type::I64)
            };
            if bound(l, r) || bound(r, l) {
                return self.materialise(st, Some(&mut view), |scope| {
                    let a = self.comparison_operand(BinOp::Eq, l, scope, &subst)?;
                    let b = self.comparison_operand(BinOp::Eq, r, scope, &subst)?;
                    crate::smt_bridge::comparison(*op, a, b)
                });
            }
        }
        self.contract_formula_in(&expanded, st, &mut view, &subst)
    }

    fn push_path_invariants(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        ssas: Option<&BTreeMap<String, String>>,
    ) {
        self.assume_field_ranges(st, sname, prefix, ssas);
        let Some(decl) = self.contracts().invariant_decl(&st.crate_name, sname) else {
            return;
        };
        let value = |st: &VerifyState, rel: &str| {
            let path = join(prefix, rel);
            match ssas {
                Some(map) => map.get(&path).map(LinExpr::var),
                None => Some(LinExpr::var(st.current_ssa(&path))),
            }
        };
        for inv in word_verify_contracts::requirements(&decl.invariants) {
            if let Some(fact) = self.invariant_formula(st, decl, inv, Some(&value)) {
                st.path_conds.push(fact);
            } else {
                st.terms.borrow_mut().lose_assumption();
            }
        }
    }

    pub(crate) fn assume_invariants_at(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        _depth: usize,
    ) {
        self.assume_invariants_at_generic(st, prefix, sname, &[]);
    }

    pub(crate) fn assume_invariants_at_generic(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
    ) {
        let mut visiting = Vec::new();
        self.assume_invariants_at_inner(st, prefix, sname, type_args, &mut visiting);
    }

    fn enter_invariant_scope(
        &self,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) -> bool {
        let key = type_key(sname, type_args);
        let nested = !visiting.is_empty();
        if visiting.contains(&key)
            || (nested
                && !(self.struct_shape(sname, type_args).invariants
                    && self.expands(sname, type_args)))
        {
            return false;
        }
        visiting.push(key);
        true
    }

    fn assume_invariants_at_inner(
        &self,
        st: &mut VerifyState,
        prefix: &str,
        sname: &str,
        type_args: &[Type],
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_at_inner(
                            st,
                            &join(prefix, &field),
                            sub,
                            &[],
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_at_inner(
                            st,
                            &join(prefix, &field),
                            sub,
                            args,
                            visiting,
                        );
                    }
                    _ => {}
                }
            }
        }
        self.push_path_invariants(st, prefix, sname, None);
        visiting.pop();
    }

    fn assume_invariants_in_inner(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
        prefix: &str,
        visiting: &mut Vec<String>,
    ) {
        if !self.enter_invariant_scope(sname, type_args, visiting) {
            return;
        }
        if let Some(fields) = self.struct_fields_substituted(sname, type_args) {
            for (field, ty, _) in fields {
                match &ty {
                    Type::Struct(sub) => {
                        self.assume_invariants_in_inner(
                            st,
                            sub,
                            &[],
                            ssas,
                            &join(prefix, &field),
                            visiting,
                        );
                    }
                    Type::Generic { name: sub, args } => {
                        self.assume_invariants_in_inner(
                            st,
                            sub,
                            args,
                            ssas,
                            &join(prefix, &field),
                            visiting,
                        );
                    }
                    _ => {}
                }
            }
        }
        self.push_path_invariants(st, prefix, sname, Some(ssas));
        visiting.pop();
    }

    pub(crate) fn assume_invariants_of(
        &self,
        st: &mut VerifyState,
        sname: &str,
        ssas: &BTreeMap<String, String>,
    ) {
        self.assume_invariants_of_generic(st, sname, &[], ssas);
    }

    pub(crate) fn assume_invariants_of_generic(
        &self,
        st: &mut VerifyState,
        sname: &str,
        type_args: &[Type],
        ssas: &BTreeMap<String, String>,
    ) {
        let mut visiting = Vec::new();
        self.assume_invariants_in_inner(st, sname, type_args, ssas, "", &mut visiting);
    }

    pub(crate) fn fresh_struct_ssas_generic(
        &self,
        st: &mut VerifyState,
        stem: &str,
        sname: &str,
        type_args: &[Type],
    ) -> BTreeMap<String, String> {
        let mut unused = HashMap::new();
        let mut fields = BTreeMap::new();
        self.create_ret_struct_field_ssas_generic(
            st,
            RetFields {
                ret_var: stem,
                ens_subst: &mut unused,
                out_field_ssas: &mut fields,
            },
            "",
            StructTy {
                name: sname,
                args: type_args,
            },
        );
        self.assume_invariants_of_generic(st, sname, type_args, &fields);
        fields
    }

    pub(crate) fn assume_invariants_along(&self, st: &mut VerifyState, key: &str) {
        let segments: Vec<&str> = key.split('.').collect();
        for end in 1..segments.len() {
            let prefix = segments[..end].join(".");
            match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => {
                    self.push_path_invariants(st, &prefix, &sname, None);
                }
                _ => {}
            }
        }
        match self.resolve_ssa_key_type(st, key) {
            Some(Type::Struct(sname)) => self.assume_invariants_at(st, key, &sname, 0),
            Some(Type::Generic { name: sname, args }) => {
                self.assume_invariants_at_generic(st, key, &sname, &args);
            }
            _ => {}
        }
    }

    pub(crate) fn prove_invariants(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        sname: &str,
        value: &dyn Fn(&VerifyState, &str) -> Option<LinExpr>,
        what: &str,
        span: &Span,
    ) {
        let Some(decl) = self.contracts().invariant_decl(&f.crate_name, sname) else {
            return;
        };
        for inv in word_verify_contracts::requirements(&decl.invariants) {
            let code = if nonlinear(inv) {
                "E_INVARIANT_FAIL"
            } else {
                "E_TYPE_INV"
            };
            let Some(goal) = self.invariant_formula(st, decl, inv, Some(value)) else {
                self.emit_fn_diag(
                    f,
                    code,
                    span,
                    format!(
                        "type invariants of `{}` cannot be established after {}",
                        decl.name, what
                    ),
                    None,
                    "provide field values and bounds that make the invariant defined".to_string(),
                );
                return;
            };
            if self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code,
                    msg: &format!(
                        "type invariant `{}` of `{}` does not hold after {}",
                        inv.to_source(),
                        decl.name,
                        what
                    ),
                    violated: Some(inv.to_source()),
                    span,
                    hint: "keep the invariant true after every statement that touches the struct",
                },
            ) {
                st.path_conds.push(goal);
            }
        }
    }

    /// Proves the invariants of every struct that strictly contains the mutated `path`.
    pub(crate) fn prove_invariants_above(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        path: &str,
        what: &str,
        span: &Span,
    ) {
        self.commit_capture_update(st, path, span);
        let segments: Vec<&str> = path.split('.').collect();
        for end in (1..segments.len()).rev() {
            let prefix = segments[..end].join(".");
            let sname_opt = match self.resolve_ssa_key_type(st, &prefix) {
                Some(Type::Struct(sname)) | Some(Type::Generic { name: sname, .. }) => Some(sname),
                _ => None,
            };
            if let Some(sname) = sname_opt {
                let value = |st: &VerifyState, rel: &str| {
                    Some(LinExpr::var(st.current_ssa(&join(&prefix, rel))))
                };
                self.prove_invariants(f, st, &sname, &value, what, span);
            }
        }
    }

    pub(crate) fn invariant_owner(&self, st: &VerifyState, place: &Expr) -> Option<String> {
        let mut part = place;
        while let ExprKind::FieldAccess(parent, _) | ExprKind::Index(parent, _) = &part.kind {
            if let Some(Type::Struct(name) | Type::Generic { name, .. }) =
                self.place_type(st, parent)
            {
                if self
                    .contracts()
                    .invariant_decl(&st.crate_name, &name)
                    .is_some()
                {
                    return Some(name);
                }
            }
            part = parent;
        }
        None
    }

    pub(crate) fn invariant_item_errors(&self) -> Vec<word_verify_contracts::ItemIssue> {
        self.contracts().invariant_item_errors(|s| {
            let mut st = VerifyState::new();
            for inv in word_verify_contracts::requirements(&s.invariants) {
                let Some(fact) = self.invariant_formula(&mut st, s, inv, None) else {
                    return false;
                };
                st.path_conds.push(fact);
            }
            if !s.invariants.iter().any(nonlinear) {
                return true;
            }
            let impossible_square = st.mul_terms.iter().any(|(a, b, id)| {
                a == b
                    && crate::numeric::fixed_int(&st, &LinExpr::var(id))
                        .is_some_and(|n| n < 0 || n.isqrt().pow(2) != n)
            });
            !impossible_square
                && self
                    .prove_internal(&st.path_conds, &Formula::False)
                    .is_err()
        })
    }
}

#[cfg(test)]
mod nonlinear_tests {
    use crate::tests_wave314::{passes, verify};

    const GRID: &str = "struct Grid { rows:i64, cols:i64, data:Slice<i64> } inv rows>=0 && cols>=0 && rows<=1000 && cols<=1000 && data.len==rows*cols";
    const RECT: &str = "struct Rect { w:i64, h:i64, area:i64 } inv area==w*h";

    fn fails(src: &str, code: &str) {
        let errors = verify(src).diagnostics;
        assert!(errors.iter().any(|d| d.code == code), "{src} {errors:?}");
    }

    #[test]
    fn grid_bounds_from_invariant() {
        let src=format!("{GRID} fn get(view g:Grid,r:i64,c:i64)->i64 req 0<=r && r<g.rows && 0<=c && c<g.cols {{ret g.data[r*g.cols+c];}}");
        passes(&src);
        fails(&src.replace("c<g.cols", "c<=g.cols"), "E_SLICE_BOUNDS");
    }

    #[test]
    fn products_at_construction_and_mutation() {
        let src = format!("{RECT} fn f() {{let r=Rect{{w:2,h:3,area:6}}; r.area=6;}}");
        passes(&src);
        fails(&src.replace("area:6", "area:5"), "E_INVARIANT_FAIL");
        fails(&src.replace("r.area=6", "r.h=4"), "E_INVARIANT_FAIL");
        passes(&format!(
            "{RECT} fn f(view r:Rect) ens r.area==r.h*r.w {{}}"
        ));
    }

    #[test]
    fn capacity_bounds_a_mathematical_product() {
        let src="struct Storage {rows:i64,cols:i64,cap:i64} inv cap>=rows*cols fn f() {let s=Storage{rows:2,cols:3,cap:7};}";
        passes(src);
        fails(&src.replace("cap:7", "cap:5"), "E_INVARIANT_FAIL");
        fails(
            &src.replace("rows:2", "rows:9223372036854775807"),
            "E_INVARIANT_FAIL",
        );
    }

    #[test]
    fn vector_model_dimensions() {
        let decl="opaque struct RawBuf<T> {init:i64} model len:i64=init
            opaque struct Vec<T> {buf:RawBuf<T>} model len:i64=buf.len
            struct Grid {rows:i64,cols:i64,data:Vec<i64>} inv rows>=0 && cols>=0 && rows<=1000 && cols<=1000 && data.len==rows*cols";
        let src=format!("{decl} fn f(own values:Vec<i64>) req values.len==6 {{let g=Grid{{rows:2,cols:3,data:values}};}}");
        passes(&src);
        fails(&src.replace("len==6", "len==5"), "E_INVARIANT_FAIL");
        passes(&format!("{decl} fn get(view g:Grid,r:i64,c:i64) req 0<=r && r<g.rows && 0<=c && c<g.cols {{assert(r*g.cols+c<g.data.len);}}"));
    }

    #[test]
    fn invalid_invariant_declarations() {
        for decl in [
            "struct Bad {x:f64} inv x*x==0.0",
            "struct Bad {x:i64} inv x*x== -1",
            "struct Bad {x:i64} inv x*x==2",
            "struct Bad {x:i64,y:i64} inv x*y==1 && x*y==2",
        ] {
            fails(&format!("{decl} fn f() {{}}"), "E_CONTRACT_UNDECIDABLE");
        }
        fails("fn read(x:i64)->i64 eff {io} {io.println(x);ret x;} struct Bad {x:i64} inv read(x)==x*x fn f() {}", "E_PROOF_PURITY");
    }

    #[test]
    fn guarded_division_and_remainder() {
        let src="struct Parts { n:i64,d:i64,q:i64,r:i64 } inv d>0 && n/d==q && n%d==r fn f() {let a=Parts{n:7,d:2,q:3,r:1};}";
        passes(src);
        fails(&src.replace("r:1", "r:0"), "E_INVARIANT_FAIL");
        fails(&src.replace("d>0 && ", ""), "E_CONTRACT_UNDECIDABLE");
    }
}
