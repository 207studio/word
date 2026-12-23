use std::collections::{BTreeMap, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::own::children;
use crate::state::VerifyState;
use crate::summary::{field_path, field_root};
use crate::Verifier;

const DEPTH_LIMIT: usize = 16;
const DEFINITION_LIMIT: usize = 8;

fn join(prefix: &str, field: &str) -> String {
    if prefix.is_empty() {
        field.to_string()
    } else {
        format!("{}.{}", prefix, field)
    }
}

fn returned_definition(e: &Expr) -> Option<&Expr> {
    let is_ret = |x: &Expr| matches!(&x.kind, ExprKind::Var(n) if n == "ret");
    match &e.kind {
        ExprKind::BinOp(BinOp::And, l, r) => returned_definition(l).or_else(|| returned_definition(r)),
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(l) => Some(r),
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(r) => Some(l),
        _ => None,
    }
}

impl<'a> Verifier<'a> {
    fn lookup_sig(&self, crate_name: &str, callee: &str) -> Option<&FnDecl> {
        if !callee.contains("::") && !crate_name.is_empty() {
            if let Some(sig) = self.fn_sigs.get(&format!("{}::{}", crate_name, callee)) {
                return Some(sig);
            }
        }
        self.fn_sigs.get(callee).map(|s| &**s)
    }

    /// The call-free expression a pure, unconditional `ens ret == ..` function denotes in a contract.
    pub(crate) fn definition_of(&self, crate_name: &str, callee: &str, args: &[Expr], depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        let sig = self.lookup_sig(crate_name, callee)?;
        let pure = sig.ret_ownership == Ownership::Copy
            && !sig.is_extern_c
            && sig.effects.is_empty()
            && sig.requires.is_empty()
            && (sig.ret_ty.is_integer() || sig.ret_ty == Type::Bool)
            && sig.params.len() == args.len()
            && sig.params.iter().all(|p| {
                p.refinement.is_none()
                    && match p.ownership {
                        Ownership::View => true,
                        Ownership::Inout => false,
                        _ => p.ty.is_integer() || p.ty == Type::Bool,
                    }
            });
        if !pure {
            return None;
        }
        let body = sig.ensures.iter().find_map(returned_definition)?;
        self.instantiate(body, sig, crate_name, args, depth)
    }

    fn instantiate(&self, e: &Expr, sig: &FnDecl, caller: &str, args: &[Expr], depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        let kind = match &e.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, Box::new(self.instantiate(x, sig, caller, args, depth + 1)?)),
            ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.instantiate(l, sig, caller, args, depth + 1)?),
                Box::new(self.instantiate(r, sig, caller, args, depth + 1)?),
            ),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let path = field_path(e)?;
                let mut segments = path.split('.');
                let root = segments.next()?;
                match sig.params.iter().position(|p| p.name == root) {
                    Some(i) => {
                        let mut out = self.expand_calls(args.get(i)?, caller, depth + 1)?;
                        let fields: Vec<&str> = segments.collect();
                        if !fields.is_empty() {
                            field_path(&out)?;
                        }
                        for field in fields {
                            out = Expr { kind: ExprKind::FieldAccess(Box::new(out), field.to_string()), span: e.span };
                        }
                        return Some(out);
                    }
                    None => match self.const_env.get(&path)? {
                        crate::state::ConstVal::Int(v) => ExprKind::Int(i64::try_from(*v).ok()?),
                        crate::state::ConstVal::Bool(b) => ExprKind::Bool(*b),
                        crate::state::ConstVal::Float(_) => return None,
                    },
                }
            }
            ExprKind::Call { callee, args: inner, .. } => {
                let inner: Option<Vec<Expr>> = inner
                    .iter()
                    .map(|a| self.instantiate(a, sig, caller, args, depth + 1))
                    .collect();
                return self.definition_of(&sig.crate_name, callee, &inner?, depth + 1);
            }
            _ => return None,
        };
        Some(Expr { kind, span: e.span })
    }

    fn expand_calls(&self, e: &Expr, crate_name: &str, depth: usize) -> Option<Expr> {
        let kind = match &e.kind {
            ExprKind::Call { callee, args, .. } if callee != "slice.len" && callee != "str.len" => {
                return self.definition_of(crate_name, callee, args, depth + 1);
            }
            ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, Box::new(self.expand_calls(x, crate_name, depth)?)),
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_calls(l, crate_name, depth)?),
                Box::new(self.expand_calls(r, crate_name, depth)?),
            ),
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    pub(crate) fn invariant_decl(&self, crate_name: &str, sname: &str) -> Option<&'a StructDecl> {
        self.types
            .struct_decl(crate_name, sname)
            .filter(|s| s.is_opaque && !s.invariants.is_empty())
    }

    fn bind_invariant_paths(
        &self,
        decl: &StructDecl,
        e: &Expr,
        value: &dyn Fn(&str) -> Option<LinExpr>,
        subst: &mut HashMap<String, LinExpr>,
    ) -> Option<()> {
        if let Some(path) = field_path(e) {
            let segments: Vec<String> = path.split('.').map(String::from).collect();
            if decl.fields.iter().any(|(n, _)| Some(n) == segments.first()) {
                let ty = self.resolve_field_chain_type(&Type::Struct(decl.name.clone()), &segments)?;
                if !(ty.is_integer() || ty == Type::Bool) {
                    return None;
                }
                subst.insert(path.clone(), value(&path)?);
                return Some(());
            }
            let constant = field_root(e) == Some(path.as_str()) && self.const_env.contains_key(&path);
            return constant.then_some(());
        }
        if matches!(e.kind, ExprKind::Call { .. }) {
            return None;
        }
        children(e).into_iter().try_for_each(|c| self.bind_invariant_paths(decl, c, value, subst))
    }

    fn invariant_formula(
        &self,
        decl: &StructDecl,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        match &e.kind {
            ExprKind::UnOp(UnOp::Not, x) => Some(Formula::not(self.invariant_formula(decl, x, st, subst)?)),
            ExprKind::BinOp(BinOp::And, l, r) => Some(Formula::And(vec![
                self.invariant_formula(decl, l, st, subst)?,
                self.invariant_formula(decl, r, st, subst)?,
            ])),
            ExprKind::BinOp(BinOp::Or, l, r) => Some(Formula::Or(vec![
                self.invariant_formula(decl, l, st, subst)?,
                self.invariant_formula(decl, r, st, subst)?,
            ])),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => match field_path(e).and_then(|p| subst.get(&p)) {
                Some(v) => Some(Formula::eq(v.clone(), LinExpr::constant(1))),
                None => self.expr_to_formula(e, st, subst),
            },
            _ => self.expr_to_formula(e, st, subst),
        }
    }

    pub(crate) fn invariant_formulas(
        &self,
        decl: &StructDecl,
        value: &dyn Fn(&str) -> Option<LinExpr>,
    ) -> Option<Vec<(Expr, Formula)>> {
        let mut blank = VerifyState::new();
        blank.crate_name = decl.crate_name.clone();
        decl.invariants
            .iter()
            .map(|inv| {
                let expanded = self.expand_calls(inv, &decl.crate_name, 0)?;
                let mut subst = HashMap::new();
                self.bind_invariant_paths(decl, &expanded, value, &mut subst)?;
                let formula = self.invariant_formula(decl, &expanded, &blank, &subst)?;
                Some((inv.clone(), formula))
            })
            .collect()
    }

    fn struct_fields_of(&self, sname: &str) -> Vec<(String, Type)> {
        self.structs
            .get(sname)
            .map(|fs| fs.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect())
            .unwrap_or_default()
    }

    fn push_path_invariants(&self, st: &mut VerifyState, prefix: &str, sname: &str) {
        let crate_name = st.crate_name.clone();
        let Some(decl) = self.invariant_decl(&crate_name, sname) else { return };
        let facts = self.invariant_formulas(decl, &|rel| Some(LinExpr::var(st.current_ssa(&join(prefix, rel)))));
        st.path_conds.extend(facts.into_iter().flatten().map(|(_, f)| f));
    }

    /// Assumes the invariants of the value stored at `prefix` and of everything nested in it.
    pub(crate) fn assume_invariants_at(&self, st: &mut VerifyState, prefix: &str, sname: &str, depth: usize) {
        if depth > DEPTH_LIMIT {
            return;
        }
        for (field, ty) in self.struct_fields_of(sname) {
            if let Type::Struct(sub) = &ty {
                self.assume_invariants_at(st, &join(prefix, &field), sub, depth + 1);
            }
        }
        self.push_path_invariants(st, prefix, sname);
    }

    fn assume_invariants_in(
        &self,
        st: &mut VerifyState,
        sname: &str,
        ssas: &BTreeMap<String, String>,
        prefix: &str,
        depth: usize,
    ) {
        if depth > DEPTH_LIMIT {
            return;
        }
        for (field, ty) in self.struct_fields_of(sname) {
            if let Type::Struct(sub) = &ty {
                self.assume_invariants_in(st, sub, ssas, &join(prefix, &field), depth + 1);
            }
        }
        let crate_name = st.crate_name.clone();
        let Some(decl) = self.invariant_decl(&crate_name, sname) else { return };
        let facts = self.invariant_formulas(decl, &|rel| ssas.get(&join(prefix, rel)).map(LinExpr::var));
        st.path_conds.extend(facts.into_iter().flatten().map(|(_, f)| f));
    }

    pub(crate) fn assume_invariants_of(&self, st: &mut VerifyState, sname: &str, ssas: &BTreeMap<String, String>) {
        self.assume_invariants_in(st, sname, ssas, "", 0);
    }

    pub(crate) fn fresh_struct_ssas(&self, st: &mut VerifyState, stem: &str, sname: &str) -> BTreeMap<String, String> {
        let mut unused = HashMap::new();
        let mut fields = BTreeMap::new();
        self.create_ret_struct_field_ssas(st, stem, "", sname, &mut unused, &mut fields, 0);
        self.assume_invariants_of(st, sname, &fields);
        fields
    }

    /// Re-establishes what is known after `key` was havoced: every value on the path still satisfies its type.
    pub(crate) fn assume_invariants_along(&self, st: &mut VerifyState, key: &str) {
        let segments: Vec<&str> = key.split('.').collect();
        for end in 1..segments.len() {
            let prefix = segments[..end].join(".");
            if let Some(Type::Struct(sname)) = self.resolve_ssa_key_type(st, &prefix) {
                self.push_path_invariants(st, &prefix, &sname);
            }
        }
        if let Some(Type::Struct(sname)) = self.resolve_ssa_key_type(st, key) {
            self.assume_invariants_at(st, key, &sname, 0);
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
        let Some(decl) = self.invariant_decl(&f.crate_name, sname) else { return };
        let Some(goals) = self.invariant_formulas(decl, &|rel| value(st, rel)) else {
            self.emit_fn_diag(
                f,
                "E_TYPE_INV",
                span,
                format!("type invariants of `{}` cannot be established after {}", decl.name, what),
                None,
                None,
                "give every field named by the invariant a linear value".to_string(),
            );
            return;
        };
        for (inv, goal) in goals {
            self.check_obligation(
                f,
                st,
                &goal,
                "E_TYPE_INV",
                &format!("type invariant `{}` of `{}` does not hold after {}", inv.to_source(), decl.name, what),
                Some(inv.to_source()),
                span,
                "keep the invariant true after every statement that touches the struct",
            );
        }
    }

    /// Proves the invariants of every struct that strictly contains the mutated `path`.
    pub(crate) fn prove_invariants_above(&mut self, f: &FnDecl, st: &mut VerifyState, path: &str, what: &str, span: &Span) {
        let segments: Vec<&str> = path.split('.').collect();
        for end in (1..segments.len()).rev() {
            let prefix = segments[..end].join(".");
            if let Some(Type::Struct(sname)) = self.resolve_ssa_key_type(st, &prefix) {
                let value = |st: &VerifyState, rel: &str| Some(LinExpr::var(st.current_ssa(&join(&prefix, rel))));
                self.prove_invariants(f, st, &sname, &value, what, span);
            }
        }
    }

    pub(crate) fn has_invariants(&self) -> bool {
        self.program.structs.iter().any(|s| s.is_opaque && !s.invariants.is_empty())
    }

    pub(crate) fn invariant_item_errors(&self) -> Vec<(String, String, Span, String)> {
        self.program
            .structs
            .iter()
            .filter(|s| s.is_opaque && s.type_params.is_empty() && !s.invariants.is_empty())
            .filter(|s| self.invariant_formulas(s, &|rel| Some(LinExpr::var(rel))).is_none())
            .map(|s| {
                let message = format!("invariants of `{}` must be linear over its integer and boolean fields", s.name);
                (s.name.clone(), s.crate_name.clone(), s.span, message)
            })
            .collect()
    }
}
