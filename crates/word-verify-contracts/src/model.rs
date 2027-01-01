use crate::{field_path, subst_inv_ty, Bindings, Contracts, ItemIssue};
use std::collections::HashSet;
use word_ast::ast::*;

type Visiting<'a> = HashSet<(&'a str, &'a str, &'a str)>;

const DEFINITION_LIMIT: usize = 8;
impl<'a> Contracts<'_, 'a> {
    pub(super) fn struct_instance(
        &self,
        owner: &str,
        ty: &Type,
    ) -> Option<(&'a StructDecl, Bindings)> {
        let (name, args) = match ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        let decl = self.struct_decl(owner, name)?;
        let map = decl
            .type_params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        Some((decl, map))
    }

    fn prefix_struct_expr(e: &Expr, prefix: &Expr, decl: &StructDecl) -> Expr {
        let is_member = |n: &str| {
            decl.fields.iter().any(|(f, _)| f == n) || decl.models.iter().any(|m| m.name == n)
        };
        let kind = match &e.kind {
            ExprKind::Var(n) if is_member(n) => {
                ExprKind::FieldAccess(Box::new(prefix.clone()), n.clone())
            }
            ExprKind::FieldAccess(base, field) => ExprKind::FieldAccess(
                Box::new(Self::prefix_struct_expr(base, prefix, decl)),
                field.clone(),
            ),
            ExprKind::UnOp(op, x) => {
                ExprKind::UnOp(*op, Box::new(Self::prefix_struct_expr(x, prefix, decl)))
            }
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(Self::prefix_struct_expr(l, prefix, decl)),
                Box::new(Self::prefix_struct_expr(r, prefix, decl)),
            ),
            ExprKind::Cast(x, ty) => ExprKind::Cast(
                Box::new(Self::prefix_struct_expr(x, prefix, decl)),
                ty.clone(),
            ),
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => ExprKind::Call {
                callee: callee.clone(),
                type_args: type_args.clone(),
                args: args
                    .iter()
                    .map(|a| Self::prefix_struct_expr(a, prefix, decl))
                    .collect(),
            },
            _ => e.kind.clone(),
        };
        Expr { kind, span: e.span }
    }

    pub fn expand_model_chain(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        segs: &[&str],
        depth: usize,
    ) -> Option<(Type, Expr)> {
        let mut visiting = HashSet::new();
        self.expand_model_chain_inner(crate_name, root_ty, root_expr, segs, depth, &mut visiting)
    }

    fn expand_model_chain_inner(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        segs: &[&str],
        depth: usize,
        visiting: &mut Visiting<'a>,
    ) -> Option<(Type, Expr)> {
        if depth > DEFINITION_LIMIT || segs.is_empty() {
            return None;
        }
        let mut owner = crate_name;
        let mut cur_ty = root_ty.clone();
        let mut cur_expr = root_expr.clone();
        for (idx, seg) in segs.iter().enumerate() {
            let (decl, map) = self.struct_instance(owner, &cur_ty)?;
            if let Some(m) = decl.models.iter().find(|m| m.name == *seg) {
                let ty = subst_inv_ty(&m.ty, &map);
                if m.is_ghost {
                    let path = Expr {
                        kind: ExprKind::FieldAccess(Box::new(cur_expr), m.name.clone()),
                        span: root_expr.span,
                    };
                    return (idx + 1 == segs.len()).then_some((ty, path));
                }
                let cycle_key = (
                    decl.crate_name.as_str(),
                    decl.name.as_str(),
                    m.name.as_str(),
                );
                if !visiting.insert(cycle_key) {
                    return None;
                }
                let prefixed = Self::prefix_struct_expr(&m.expr, &cur_expr, decl);
                let expanded = self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    &prefixed,
                    depth + 1,
                    visiting,
                );
                let result = match expanded {
                    Some(exp) if idx + 1 == segs.len() => Some((ty, exp)),
                    Some(exp) => self.expand_model_chain_inner(
                        &decl.crate_name,
                        &ty,
                        &exp,
                        &segs[idx + 1..],
                        depth + 1,
                        visiting,
                    ),
                    None => None,
                };
                visiting.remove(&cycle_key);
                return result;
            }
            let (_, fty) = decl.fields.iter().find(|(n, _)| n == seg)?;
            cur_expr = Expr {
                kind: ExprKind::FieldAccess(Box::new(cur_expr), (*seg).to_string()),
                span: root_expr.span,
            };
            owner = &decl.crate_name;
            cur_ty = subst_inv_ty(fty, &map);
        }
        None
    }

    fn expand_models_in_expr_inner(
        &self,
        crate_name: &str,
        root_ty: &Type,
        root_expr: &Expr,
        e: &Expr,
        depth: usize,
        visiting: &mut Visiting<'a>,
    ) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        if let Some(path) = field_path(e) {
            if let Some(root_name) = field_path(root_expr) {
                if let Some(rest) = path.strip_prefix(&format!("{}.", root_name)) {
                    let segs: Vec<&str> = rest.split('.').collect();
                    if self.path_hits_model(crate_name, root_ty, &segs) {
                        let (_, expanded) = self.expand_model_chain_inner(
                            crate_name,
                            root_ty,
                            root_expr,
                            &segs,
                            depth + 1,
                            visiting,
                        )?;
                        return Some(expanded);
                    }
                }
            }
        }
        let kind = match &e.kind {
            ExprKind::UnOp(op, x) => ExprKind::UnOp(
                *op,
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    l,
                    depth + 1,
                    visiting,
                )?),
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    r,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::Cast(x, ty) => ExprKind::Cast(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                ty.clone(),
            ),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        a,
                        depth + 1,
                        visiting,
                    )?);
                }
                ExprKind::Call {
                    callee: callee.clone(),
                    args: new_args,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::Index(a, i) => ExprKind::Index(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    a,
                    depth + 1,
                    visiting,
                )?),
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    i,
                    depth + 1,
                    visiting,
                )?),
            ),
            ExprKind::ArrayLit(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        x,
                        depth + 1,
                        visiting,
                    )?);
                }
                ExprKind::ArrayLit(out)
            }
            ExprKind::ArrayRepeat(x, n) => ExprKind::ArrayRepeat(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                *n,
            ),
            ExprKind::ArrayRepeatConst(x, c) => ExprKind::ArrayRepeatConst(
                Box::new(self.expand_models_in_expr_inner(
                    crate_name,
                    root_ty,
                    root_expr,
                    x,
                    depth + 1,
                    visiting,
                )?),
                c.clone(),
            ),
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let mut out = Vec::with_capacity(fields.len());
                for (fname, fval) in fields {
                    out.push((
                        fname.clone(),
                        self.expand_models_in_expr_inner(
                            crate_name,
                            root_ty,
                            root_expr,
                            fval,
                            depth + 1,
                            visiting,
                        )?,
                    ));
                }
                ExprKind::StructLit {
                    name: name.clone(),
                    fields: out,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => ExprKind::EnumVariant {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                payload: match payload {
                    Some(p) => Some(Box::new(self.expand_models_in_expr_inner(
                        crate_name,
                        root_ty,
                        root_expr,
                        p,
                        depth + 1,
                        visiting,
                    )?)),
                    None => None,
                },
                type_args: type_args.clone(),
            },
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    fn path_hits_model(&self, crate_name: &str, root_ty: &Type, segs: &[&str]) -> bool {
        let mut owner = crate_name;
        let mut cur_ty = root_ty.clone();
        for seg in segs {
            let Some((decl, map)) = self.struct_instance(owner, &cur_ty) else {
                return false;
            };
            if decl.models.iter().any(|m| m.name == *seg) {
                return true;
            }
            let Some((_, fty)) = decl.fields.iter().find(|(n, _)| n == seg) else {
                return false;
            };
            owner = &decl.crate_name;
            cur_ty = subst_inv_ty(fty, &map);
        }
        false
    }

    pub fn resolve_model_path(
        &self,
        crate_name: &str,
        vars: &Bindings,
        ret_ty: Option<&Type>,
        path: &str,
        span: Span,
    ) -> Option<(Type, Expr)> {
        let mut parts = path.split('.');
        let root = parts.next()?;
        let segs: Vec<&str> = parts.collect();
        if segs.is_empty() {
            return None;
        }
        let root_ty = if root == "ret" {
            ret_ty.cloned()?
        } else {
            vars.get(root).cloned()?
        };
        let root_expr = Expr {
            kind: ExprKind::Var(root.to_string()),
            span,
        };
        self.expand_model_chain(crate_name, &root_ty, &root_expr, &segs, 0)
    }

    pub fn expand_decl_models(&self, decl: &StructDecl, e: &Expr, depth: usize) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        if let Some(path) = field_path(e) {
            let segs: Vec<&str> = path.split('.').collect();
            if let Some(first) = segs.first() {
                if let Some(m) = decl.models.iter().find(|m| m.name == *first) {
                    if m.is_ghost {
                        return (segs.len() == 1).then(|| e.clone());
                    }
                    if segs.len() == 1 {
                        return self.expand_decl_models(decl, &m.expr, depth + 1);
                    }
                    return None;
                }
                if let Some((_, fty)) = decl.fields.iter().find(|(n, _)| n == first) {
                    if segs.len() > 1 {
                        let root_expr = Expr {
                            kind: ExprKind::Var((*first).to_string()),
                            span: e.span,
                        };
                        if let Some((_, expanded)) = self.expand_model_chain(
                            &decl.crate_name,
                            fty,
                            &root_expr,
                            &segs[1..],
                            depth + 1,
                        ) {
                            return Some(expanded);
                        }
                    }
                }
            }
            return Some(e.clone());
        }
        let kind = match &e.kind {
            ExprKind::UnOp(op, x) => {
                ExprKind::UnOp(*op, Box::new(self.expand_decl_models(decl, x, depth + 1)?))
            }
            ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
                *op,
                Box::new(self.expand_decl_models(decl, l, depth + 1)?),
                Box::new(self.expand_decl_models(decl, r, depth + 1)?),
            ),
            ExprKind::Cast(x, ty) => ExprKind::Cast(
                Box::new(self.expand_decl_models(decl, x, depth + 1)?),
                ty.clone(),
            ),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(self.expand_decl_models(decl, a, depth + 1)?);
                }
                ExprKind::Call {
                    callee: callee.clone(),
                    args: new_args,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::Index(a, i) => ExprKind::Index(
                Box::new(self.expand_decl_models(decl, a, depth + 1)?),
                Box::new(self.expand_decl_models(decl, i, depth + 1)?),
            ),
            _ => e.kind.clone(),
        };
        Some(Expr { kind, span: e.span })
    }

    pub fn invariant_decl(&self, crate_name: &str, sname: &str) -> Option<&'a StructDecl> {
        self.struct_decl(crate_name, sname)
            .filter(|s| !s.invariants.is_empty())
    }

    pub fn invariant_item_errors(&self, supported: impl Fn(&StructDecl) -> bool) -> Vec<ItemIssue> {
        let mut errs = Vec::new();
        for s in &self.index.program.structs {
            if !s.type_params.is_empty() {
                for m in &s.models {
                    self.check_struct_expr_opaque_privacy(s, &m.expr, &mut errs);
                }
                for inv in &s.invariants {
                    self.check_struct_expr_opaque_privacy(s, inv, &mut errs);
                }
                continue;
            }
            let mut seen_models = HashSet::new();
            for m in &s.models {
                if !seen_models.insert(m.name.as_str()) {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!(
                            "duplicate model property `{}` on struct `{}`",
                            m.name, s.name
                        ),
                    ));
                }
                if s.fields.iter().any(|(f, _)| f == &m.name) {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!(
                            "model property `{}` on struct `{}` shadows a field with the same name",
                            m.name, s.name
                        ),
                    ));
                }
                let root = Expr {
                    kind: ExprKind::Var("self".to_string()),
                    span: m.span,
                };
                if self
                    .expand_model_chain(
                        &s.crate_name,
                        &Type::Struct(s.name.clone()),
                        &root,
                        &[m.name.as_str()],
                        0,
                    )
                    .is_none()
                {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        m.span,
                        format!(
                            "model property `{}` on struct `{}` is recursive or cannot be reduced to concrete fields",
                            m.name, s.name
                        ),
                    ));
                }
                self.check_struct_expr_opaque_privacy(s, &m.expr, &mut errs);
            }
            if !s.invariants.is_empty() {
                for inv in &s.invariants {
                    self.check_struct_expr_opaque_privacy(s, inv, &mut errs);
                }
                if !supported(s) {
                    errs.push((
                        "E_CONTRACT_UNDECIDABLE",
                        s.name.clone(),
                        s.crate_name.clone(),
                        s.span,
                        format!(
                            "invariants of `{}` must be consistent, defined predicates over supported fields and collection models",
                            s.name
                        ),
                    ));
                }
            }
        }
        errs
    }
}
