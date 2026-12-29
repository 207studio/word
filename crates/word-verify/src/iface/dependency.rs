use crate::summary::field_path;
use crate::UnitCx;
use std::collections::{HashMap, HashSet};
use word_ast::{Expr, ExprKind, FnDecl, IntegerTransform, Ownership, Type};
use word_hir::IntrinsicKind;

pub(crate) fn key_dependency(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "key_determined")
}

fn below(path: &str, root: &str) -> bool {
    path == root
        || path
            .strip_prefix(root)
            .is_some_and(|tail| tail.starts_with('.'))
}

#[derive(PartialEq, Eq)]
enum Projection {
    Scalar(String),
    Extent(String),
    View(String),
    Hidden,
}

impl Projection {
    fn permits(&self, path: &str) -> bool {
        match self {
            Self::Scalar(p) | Self::Extent(p) => path == p,
            Self::View(p) => below(path, p),
            Self::Hidden => false,
        }
    }
}

type Projections = HashMap<String, Projection>;

impl UnitCx<'_, '_> {
    pub(super) fn check_key_dependencies(&mut self, owner: &str) {
        for f in &self.frozen.program.functions {
            if !owner.is_empty()
                && !f.crate_name.is_empty()
                && owner != f.crate_name
                && f.mono_origin.is_none()
            {
                continue;
            }
            for clause in f.ensures.iter().filter(|e| key_dependency(e)) {
                let ExprKind::Call { args, .. } = &clause.kind else {
                    continue;
                };
                let valid = match (f.params.as_slice(), args.as_slice()) {
                    ([p], [input, output])
                        if p.ownership == Ownership::View
                            && field_path(input).as_ref() == Some(&p.name)
                            && field_path(output).as_deref() == Some("ret")
                            && f.ret_ty.is_integer() =>
                    {
                        self.determined_body(f, &mut HashSet::new()).is_some()
                    }
                    _ => false,
                };
                if !valid {
                    self.emit_fn_diag(
                        f,
                        "E_IFACE_LISKOV_ENS",
                        &f.span,
                        "return value is not proven to depend only on the key model".into(),
                        Some(clause.to_source()),
                        "use deterministic operations on key fields or verified sequence elements"
                            .into(),
                    );
                }
            }
        }
    }

    fn key_inputs(&self, owner: &str, path: &str, ty: &Type, out: &mut Projections) -> Option<()> {
        if let Some(model) = self.key_projection(owner, ty) {
            let vars = HashMap::from([("x".into(), ty.clone())]);
            let (_, expanded) = self.contracts().resolve_model_path(
                owner,
                &vars,
                None,
                &format!("x.{}", model.name),
                model.span,
            )?;
            let relative =
                |e: &Expr| Some(format!("{path}.{}", field_path(e)?.strip_prefix("x.")?));
            let projection = if model.ty.collection_kind().is_none() {
                Projection::Scalar(relative(&expanded)?)
            } else if let Some(size) = crate::content::trusted_clause(&expanded) {
                Projection::Extent(relative(size)?)
            } else if let ExprKind::Call { callee, args, .. } = &expanded.kind {
                match (callee.as_str(), args.as_slice()) {
                    ("seq_view", [data]) => {
                        let fields: Vec<_> = field_path(data)?
                            .split('.')
                            .skip(1)
                            .map(str::to_owned)
                            .collect();
                        match self.resolve_field_chain_type(ty, &fields)? {
                            Type::Slice(_) | Type::Array(..) => Projection::View(relative(data)?),
                            _ => Projection::Hidden,
                        }
                    }
                    _ => Projection::Hidden,
                }
            } else {
                Projection::Hidden
            };
            out.insert(path.into(), projection);
        } else if self.record_type(ty) {
            let (name, args) = match ty {
                Type::Struct(n) => (n, &[][..]),
                Type::Generic { name, args } => (name, args.as_slice()),
                _ => return None,
            };
            if !self.expands(name, args) {
                return None;
            }
            for (field, child, _) in self.struct_fields_substituted(name, args)? {
                self.key_inputs(owner, &format!("{path}.{field}"), &child, out)?;
            }
        }
        Some(())
    }

    fn determined_body(&self, f: &FnDecl, seen: &mut HashSet<(String, String)>) -> Option<()> {
        if !seen.insert((f.crate_name.clone(), f.name.clone())) {
            return Some(());
        }
        if f.body.is_empty() || f.effects.iter().any(|e| e != "mem") {
            return None;
        }
        let mut projections = Projections::new();
        for p in &f.params {
            self.key_inputs(&f.crate_name, &p.name, &p.ty, &mut projections)?;
        }
        if f.params.iter().any(|p| self.is_payload_enum_ty(&p.ty)) {
            let hir = &self.view.program;
            for local in &hir.fn_by_name(&f.crate_name, &f.name)?.locals {
                if matches!(local.ty, word_hir::HirTy::Struct(..)) {
                    let ty = local.ty.to_ast_in(&hir.defs, &f.crate_name);
                    self.key_inputs(&f.crate_name, &local.name, &ty, &mut projections)?;
                }
            }
        }
        let mut pending = Vec::new();
        word_verify_contracts::contract_stmt_exprs(&f.body, &mut pending);
        while let Some(e) = pending.pop() {
            if let Some(path) = field_path(e) {
                for (base, extent) in &projections {
                    if (below(&path, base) || below(base, &path)) && !extent.permits(&path) {
                        return None;
                    }
                }
                continue;
            }
            match &e.kind {
                ExprKind::Call { callee, args, .. } => {
                    if let Some(g) = self.contracts().function(&f.crate_name, callee) {
                        if args.len() != g.params.len() {
                            return None;
                        }
                        if let [base, index] = args.as_slice() {
                            if self.key_element(g, base, &projections).is_some() {
                                pending.push(index);
                                continue;
                            }
                        }
                        self.determined_body(g, seen)?;
                        for (arg, p) in args.iter().zip(&g.params) {
                            if let Some(path) = field_path(arg) {
                                let mut target = Projections::new();
                                self.key_inputs(&g.crate_name, &path, &p.ty, &mut target)?;
                                if !target.is_empty()
                                    && projections
                                        .iter()
                                        .filter(|(base, _)| {
                                            below(base, &path) || below(&path, base)
                                        })
                                        .all(|(base, extent)| {
                                            target.get(base) == Some(extent)
                                                || !matches!(extent, Projection::Hidden)
                                                    && target.get(&path) == Some(extent)
                                        })
                                {
                                    continue;
                                }
                            }
                            pending.push(arg);
                        }
                        continue;
                    }
                    if IntegerTransform::from_name(callee).is_none()
                        && !matches!(
                            IntrinsicKind::from_name(callee),
                            IntrinsicKind::SliceGet
                                | IntrinsicKind::SliceSub
                                | IntrinsicKind::SliceFromArray
                                | IntrinsicKind::SliceFromStr
                                | IntrinsicKind::SliceLen
                                | IntrinsicKind::SliceLoad
                                | IntrinsicKind::MemSizeOf
                                | IntrinsicKind::SqrtF64
                        )
                    {
                        return None;
                    }
                }
                ExprKind::Closure(_)
                | ExprKind::MethodCall { .. }
                | ExprKind::IfExpr { .. }
                | ExprKind::MatchExpr { .. }
                | ExprKind::NewResource { .. } => return None,
                _ => {}
            }
            pending.extend(crate::own::children(e));
        }
        Some(())
    }

    fn key_element(&self, g: &FnDecl, base: &Expr, projections: &Projections) -> Option<()> {
        let [xs, i] = g.params.as_slice() else {
            return None;
        };
        if xs.ownership != Ownership::View
            || i.ownership == Ownership::Inout
            || !i.ty.is_integer()
            || !g.ret_ty.is_integer()
        {
            return None;
        }
        let root = field_path(base)?;
        let vars = HashMap::from([(xs.name.clone(), xs.ty.clone())]);
        g.ensures.iter().find_map(|ens| {
            let ExprKind::Call { callee, args, .. } = &ens.kind else {
                return None;
            };
            let [ret, read] = args.as_slice() else {
                return None;
            };
            if callee != "same_value" || field_path(ret)?.as_str() != "ret" {
                return None;
            }
            let ExprKind::Call { callee, args, .. } = &read.kind else {
                return None;
            };
            let [model, at] = args.as_slice() else {
                return None;
            };
            if callee != "seq_get" || field_path(at)? != i.name {
                return None;
            }
            let (_, expanded) = self.contracts().resolve_model_path(
                &g.crate_name,
                &vars,
                None,
                &field_path(model)?,
                model.span,
            )?;
            let path = field_path(crate::content::trusted_clause(&expanded)?)?;
            let actual = format!("{root}{}", path.strip_prefix(&xs.name)?);
            projections
                .values()
                .any(|p| matches!(p, Projection::Extent(size) if *size == actual))
                .then_some(())
        })
    }
}
