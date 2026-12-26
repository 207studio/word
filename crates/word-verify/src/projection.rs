use word_ast::ast::*;

use crate::items::{child_blocks, for_each_stmt_expr};
use crate::own::{children, overlaps, place_path, PLACE};
use crate::summary::{field_path, field_root};
use crate::UnitCx;

#[derive(Clone, Copy, PartialEq)]
enum Allow {
    No,
    View,
    Inout,
}

type Finding = (&'static str, Span, String);

struct Held {
    path: Vec<String>,
    mutable: bool,
    projected: bool,
    arg: usize,
}

fn escape(out: &mut Vec<Finding>, span: Span, message: String) {
    out.push(("E_STACK_ESCAPE", span, message));
}

fn variables(e: &Expr, out: &mut Vec<Vec<String>>) -> bool {
    if let Some(path) = place_path(e) {
        out.push(path);
        return true;
    }
    !matches!(e.kind, ExprKind::Call { .. }) && children(e).into_iter().all(|c| variables(c, out))
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn projection_kind(&self, f: &FnDecl, e: &Expr) -> Option<Ownership> {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        if callee == PLACE {
            return Some(Ownership::Inout);
        }
        self.resolve_call_sig(f, e)
            .map(|s| s.ret_ownership)
            .filter(|o| *o != Ownership::Copy)
    }

    fn projected_type(&self, f: &FnDecl, e: &Expr) -> Option<Type> {
        let ExprKind::Call {
            callee, type_args, ..
        } = &e.kind
        else {
            return None;
        };
        if callee == PLACE {
            return type_args.first().cloned();
        }
        self.resolve_call_sig(f, e).map(|s| s.ret_ty.clone())
    }

    fn copyable_scalar(&self, ty: &Type) -> bool {
        match ty {
            Type::Enum(n) => self
                .enums
                .get(n)
                .is_some_and(|m| m.values().all(|v| v.payload.is_none())),
            t => t.is_numeric() || *t == Type::Bool,
        }
    }

    fn check_use(&self, f: &FnDecl, e: &Expr, allow: Allow, out: &mut Vec<Finding>) {
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                if let Some(kind) = self.projection_kind(f, e) {
                    let permitted = match allow {
                        Allow::No => false,
                        Allow::View => true,
                        Allow::Inout => kind == Ownership::Inout,
                    };
                    if !permitted {
                        escape(
                            out,
                            e.span,
                            format!("the borrow returned by `{}` can only be passed straight to a `view`/`inout` parameter", callee),
                        );
                    }
                }
                let sig = self.resolve_call_sig(f, e);
                let borrows = self.projection_kind(f, e).is_some();
                for (i, arg) in args.iter().enumerate() {
                    let param = sig.as_ref().and_then(|s| s.params.get(i));
                    let next = match param.map(|p| p.ownership) {
                        Some(Ownership::View) => Allow::View,
                        Some(Ownership::Inout) => Allow::Inout,
                        _ => Allow::No,
                    };
                    let temporary = next != Allow::No
                        && place_path(arg).is_none()
                        && self.projection_kind(f, arg).is_none();
                    if borrows && temporary {
                        escape(
                            out,
                            arg.span,
                            format!(
                                "`{}` cannot borrow from the temporary `{}`",
                                callee,
                                arg.to_source()
                            ),
                        );
                    }
                    self.check_use(f, arg, next, out);
                }
            }
            ExprKind::FieldAccess(base, field) if self.projection_kind(f, base).is_some() => {
                let scalar = match self.projected_type(f, base) {
                    Some(Type::Struct(n)) => self
                        .structs
                        .get(&n)
                        .and_then(|fs| fs.iter().find(|(x, _, _)| x == field))
                        .is_some_and(|(_, t, _)| self.copyable_scalar(t)),
                    _ => false,
                };
                if !scalar || allow == Allow::Inout {
                    escape(
                        out,
                        e.span,
                        format!(
                            "only a read of a scalar field may look into `{}`",
                            base.to_source()
                        ),
                    );
                }
                self.check_use(f, base, Allow::View, out);
            }
            _ => {
                for c in children(e) {
                    self.check_use(f, c, Allow::No, out);
                }
            }
        }
    }

    fn borrowed_places(&self, f: &FnDecl, e: &Expr, out: &mut Vec<Vec<String>>) {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return;
        };
        if callee == PLACE {
            if let Some(p) = args.first() {
                variables(p, out);
            }
            return;
        }
        let Some(sig) = self.resolve_call_sig(f, e) else {
            for a in args {
                match place_path(a) {
                    Some(path) => out.push(path),
                    None => self.borrowed_places(f, a, out),
                }
            }
            return;
        };
        for (p, a) in sig.params.iter().zip(args) {
            let borrows = matches!(p.ownership, Ownership::View | Ownership::Inout)
                || self.types.contains_slice(&sig.crate_name, &p.ty, 0);
            match place_path(a) {
                Some(path) if borrows => out.push(path),
                _ => self.borrowed_places(f, a, out),
            }
        }
    }

    /// Whether the value of `e` still points into memory owned by one of its operands.
    fn yields_borrow(&self, f: &FnDecl, e: &Expr) -> bool {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return false;
        };
        if self.projection_kind(f, e).is_some() {
            return true;
        }
        match self.resolve_call_sig(f, e) {
            Some(sig) => self.types.contains_slice(&sig.crate_name, &sig.ret_ty, 0),
            None => callee == "mem.slice" || args.iter().any(|a| self.yields_borrow(f, a)),
        }
    }

    fn written_places(&self, f: &FnDecl, e: &Expr, out: &mut Vec<Vec<String>>) {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if let Some(sig) = self
                .resolve_call_sig(f, e)
                .filter(|s| s.ret_ownership == Ownership::Copy)
            {
                for (p, a) in sig.params.iter().zip(args) {
                    let aggregate = matches!(
                        p.ty,
                        Type::Struct(_)
                            | Type::Enum(_)
                            | Type::Array(..)
                            | Type::NamedArray(..)
                            | Type::Generic { .. }
                            | Type::TypeParam(_)
                    );
                    let writes = p.ownership == Ownership::Inout
                        || (p.ownership != Ownership::View && aggregate);
                    if writes {
                        out.extend(place_path(a));
                    }
                }
            } else if callee == "mem.put" {
                out.extend(args.get(2).and_then(place_path));
            }
        }
        for c in children(e) {
            self.written_places(f, c, out);
        }
    }

    fn check_call_aliasing(&self, f: &FnDecl, e: &Expr, out: &mut Vec<Finding>) {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            let sig = self.resolve_call_sig(f, e);
            let mut held = Vec::new();
            let mut writes = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let mode = sig
                    .as_ref()
                    .and_then(|s| s.params.get(i))
                    .map(|p| (p.ownership, &p.ty));
                let borrowed = matches!(mode, Some((Ownership::View | Ownership::Inout, _)));
                let mutable = matches!(mode, Some((Ownership::Inout, _)));
                let slice_param =
                    mode.is_some_and(|(_, t)| self.types.contains_slice(&f.crate_name, t, 0));
                if self.yields_borrow(f, a) {
                    let mut places = Vec::new();
                    self.borrowed_places(f, a, &mut places);
                    held.extend(places.into_iter().map(|path| Held {
                        path,
                        mutable,
                        projected: true,
                        arg: i,
                    }));
                } else if let Some(path) = place_path(a) {
                    if borrowed || slice_param {
                        held.push(Held {
                            path,
                            mutable,
                            projected: false,
                            arg: i,
                        });
                    } else if let Some((
                        _,
                        Type::Struct(_)
                        | Type::Enum(_)
                        | Type::Array(..)
                        | Type::NamedArray(..)
                        | Type::Generic { .. }
                        | Type::TypeParam(_),
                    )) = mode
                    {
                        writes.push((path, i));
                    }
                }
                let mut nested = Vec::new();
                self.written_places(f, a, &mut nested);
                writes.extend(nested.into_iter().map(|path| (path, i)));
            }
            for (n, h) in held.iter().enumerate() {
                let against_borrow = held[..n].iter().any(|o| {
                    o.arg != h.arg
                        && (o.projected || h.projected)
                        && (o.mutable || h.mutable)
                        && overlaps(&o.path, &h.path)
                });
                let against_write = writes
                    .iter()
                    .any(|(p, i)| *i != h.arg && overlaps(p, &h.path));
                if against_borrow || against_write {
                    out.push((
                        "E_ALIAS_CONFLICT",
                        e.span,
                        format!(
                            "`{}` is borrowed and also mutably used by another argument of `{}`",
                            h.path.join("."),
                            callee
                        ),
                    ));
                }
            }
        }
        for c in children(e) {
            self.check_call_aliasing(f, c, out);
        }
    }

    fn check_projection_source(
        &self,
        f: &FnDecl,
        e: &Expr,
        ret_ty: &Type,
        inout: bool,
    ) -> Result<(), String> {
        let root_ok = |name: &str| {
            f.params.iter().any(|p| {
                p.name == name
                    && (p.ownership == Ownership::Inout || !inout && p.ownership == Ownership::View)
            })
        };
        let rejected = |why: &str| Err(format!("`{}` {}", e.to_source(), why));
        if let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &e.kind
        {
            if callee == PLACE {
                let mut places = Vec::new();
                let pure = args.first().is_some_and(|a| variables(a, &mut places));
                if type_args.first() != Some(ret_ty) {
                    return rejected("does not have the declared borrowed type");
                }
                if !pure
                    || places.is_empty()
                    || !places.iter().all(|p| p.first().is_some_and(|r| root_ok(r)))
                {
                    return rejected("is not addressed through a borrowed parameter");
                }
                return Ok(());
            }
            let Some(sig) = self.resolve_call_sig(f, e) else {
                return rejected("is not a borrow");
            };
            if sig.ret_ownership == Ownership::Copy
                || inout && sig.ret_ownership != Ownership::Inout
            {
                return rejected("does not return a borrow of the required kind");
            }
            if &sig.ret_ty != ret_ty {
                return rejected("does not have the declared borrowed type");
            }
            let mut roots = 0usize;
            for (p, a) in sig.params.iter().zip(args) {
                if !matches!(p.ownership, Ownership::View | Ownership::Inout) {
                    continue;
                }
                roots += 1;
                if self.projection_kind(f, a).is_some() {
                    let nested = inout && p.ownership == Ownership::Inout;
                    self.check_nested_source(f, a, nested)?;
                } else if !field_root(a).is_some_and(root_ok) || field_path(a).is_none() {
                    return rejected("borrows from something that does not outlive the call");
                }
            }
            return if roots == 0 {
                rejected("borrows from no parameter")
            } else {
                Ok(())
            };
        }
        if inout {
            return rejected("must be `mem.place` or an `-> inout` call");
        }
        let (Some(path), Some(root)) = (field_path(e), field_root(e)) else {
            return rejected("is not a field of a parameter");
        };
        let Some(param) = f.params.iter().find(|p| p.name == root) else {
            return rejected("is not rooted in a parameter");
        };
        let fields: Vec<String> = path.split('.').skip(1).map(String::from).collect();
        if !root_ok(root) {
            return rejected("is not rooted in a `view`/`inout` parameter");
        }
        let through_slice = fields.len() > 1
            && !matches!(
                self.resolve_field_chain_type(&param.ty, &fields[..fields.len() - 1]),
                Some(Type::Struct(_))
            );
        if through_slice
            || self.resolve_field_chain_type(&param.ty, &fields).as_ref() != Some(ret_ty)
        {
            return rejected("is not a field with the declared borrowed type");
        }
        Ok(())
    }

    fn check_nested_source(&self, f: &FnDecl, e: &Expr, inout: bool) -> Result<(), String> {
        let ret_ty = self.projected_type(f, e);
        let Some(ret_ty) = ret_ty else {
            return Err(format!("`{}` is not a borrow", e.to_source()));
        };
        self.check_projection_source(f, e, &ret_ty, inout)
    }

    fn check_definition(&self, f: &FnDecl, stmts: &[Stmt], out: &mut Vec<Finding>) {
        let borrowed_param = |name: &str| {
            f.params.iter().any(|p| {
                p.name == name && matches!(p.ownership, Ownership::View | Ownership::Inout)
            })
        };
        let is_param = |name: &str| f.params.iter().any(|p| p.name == name);
        for s in stmts {
            let bindings: Vec<&str> = match &s.kind {
                StmtKind::Let { name, .. } => vec![name],
                StmtKind::LetMatch { name, arms, .. } => std::iter::once(name.as_str())
                    .chain(arms.iter().filter_map(|a| a.binding.as_deref()))
                    .collect(),
                StmtKind::Match { arms, .. } => {
                    arms.iter().filter_map(|a| a.binding.as_deref()).collect()
                }
                _ => Vec::new(),
            };
            for name in bindings.into_iter().filter(|n| is_param(n)) {
                escape(
                    out,
                    s.span,
                    format!(
                        "projection `{}` cannot shadow its parameter `{}`",
                        f.name, name
                    ),
                );
            }
            let target = match &s.kind {
                StmtKind::Assign { name, .. } => Some(name),
                StmtKind::FieldAssign { target, .. } => Some(target),
                StmtKind::IndexAssign { array, .. } => Some(array),
                _ => None,
            };
            if let Some(name) = target.filter(|n| borrowed_param(n)) {
                out.push((
                    "E_VIEW_MUTATE",
                    s.span,
                    format!(
                        "projection `{}` cannot mutate `{}`: callers keep their facts about it",
                        f.name, name
                    ),
                ));
            }
            for_each_stmt_expr(s, &mut |e| self.check_projection_mutation(f, e, out));
            if let StmtKind::Return(e) = &s.kind {
                if let Err(why) = self.check_projection_source(
                    f,
                    e,
                    &f.ret_ty,
                    f.ret_ownership == Ownership::Inout,
                ) {
                    escape(out, s.span, why);
                }
            }
            for block in child_blocks(s) {
                self.check_definition(f, block, out);
            }
        }
    }

    fn check_projection_mutation(&self, f: &FnDecl, e: &Expr, out: &mut Vec<Finding>) {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if let Some(sig) = self
                .resolve_call_sig(f, e)
                .filter(|s| s.ret_ownership == Ownership::Copy)
            {
                for (p, a) in sig.params.iter().zip(args) {
                    let mutates = p.ownership == Ownership::Inout
                        || p.ownership != Ownership::View
                            && matches!(
                                p.ty,
                                Type::Struct(_)
                                    | Type::Array(..)
                                    | Type::NamedArray(..)
                                    | Type::Generic { .. }
                                    | Type::TypeParam(_)
                            );
                    let rooted = field_root(a).is_some_and(|r| {
                        f.params.iter().any(|q| {
                            q.name == r && matches!(q.ownership, Ownership::View | Ownership::Inout)
                        })
                    });
                    if mutates && rooted {
                        out.push((
                            "E_VIEW_MUTATE",
                            a.span,
                            format!(
                                "projection `{}` cannot mutate `{}` through `{}`",
                                f.name,
                                a.to_source(),
                                callee
                            ),
                        ));
                    }
                }
            }
        }
        for c in children(e) {
            self.check_projection_mutation(f, c, out);
        }
    }

    fn check_block_uses(&self, f: &FnDecl, stmts: &[Stmt], out: &mut Vec<Finding>) {
        let returns = match f.ret_ownership {
            Ownership::Copy => Allow::No,
            Ownership::Inout => Allow::Inout,
            _ => Allow::View,
        };
        for s in stmts {
            let allow = if matches!(s.kind, StmtKind::Return(_)) {
                returns
            } else {
                Allow::No
            };
            for_each_stmt_expr(s, &mut |e| {
                self.check_use(f, e, allow, out);
                self.check_call_aliasing(f, e, out);
            });
            if let StmtKind::While {
                invariants,
                decreases,
                ..
            } = &s.kind
            {
                for e in invariants.iter().chain(decreases) {
                    self.check_use(f, e, Allow::No, out);
                }
            }
            for block in child_blocks(s) {
                self.check_block_uses(f, block, out);
            }
        }
    }

    pub(crate) fn report_projections(&mut self, f: &FnDecl) {
        let mut found = Vec::new();
        if f.ret_ownership != Ownership::Copy {
            if f.is_extern_c
                || f.ret_ty.is_linear()
                || self.types.contains_slice(&f.crate_name, &f.ret_ty, 0)
            {
                escape(
                    &mut found,
                    f.span,
                    format!(
                        "`{}` cannot return a borrow of `{}`",
                        f.name,
                        f.ret_ty.display()
                    ),
                );
            }
            self.check_definition(f, &f.body, &mut found);
        }
        self.check_block_uses(f, &f.body, &mut found);
        for e in f.requires.iter().chain(&f.ensures).chain(&f.decreases) {
            self.check_use(f, e, Allow::No, &mut found);
        }
        found.dedup();
        for (code, span, message) in found {
            self.emit_fn_diag(
                f,
                code,
                &span,
                message,
                None,
                "borrows are second-class: use them in place".to_string(),
            );
        }
    }
}
