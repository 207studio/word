use super::*;

impl Pass<'_, '_> {
    pub(super) fn binding_id(&self, name: &str) -> Option<usize> {
        let (i, j) = self.find(name)?;
        Some(self.scopes[..i].iter().map(Vec::len).sum::<usize>() + j)
    }

    pub(super) fn check_access(&mut self, path: &[String], write: bool, span: Span) {
        let Some((name, fields)) = path.split_first() else {
            return;
        };
        let Some(id) = self.binding_id(name) else {
            return;
        };
        let conflict = self.scopes.iter().flatten().find(|v| {
            v.lifetime.active
                && v.loans.iter().any(|loan| {
                    loan.root == id && (write || loan.exclusive) && overlaps(fields, &loan.fields)
                })
        });
        let retained = self.var(name).and_then(|v| {
            v.lifetime
                .retained
                .iter()
                .find(|(_, held, exclusive)| (write || *exclusive) && overlaps(fields, held))
        });
        if let Some(borrower) = conflict.map(|v| &v.name).or_else(|| retained.map(|r| &r.0)) {
            self.diag(
                "E_ALIAS_CONFLICT",
                &span,
                format!(
                    "cannot access `{}` while borrowed by `{}`",
                    path.join("."),
                    borrower
                ),
                "end the borrow before accessing the owner",
            );
        }
        if write && !fields.is_empty() && self.readonly_field(name, fields) {
            self.diag(
                "E_VIEW_MUTATE",
                &span,
                format!("cannot mutate view field `{}`", path.join(".")),
                "use a writable field",
            );
        }
    }

    pub(super) fn check_mutation(&mut self, path: &[String], span: Span) {
        if let Some(access) = self.var(&path[0]).and_then(|v| v.match_access.as_ref()) {
            access.written.set(true);
        }
        self.check_access(path, true, span);
    }

    pub(super) fn readonly_field(&self, name: &str, fields: &[String]) -> bool {
        let Some(mut ty) = self.var(name).and_then(|v| v.ty.as_ref()) else {
            return false;
        };
        for field in fields {
            match ty {
                Type::Struct(n) | Type::Generic { name: n, .. } => {
                    let Some(d) = self.table.struct_decl(&self.crate_name, n) else {
                        break;
                    };
                    if d.view_fields.contains(field) {
                        return true;
                    }
                    let Some((_, t)) = d.fields.iter().find(|(k, _)| k == field) else {
                        break;
                    };
                    ty = t;
                }
                Type::Slice(t) | Type::Array(t, _) | Type::NamedArray(t, _) => ty = t,
                _ => break,
            }
        }
        false
    }

    pub(super) fn check_write(&mut self, e: &Expr) {
        if let Some(path) = place_path(e) {
            self.check_access(&path, true, e.span);
        }
    }

    pub(super) fn view_struct(&self, ty: Option<&Type>) -> bool {
        matches!(ty, Some(Type::Struct(n) | Type::Generic{name:n,..}) if self.table.struct_decl(&self.crate_name,n).is_some_and(|d| !d.view_fields.is_empty()))
    }

    pub(super) fn projected(&self, e: &Expr) -> Option<Ownership> {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        self.table
            .sig(&self.crate_name, callee)
            .map(|s| s.projection)
            .filter(|p| *p != Ownership::Copy)
    }

    pub(super) fn incoming_slice(&self, e: &Expr) -> bool {
        self.table
            .slice_sources
            .all_sources(&self.crate_name, e, &mut |name| {
                self.var(name).is_some_and(|v| v.incoming_slice)
            })
    }

    pub(super) fn origins(&self, e: &Expr, exclusive: bool, out: &mut Vec<Loan>) {
        if let Some(path) = place_path(e) {
            if let Some(root) = self.binding_id(&path[0]) {
                out.push(Loan {
                    root,
                    fields: path[1..].to_vec(),
                    exclusive,
                });
            }
            return;
        }
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                if let Some(inputs) = self.table.slice_sources.inputs(&self.crate_name, callee) {
                    for &i in inputs {
                        if let Some(arg) = args.get(i) {
                            self.origins(arg, exclusive, out);
                        }
                    }
                } else if let Some(sig) = self.table.sig(&self.crate_name, callee) {
                    for (p, a) in sig.params.iter().zip(args) {
                        if matches!(p.ownership, Ownership::View | Ownership::Inout)
                            || self.contains_slice(Some(&p.ty))
                        {
                            self.origins(a, exclusive && p.ownership != Ownership::View, out);
                        }
                    }
                } else if matches!(
                    callee.as_str(),
                    "slice.from_array" | "slice.from_buf" | "mem.slice" | "slice.get" | PLACE
                ) {
                    if let Some(a) = args.first() {
                        self.origins(a, exclusive, out)
                    }
                }
            }
            ExprKind::StructLit { name, fields, .. } => {
                if let Some(d) = self.table.struct_decl(&self.crate_name, name) {
                    for (k, v) in fields {
                        if d.view_fields.contains(k) {
                            self.origins(v, false, out)
                        }
                    }
                }
            }
            ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => self.origins(b, exclusive, out),
            _ => {}
        }
    }

    pub(super) fn attach_loans(&mut self, loans: Vec<Loan>, incoming_slice: bool) {
        let outlives = !loans.is_empty()
            && loans.iter().all(|l| {
                self.scopes
                    .iter()
                    .flatten()
                    .nth(l.root)
                    .is_some_and(|v| v.outlives)
            });
        let var = self.scopes.last_mut().unwrap().last_mut().unwrap();
        var.loans = loans;
        var.outlives = outlives;
        var.incoming_slice = incoming_slice;
    }

    pub(super) fn slice_loan(&self, e: &Expr) -> Option<Ownership> {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        let sig = self.table.sig(&self.crate_name, callee)?;
        if !matches!(sig.ret_ty, Type::Slice(_)) {
            return None;
        }
        if self
            .table
            .slice_sources
            .inputs(&self.crate_name, callee)
            .is_some()
        {
            Some(Ownership::View)
        } else if sig.params.iter().any(|p| p.ownership == Ownership::Inout) {
            Some(Ownership::Inout)
        } else if sig.params.iter().any(|p| p.ownership == Ownership::View) {
            Some(Ownership::View)
        } else {
            None
        }
    }
}
