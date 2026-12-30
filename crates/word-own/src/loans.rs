use super::*;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Origin {
    pub root: usize,
    pub fields: Vec<String>,
    pub exclusive: bool,
    pub holder: Vec<String>,
    pub symbolic: bool,
}

pub(super) type Loans = BTreeSet<Origin>;

pub(super) fn project(loans: Loans, fields: &[String]) -> Loans {
    loans
        .into_iter()
        .filter_map(|mut loan| {
            if !overlaps(&loan.holder, fields) {
                return None;
            }
            if loan.symbolic && fields.len() > loan.holder.len() {
                loan.fields.extend_from_slice(&fields[loan.holder.len()..]);
                loan.fields.truncate(DEPTH_LIMIT);
            }
            loan.holder.drain(..fields.len().min(loan.holder.len()));
            Some(loan)
        })
        .collect()
}

pub(super) fn embed(loans: &mut Loans, fields: &[String], src: Loans) {
    loans.extend(src.into_iter().map(|mut loan| {
        loan.holder.splice(..0, fields.iter().cloned());
        loan.holder.truncate(DEPTH_LIMIT);
        loan
    }));
}

impl Var {
    pub(super) fn merge_loans(&mut self, other: &Self) -> bool {
        let prior = self.loans.len();
        self.loans.extend(other.loans.iter().cloned());
        let lost = self.outlives && !other.outlives;
        self.outlives &= other.outlives;
        lost || prior != self.loans.len()
    }
}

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

    pub(super) fn origins(&self, e: &Expr, exclusive: bool, out: &mut Loans) {
        if let Some(path) = place_path(e) {
            if let Some(root) = self.binding_id(&path[0]) {
                out.insert(Origin {
                    holder: Vec::new(),
                    symbolic: false,
                    root,
                    fields: path[1..].to_vec(),
                    exclusive,
                });
            }
            return;
        }
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                if let Some(sig) = self.table.sig(&self.crate_name, callee) {
                    if let Some(inputs) = self.table.slice_sources(sig) {
                        for source in inputs {
                            if let Some(arg) = args.get(source.param) {
                                self.origins(arg, exclusive, out);
                            }
                        }
                        return;
                    }
                    for (p, a) in sig.params.iter().zip(args) {
                        if matches!(p.ownership, Ownership::View | Ownership::Inout)
                            || self.contains_slice(Some(&p.ty))
                        {
                            self.origins(a, exclusive && p.ownership != Ownership::View, out);
                        }
                    }
                } else if matches!(
                    callee.as_str(),
                    "slice.from_array"
                        | "slice.from_buf"
                        | "mem.slice"
                        | "slice.get"
                        | "slice.sub"
                        | "slice.subslice"
                        | PLACE
                ) {
                    if let Some(a) = args.first() {
                        self.origins(a, exclusive, out)
                    }
                }
            }
            ExprKind::StructLit { name, fields, .. } => {
                if let Some(d) = self.table.struct_decl(&self.crate_name, name) {
                    for (k, v) in fields {
                        if d.view_fields.contains(k)
                            || d.fields
                                .iter()
                                .any(|(name, ty)| name == k && self.contains_slice(Some(ty)))
                        {
                            self.origins(v, false, out)
                        }
                    }
                }
            }
            ExprKind::FieldAccess(b, _)
            | ExprKind::Index(b, _)
            | ExprKind::EnumVariant {
                payload: Some(b), ..
            } => self.origins(b, exclusive, out),
            _ => {}
        }
    }

    pub(super) fn check_loan_scope(&mut self, loans: &mut Loans, depth: usize, span: Span) {
        if loans.is_empty() {
            return;
        }
        let end = self.scopes[..depth].iter().map(Vec::len).sum::<usize>();
        let mut resolved = Loans::new();
        let mut escaped = false;
        let mut work: Vec<Origin> = std::mem::take(loans).into_iter().collect();
        let mut seen = BTreeSet::new();
        while let Some(loan) = work.pop() {
            if loan.root < end {
                resolved.insert(loan);
                continue;
            }
            let Some(v) = self.scopes.iter().flatten().nth(loan.root) else {
                escaped = true;
                continue;
            };
            if !v.loans.is_empty()
                && (v.inout || v.view || matches!(v.ty, Some(Type::Slice(_))))
                && seen.insert((loan.root, loan.holder.clone(), loan.exclusive))
            {
                for parent in &v.loans {
                    let mut fields = parent.fields.clone();
                    fields.extend(loan.fields.iter().cloned());
                    work.push(Origin {
                        holder: loan.holder.clone(),
                        symbolic: parent.symbolic,
                        root: parent.root,
                        fields,
                        exclusive: loan.exclusive || parent.exclusive,
                    });
                }
            } else {
                escaped = true;
            }
        }
        *loans = resolved;
        if escaped {
            self.diag(
                "E_STACK_ESCAPE",
                &span,
                "slice outlives its backing storage".into(),
                "bind the owner in the enclosing scope",
            );
        }
    }

    pub(super) fn outlives(&self, loans: &Loans) -> bool {
        !loans.is_empty()
            && loans.iter().all(|l| {
                self.scopes
                    .iter()
                    .flatten()
                    .nth(l.root)
                    .is_some_and(|v| v.outlives)
            })
    }

    pub(super) fn attach_loans(&mut self, loans: Loans, incoming_slice: bool) {
        let outlives = self.outlives(&loans);
        let var = self.scopes.last_mut().unwrap().last_mut().unwrap();
        var.loans = loans;
        var.outlives = outlives;
        var.incoming_slice = incoming_slice;
    }

    pub(super) fn slice_loan(&self, e: &Expr) -> Option<Ownership> {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        if matches!(
            callee.as_str(),
            "slice.from_array"
                | "slice.from_buf"
                | "mem.slice"
                | "slice.sub"
                | "slice.subslice"
                | "slice.get"
        ) {
            return Some(Ownership::View);
        }
        let sig = self.table.sig(&self.crate_name, callee)?;
        if !matches!(sig.ret_ty, Type::Slice(_)) {
            return None;
        }
        let inputs = self.table.slice_sources(sig);
        let has = |kind| {
            sig.params.iter().enumerate().any(|(i, p)| {
                p.ownership == kind
                    && inputs.is_none_or(|sources| sources.iter().any(|s| s.param == i))
            })
        };
        if has(Ownership::Inout) {
            Some(Ownership::Inout)
        } else if has(Ownership::View) || inputs.is_some_and(|sources| !sources.is_empty()) {
            Some(Ownership::View)
        } else {
            None
        }
    }
}
