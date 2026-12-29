use super::*;

type Path = Vec<String>;

pub struct DropPart {
    pub binding: NodeKey,
    pub fields: Vec<String>,
    pub ty: Type,
}

impl DropPart {
    pub fn name(&self, root: &str) -> String {
        if self.fields.is_empty() {
            root.to_owned()
        } else {
            format!("{root}.{}", self.fields.join("."))
        }
    }
}

impl ExitIndex {
    pub fn drop_parts<'a>(
        &self,
        binding: &NodeKey,
        name: &str,
        ty: &Type,
        drops: &DropInfo,
        decl: impl Fn(&str) -> Option<&'a StructDecl>,
    ) -> Vec<DropPart> {
        let mut stack = vec![DropPart {
            binding: binding.clone(),
            fields: Vec::new(),
            ty: ty.clone(),
        }];
        let mut parts = Vec::new();
        while let Some(part) = stack.pop() {
            if let Type::Struct(owner) = &part.ty {
                let path = std::iter::once(name.to_owned())
                    .chain(part.fields.iter().cloned())
                    .collect::<Vec<_>>();
                if drops.decl(owner).is_none() && self.bases.contains(&path) {
                    if let Some(s) = decl(owner).filter(|s| {
                        s.mono_origin
                            .as_deref()
                            .unwrap_or(owner)
                            .rsplit("::")
                            .next()
                            .and_then(tuple_arity)
                            .is_none()
                    }) {
                        let start = stack.len();
                        for (i, (field, ty)) in s.fields.iter().enumerate().rev() {
                            if drops.needs_drop(ty) {
                                let mut key = part.binding.clone();
                                key.lexical_child_path.extend([u32::MAX, i as u32]);
                                let mut fields = part.fields.clone();
                                fields.push(field.clone());
                                stack.push(DropPart {
                                    binding: key,
                                    fields,
                                    ty: ty.clone(),
                                });
                            }
                        }
                        if stack.len() > start {
                            continue;
                        }
                    }
                }
            }
            parts.push(part);
        }
        parts
    }
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct FieldState {
    pub(super) missing: BTreeSet<Path>,
    vacant: BTreeSet<Path>,
}

impl FieldState {
    pub(super) fn is_vacant(&self, path: &[String]) -> bool {
        self.vacant.iter().any(|p| path.starts_with(p))
    }

    fn take(&mut self, path: Path) {
        self.missing.insert(path.clone());
        self.vacant.insert(path);
    }

    pub(super) fn restore(&mut self, path: &[String]) {
        self.missing.retain(|p| !p.starts_with(path));
        self.vacant.retain(|p| !p.starts_with(path));
    }

    pub(super) fn merge(&mut self, other: &Self, live: bool, other_live: bool) -> bool {
        if self.missing.is_empty() && other.missing.is_empty() {
            return false;
        }
        let before = self.clone();
        self.missing.extend(other.missing.iter().cloned());
        if !live && other_live {
            self.vacant.clone_from(&other.vacant);
        } else if other_live {
            let mut common = BTreeSet::new();
            common.extend(self.vacant.iter().filter(|p| other.is_vacant(p)).cloned());
            common.extend(other.vacant.iter().filter(|p| self.is_vacant(p)).cloned());
            self.vacant = common;
        }
        *self != before
    }
}

fn projection(mut e: &Expr) -> (&Expr, Path) {
    let mut fields = Vec::new();
    while let ExprKind::FieldAccess(base, field) = &e.kind {
        fields.push(field.clone());
        e = base;
    }
    fields.reverse();
    (e, fields)
}

impl Pass<'_, '_> {
    fn member(&self, ty: &Type, field: &str) -> Option<Type> {
        let (name, args) = match ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        let decl = self.table.struct_decl(&self.crate_name, name)?;
        let (_, ty) = decl.fields.iter().find(|(k, _)| k == field)?;
        if args.is_empty() {
            return Some(ty.clone());
        }
        let map = decl
            .type_params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        Some(subst_ty_own(ty, &map))
    }

    pub(super) fn field_type(&self, ty: Option<&Type>, fields: &[String]) -> Option<Type> {
        fields
            .iter()
            .try_fold(ty?.clone(), |ty, f| self.member(&ty, f))
    }

    pub(super) fn check_fields(&mut self, path: &[String], span: &Span, write: bool) {
        let Some((name, fields)) = path.split_first() else {
            return;
        };
        let Some(v) = self.var(name) else { return };
        if let Some(p) = v
            .fields
            .missing
            .iter()
            .find(|p| overlaps(p, fields) && (!write || p.len() < fields.len()))
        {
            self.diag(
                "E_USE_AFTER_MOVE",
                span,
                format!(
                    "cannot use `{}` because `{name}.{}` was moved on some path",
                    path.join("."),
                    p.join(".")
                ),
                "replace the moved field before using it or its owner",
            );
        }
    }

    pub(super) fn invalid_field_move(&mut self, e: &Expr) {
        self.diag(
            "E_PARTIAL_MOVE",
            &e.span,
            format!("cannot move the field `{}` out of its owner", e.to_source()),
            "borrow the field or move it from an owned struct without a custom drop",
        );
    }

    fn movable(&self, ty: Option<&Type>, fields: &[String]) -> bool {
        let mut parent = ty.cloned();
        for field in fields {
            let Some(ref t @ (Type::Struct(ref name) | Type::Generic { ref name, .. })) = parent
            else {
                return false;
            };
            if self.table.info.decl(name).is_some()
                || self.table.tuple_len(&self.crate_name, t).is_some()
                || self
                    .table
                    .struct_decl(&self.crate_name, name)
                    .is_none_or(|d| d.view_fields.contains(field))
            {
                return false;
            }
            parent = self.member(t, field);
        }
        parent.is_some_and(|t| {
            !t.is_linear() && (self.needs_drop(Some(&t)) || self.has_noncopy_type_param(&t))
        })
    }

    pub(super) fn move_field(&mut self, e: &Expr, ty: Option<&Type>) {
        let Some(path) = place_path(e) else {
            return self.invalid_field_move(e);
        };
        let name = &path[0];
        let Some((i, j)) = self.find(name) else {
            return self.invalid_field_move(e);
        };
        let v = &self.scopes[i][j];
        if let Some(access) = &v.match_access {
            access.moved.set(true);
        }
        if v.borrow
            || self.self_name.as_ref() == Some(name)
            || !self.movable(v.ty.as_ref(), &path[1..])
            || ty.is_some_and(Type::is_linear)
        {
            return self.invalid_field_move(e);
        }
        if let (Some(transfer), Some(binding), Some(root_ty)) =
            (&mut self.transfer, &v.binding, &v.ty)
        {
            let parts = self
                .index
                .drop_parts(binding, name, root_ty, &self.table.info, |n| {
                    self.table.struct_decl(&self.crate_name, n)
                });
            transfer.extend(
                parts
                    .into_iter()
                    .filter(|p| p.fields.starts_with(&path[1..]))
                    .map(|p| p.binding),
            );
        }
        self.check_access(&path, true, e.span);
        self.scopes[i][j].fields.take(path[1..].to_vec());
    }

    pub(super) fn field_value(&mut self, e: &Expr, mode: Use) -> Val {
        let (root, fields) = projection(e);
        let temporary = !is_place(root) && !self.is_borrow_call(root);
        let b = self.value(
            root,
            if temporary && mode == Use::Move {
                Use::Move
            } else {
                Use::Base
            },
        );
        let ty = if matches!(b.ty, Some(Type::Slice(_))) && fields == ["len"] {
            Some(Type::I64)
        } else {
            self.field_type(b.ty.as_ref(), &fields)
        };
        let loans = if self.contains_slice(ty.as_ref()) {
            loans::project(b.loans, &fields)
        } else {
            Loans::new()
        };
        let moving = mode == Use::Move && self.move_only(ty.as_ref());
        if moving && !temporary {
            self.move_field(e, ty.as_ref());
        }
        if temporary && mode == Use::Move && self.needs_drop(b.ty.as_ref()) {
            if moving && !self.movable(b.ty.as_ref(), &fields) {
                self.invalid_field_move(e);
            } else if moving {
                let mut state = FieldState::default();
                state.take(fields);
                self.record_remaining(b.ty.as_ref(), &state, &[], &e.span);
            } else {
                self.diag(
                    "E_DROP_TEMP",
                    &e.span,
                    format!(
                        "droppable temporary `{}` cannot be borrowed",
                        root.to_source()
                    ),
                    "bind the value with `let` first",
                );
            }
        }
        let from_drop = b.derived || b.from_drop && !moving;
        let derived = from_drop && ty.as_ref().is_some_and(|t| self.contains_slice(Some(t)));
        Val {
            loans,
            ty,
            from_drop,
            derived,
        }
    }

    pub(super) fn record_remaining(
        &mut self,
        ty: Option<&Type>,
        state: &FieldState,
        path: &[String],
        span: &Span,
    ) {
        let Some(ty) = ty.filter(|ty| self.needs_drop(Some(ty))) else {
            return;
        };
        if state.is_vacant(path) {
            return;
        }
        if state.vacant.iter().any(|p| p.starts_with(path)) {
            if let Type::Struct(n) | Type::Generic { name: n, .. } = ty {
                if let Some(decl) = self.table.struct_decl(&self.crate_name, n) {
                    for (field, _) in &decl.fields {
                        let mut sub = path.to_vec();
                        sub.push(field.clone());
                        self.record_remaining(self.member(ty, field).as_ref(), state, &sub, span);
                    }
                    return;
                }
            }
        }
        self.record_drop(Some(ty), span);
    }
}
