use super::*;

impl FnLowerCtx<'_> {
    fn splittable(&self, ty: &Type) -> bool {
        let Type::Struct(name) = ty else { return false };
        self.mod_ctx.drops.decl(name).is_none()
            && self.types.struct_decl(name).is_some_and(|d| {
                tuple_arity(
                    d.mono_origin
                        .as_deref()
                        .unwrap_or(name)
                        .rsplit("::")
                        .next()
                        .unwrap_or(name),
                )
                .is_none()
            })
    }

    pub(crate) fn has_field_flags(&self, i: usize, fields: &[String]) -> bool {
        self.droppables[i]
            .fields
            .iter()
            .any(|f| f.path.starts_with(fields))
    }

    pub(crate) fn set_field_flags(&mut self, i: usize, fields: &[String], live: bool) {
        for j in 0..self.droppables[i].fields.len() {
            let f = &self.droppables[i].fields[j];
            if f.path.starts_with(fields) {
                if !live && !fields.is_empty() {
                    if let Some(action) = &f.action {
                        self.exits.moved(&action.binding);
                    }
                }
                self.store_flag(f.flag, live);
            }
        }
    }

    pub(crate) fn drop_registered(&mut self, i: usize, fields: &[String]) -> Result<(), String> {
        let owner = &self.droppables[i];
        for f in owner.fields.clone() {
            if f.path.starts_with(fields) {
                self.emit_flagged_drop(f.flag, f.place, &f.ty)?;
            }
        }
        Ok(())
    }

    pub(super) fn consume_field(&mut self, expr: &Expr) -> Result<(), String> {
        let (root, fields) = flatten_field_access(expr);
        if let ExprKind::Var(name) = &root.kind {
            if let Some((i, binding)) = self.vars.get(name).and_then(|b| Some((b.drop?, b))) {
                if self.has_field_flags(i, &fields)
                    && self.writable_fields(&binding.ty, &fields, false)
                {
                    self.set_field_flags(i, &fields, false);
                    return Ok(());
                }
            }
        }
        Err(format!(
            "lower: E_PARTIAL_MOVE: cannot move '{}' out of its owner",
            expr.to_source()
        ))
    }

    pub(crate) fn move_field_to(
        &mut self,
        dest: ValueId,
        ty: &Type,
        expr: &Expr,
    ) -> Result<(), String> {
        let (root, fields) = flatten_field_access(expr);
        let root_ty = self.require_type(root, "lower: missing field owner type")?;
        let (off, field_ty) = self
            .mod_ctx
            .layouts
            .resolve_field_chain(&root_ty, &fields)?;
        if field_ty != *ty {
            return Err("lower: E_TYPE_MISMATCH: mismatched field move".into());
        }
        let temp = !matches!(root.kind, ExprKind::Var(_) | ExprKind::Index(..))
            && !self.is_projection_expr(root);
        if !temp {
            self.consume_field(expr)?;
        }
        let addr = self.lower_agg_addr(root)?;
        let src = self.add_const_offset(addr, off);
        let size = self.mod_ctx.layouts.type_size(ty)?;
        if size > 0 {
            self.emit(Inst::MemCopy {
                dst: dest,
                src,
                size,
            });
        }
        if temp {
            self.drop_remainder(addr, &root_ty, &fields)?;
        }
        Ok(())
    }

    fn drop_remainder(
        &mut self,
        addr: ValueId,
        ty: &Type,
        fields: &[String],
    ) -> Result<(), String> {
        if fields.is_empty() {
            return Ok(());
        }
        if !self.splittable(ty) || !self.writable_fields(ty, fields, false) {
            return Err("lower: E_PARTIAL_MOVE: cannot split a temporary owner".into());
        }
        let Type::Struct(name) = ty else {
            unreachable!()
        };
        for (field, off, child) in self.mod_ctx.layouts.structs[name].fields.clone() {
            if !self.mod_ctx.drops.needs_drop(&child) {
                continue;
            }
            let ptr = self.add_const_offset(addr, off);
            if field == fields[0] {
                self.drop_remainder(ptr, &child, &fields[1..])?;
            } else {
                self.emit_drop(ptr, &child)?;
            }
        }
        Ok(())
    }
}
