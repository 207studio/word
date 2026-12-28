use crate::nodes::{flatten_field_access, Expr, ExprKind, MatchArm, Stmt, StmtKind};
use word_ast::ast::*;
use word_ast::NodeKey;
use word_hir::HirMatchArm;
use word_own::{DropAction, ExitKind, ExitPlans};

use crate::exits::BodyExits;
use crate::hir_types::BodyTypes;
use crate::lower::{Binding, Droppable, FieldDrop, FnLowerCtx, ModuleLowerCtx, Place};
use crate::lower_ext::{check_projection_positions, is_diverging_call};
use word_ir::ir::{
    FuncId, Inst, IrBinOp, IrFunc, IrParam, IrRetTy, IrType, MemWidth, SlotId, Terminator, ValueId,
};
use word_ir::layout::{is_numeric_literal, mem_width_of, EnumLayout};

mod chain;
mod fields;
pub(crate) use chain::{box_elements, DropBody};

fn is_diverging_stmt(stmt: &Stmt) -> bool {
    matches!(&stmt.kind, StmtKind::Expr(e) if is_diverging_call(e))
}

pub(crate) fn drop_fn_name(type_name: &str) -> String {
    format!("drop${}", type_name)
}

fn nominal_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Struct(n) | Type::Enum(n) => Some(n),
        _ => None,
    }
}

impl<'a> FnLowerCtx<'a> {
    pub(crate) fn check_supported(&self, ty: &Type) -> Result<(), String> {
        check_supported_type(self.mod_ctx, ty)
    }

    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    pub(crate) fn end_block(&mut self, body: &[Stmt]) -> Result<(), String> {
        if let Some(last) = body.last() {
            self.emit_exit(
                self.scopes.len() - 1,
                self.exits.index.at(&last.path),
                ExitKind::Scope,
                last.span,
            )?;
        }
        self.scopes.pop();
        Ok(())
    }

    pub(crate) fn register_owned(
        &mut self,
        place: Place,
        ty: Type,
        binding: NodeKey,
        name: &str,
    ) -> Result<usize, String> {
        let parts = self
            .exits
            .index
            .drop_parts(&binding, name, &ty, &self.mod_ctx.drops, |n| {
                self.types.struct_decl(n)
            });
        let mut fields = Vec::new();
        for part in parts {
            let (_, type_key) = nominal_name(&part.ty)
                .and_then(|n| self.mod_ctx.drop_fns.get(n))
                .ok_or_else(|| {
                    format!(
                        "lower: E_UNSUPPORTED_DROP: cannot drop '{}'",
                        part.ty.display()
                    )
                })?;
            let action = DropAction {
                name: part.name(name),
                binding: part.binding,
                type_key: type_key.clone(),
            };
            let field = if part.fields.is_empty() {
                place
            } else {
                let (off, _) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&ty, &part.fields)?;
                let base = self.place_addr(place);
                Place::Ptr(self.add_const_offset(base, off))
            };
            fields.push(self.field_drop(field, part.ty, part.fields, Some(action)));
        }
        Ok(self.register_droppable(Some(binding), fields))
    }

    fn field_drop(
        &mut self,
        place: Place,
        ty: Type,
        path: Vec<String>,
        action: Option<DropAction>,
    ) -> FieldDrop {
        let flag = self.alloc_slot(8, 8);
        self.store_flag(flag, true);
        FieldDrop {
            place,
            ty,
            path,
            action,
            flag,
        }
    }

    fn register_temp(&mut self, place: Place, ty: Type) {
        let field = self.field_drop(place, ty, Vec::new(), None);
        self.register_droppable(None, vec![field]);
    }

    fn register_droppable(&mut self, binding: Option<NodeKey>, fields: Vec<FieldDrop>) -> usize {
        let idx = self.droppables.len();
        self.droppables.push(Droppable { binding, fields });
        if let Some(scope) = self.scopes.last_mut() {
            scope.push(idx);
        }
        idx
    }

    pub(crate) fn store_flag(&mut self, flag: SlotId, live: bool) {
        self.exits.store_flag(self.cur_bb, flag, live);
        let addr = self.emit_slot_addr(flag);
        let v = self.emit_const_int(live as i64, IrType::I64);
        self.emit_store(addr, 0, v, MemWidth::I64);
    }

    pub(crate) fn set_drop_flag(&mut self, binding: &Binding, live: bool) {
        if let Some(flag) = binding.inout_live {
            self.store_flag(flag, live);
        }
        if let Some(i) = binding.drop {
            if let (false, Some(key)) = (live, &self.droppables[i].binding) {
                self.exits.moved(key);
            }
            self.set_field_flags(i, &[], live);
        }
    }

    pub(crate) fn emit_exit(
        &mut self,
        from_depth: usize,
        key: NodeKey,
        kind: ExitKind,
        span: Span,
    ) -> Result<(), String> {
        if self.cur_terminated {
            return Ok(());
        }
        let plan = self.exits.edge(key, kind, span)?;
        let pending: Vec<usize> = self
            .scopes
            .iter()
            .skip(from_depth)
            .rev()
            .flat_map(|s| s.iter().rev())
            .copied()
            .collect();
        let mut flags = plan.live_flags.iter();
        let mut cleanup = plan.cleanup_lifo.iter().peekable();
        let start = self.cur_bb;
        let mismatch =
            || format!("lower: E_EXIT_PLAN: inconsistent cleanup on {kind:?} at {span:?}");
        for i in pending {
            for field in self.droppables[i].fields.clone() {
                if let Some(action) = &field.action {
                    if flags.next() != Some(&action.binding) {
                        return Err(mismatch());
                    }
                    let guarded = cleanup.next_if_eq(&action).is_some();
                    self.exits.expect_flag(start, field.flag, guarded, span);
                    if !guarded {
                        continue;
                    }
                }
                self.emit_flagged_drop(field.flag, field.place, &field.ty)?;
            }
        }
        if flags.next().is_some() || cleanup.next().is_some() {
            return Err(mismatch());
        }
        Ok(())
    }

    fn emit_flagged_drop(&mut self, flag: SlotId, place: Place, ty: &Type) -> Result<(), String> {
        let flag_addr = self.emit_slot_addr(flag);
        let live = self.emit_load(flag_addr, 0, MemWidth::I64, IrType::I64);
        let cond = self.ensure_bool(live)?;
        let drop_bb = self.new_block();
        let next_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond,
            then_bb: drop_bb,
            then_args: Vec::new(),
            else_bb: next_bb,
            else_args: Vec::new(),
        });
        self.switch_to(drop_bb);
        let addr = self.place_addr(place);
        self.emit_drop(addr, ty)?;
        self.terminate(Terminator::Jump {
            target: next_bb,
            args: Vec::new(),
        });
        self.switch_to(next_bb);
        Ok(())
    }

    pub(crate) fn drop_old_value(&mut self, binding: &Binding) -> Result<(), String> {
        if let Some(flag) = binding.inout_live {
            return self.emit_flagged_drop(flag, binding.place, &binding.ty);
        }
        match binding.drop {
            Some(i) => self.drop_registered(i, &[]),
            None => {
                let addr = self.place_addr(binding.place);
                self.emit_drop(addr, &binding.ty)
            }
        }
    }

    pub(crate) fn emit_drop(&mut self, addr: ValueId, ty: &Type) -> Result<(), String> {
        if !self.mod_ctx.drops.needs_drop(ty) {
            return Ok(());
        }
        let callee = nominal_name(ty)
            .and_then(|n| self.mod_ctx.drop_fns.get(n))
            .map(|(id, _)| *id)
            .ok_or_else(|| {
                format!(
                    "lower: E_UNSUPPORTED_DROP: cannot drop a value of type '{}'",
                    ty.display()
                )
            })?;
        self.emit_line();
        self.emit(Inst::Call {
            dst: None,
            dst_len: None,
            callee,
            args: vec![addr],
            sret: None,
        });
        self.emit_line();
        Ok(())
    }

    /// Marks the source of a by-value use of a droppable value as moved.
    pub(crate) fn consume(&mut self, expr: &Expr) -> Result<(), String> {
        match &expr.kind {
            ExprKind::Var(name) => {
                if let Some(binding) = self.vars.get(name).cloned() {
                    if binding.borrowed() {
                        return Err(format!(
                            "lower: E_PARTIAL_MOVE: cannot move borrowed value '{}'",
                            name
                        ));
                    }
                    self.set_drop_flag(&binding, false);
                }
                Ok(())
            }
            ExprKind::FieldAccess(..) => self.consume_field(expr),
            ExprKind::Index(_, _) => Err(format!(
                "lower: E_PARTIAL_MOVE: cannot move '{}' out of its owner",
                expr.to_source()
            )),
            ExprKind::Call { callee, .. } if callee == "slice.get" => {
                Err("lower: E_PARTIAL_MOVE: cannot move out of a slice".to_string())
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn lower_match(
        &mut self,
        scrutinee: &Expr,
        (arms, hir_arms): (&[MatchArm], &[HirMatchArm]),
        let_target: Option<(SlotId, &Type)>,
    ) -> Result<(), String> {
        let scrut_ty = self.ty_of(scrutinee);
        self.check_match_arms(scrut_ty.as_ref(), arms, hir_arms)?;
        let exhaustive = self.is_exhaustive_match(scrut_ty.as_ref(), arms);
        if let (Some((_, ty)), false) = (let_target, exhaustive) {
            if *ty != Type::Unit {
                return Err(
                    "lower: E_NON_EXHAUSTIVE_MATCH: a value `match` needs a `_` arm or every variant"
                        .to_string(),
                );
            }
        }
        let is_payload = matches!(
            &scrut_ty,
            Some(Type::Enum(n)) if self.mod_ctx.layouts.is_payload_enum(n)
        );
        let droppable = scrut_ty
            .as_ref()
            .filter(|t| self.mod_ctx.drops.needs_drop(t))
            .cloned();
        let inout = arms.first().is_some_and(|a| a.inout);
        let root = flatten_field_access(scrutinee).0;
        let inspect = matches!(root.kind, ExprKind::Var(_))
            && hir_arms.iter().all(|arm| {
                self.types
                    .binding(arm)
                    .is_none_or(|(_, ty)| !self.mod_ctx.drops.is_move_only(&ty))
            });
        let owned = !inout
            && !inspect
            && droppable.is_some()
            && match &root.kind {
                ExprKind::Var(n) => self.vars.get(n).is_some_and(|b| !b.borrowed()),
                ExprKind::Index(_, _) => false,
                _ => !self.is_projection_expr(root),
            };
        let has_own_decl = droppable
            .as_ref()
            .and_then(nominal_name)
            .is_some_and(|n| self.mod_ctx.drops.decl(n).is_some());
        let splits = owned && !has_own_decl;
        let owned_place = splits && matches!(root.kind, ExprKind::Var(_));
        let owned_temp = owned && !owned_place;

        let (scrut_addr, scrut_tag) = match &droppable {
            None if !inout && !is_payload && arms.iter().all(|arm| arm.pattern.is_none()) => {
                self.lower_expr_discard(scrutinee)?;
                (None, self.emit_const_int(0, IrType::I64))
            }
            _ if inout => {
                if !self.mutable_place(scrutinee) {
                    return Err("lower: E_VIEW_MUTATE: match inout requires a mutable place".into());
                }
                let (addr, ty) = self
                    .lower_place(scrutinee)?
                    .ok_or("lower: match inout requires a place")?;
                if is_payload || droppable.is_some() {
                    (Some(addr), self.load_enum_tag(addr))
                } else {
                    (None, self.load_element(addr, &ty))
                }
            }
            Some(ty) if owned_temp => {
                let size = self.mod_ctx.layouts.type_size(ty)?;
                let tmp = self.alloc_slot(size, 8);
                let addr = self.emit_slot_addr(tmp);
                self.lower_init_at_addr(addr, ty, scrutinee)?;
                let tag = self.load_enum_tag(addr);
                (Some(addr), tag)
            }
            _ if is_payload || droppable.is_some() => {
                let addr = match &scrutinee.kind {
                    ExprKind::Var(n) if self.vars.contains_key(n) => self.var_addr(n)?,
                    _ => match self.lower_place(scrutinee)? {
                        Some((addr, _)) => addr,
                        None => self.lower_agg_addr(scrutinee)?,
                    },
                };
                let tag = self.load_enum_tag(addr);
                (Some(addr), tag)
            }
            _ => (None, self.lower_scalar_expr(scrutinee)?),
        };
        let tag_ty = self.val_type(scrut_tag);

        let saved_vars = self.vars.clone();
        let mut end_jumps = Vec::new();
        let mut saw_wildcard = false;

        for (arm, hir_arm) in arms.iter().zip(hir_arms) {
            self.vars = saved_vars.clone();
            let next_bb = match &arm.pattern {
                Some(pat) => {
                    let pat_tag = self.lower_match_pattern_tag(pat, tag_ty)?;
                    let eq = if tag_ty.is_float() {
                        IrBinOp::FEq
                    } else {
                        IrBinOp::Eq
                    };
                    let cmp = self.emit_binop(eq, scrut_tag, pat_tag, IrType::Bool);
                    let arm_bb = self.new_block();
                    let next_bb = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: cmp,
                        then_bb: arm_bb,
                        then_args: Vec::new(),
                        else_bb: next_bb,
                        else_args: Vec::new(),
                    });
                    self.switch_to(arm_bb);
                    Some(next_bb)
                }
                None => {
                    saw_wildcard = true;
                    None
                }
            };

            self.push_scope();
            if let (true, Some(ty), Some(addr)) = (owned && has_own_decl, &droppable, scrut_addr) {
                self.register_temp(Place::Ptr(addr), ty.clone());
            }
            if let (Some(_), Some(addr)) = (&arm.pattern, scrut_addr) {
                if owned_place {
                    self.consume(scrutinee)?;
                }
                self.bind_arm_payload(arm, hir_arm, addr, splits)?;
            } else if let (true, Some(ty), Some(addr)) =
                (owned_temp && splits, &droppable, scrut_addr)
            {
                self.register_temp(Place::Ptr(addr), ty.clone());
            }
            let body = match &arm.binding {
                Some(name) => self.lower_unpack(name, &arm.body)?,
                None => &arm.body,
            };
            self.lower_match_arm_body(body, let_target)?;
            self.emit_exit(
                self.scopes.len() - 1,
                self.exits.index.at(&arm.path),
                ExitKind::Arm,
                scrutinee.span,
            )?;
            self.scopes.pop();

            if !self.cur_terminated {
                end_jumps.push(self.cur_bb);
            }
            match next_bb {
                Some(bb) => self.switch_to(bb),
                None => break,
            }
        }

        if !saw_wildcard && exhaustive {
            self.terminate(Terminator::Unreachable);
        } else if !saw_wildcard && !self.cur_terminated {
            if let (true, Some(ty), Some(addr)) = (owned_temp, &droppable, scrut_addr) {
                self.emit_drop(addr, ty)?;
            }
            end_jumps.push(self.cur_bb);
        }

        self.vars = saved_vars;
        self.join(end_jumps);
        Ok(())
    }

    fn check_match_arms(
        &self,
        scrut_ty: Option<&Type>,
        arms: &[MatchArm],
        hir_arms: &[HirMatchArm],
    ) -> Result<(), String> {
        for (arm, hir_arm) in arms.iter().zip(hir_arms) {
            if let Some(name) = &arm.binding {
                if self.types.binding(hir_arm).is_none() {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: match arm binds '{}' but its pattern has no payload",
                        name
                    ));
                }
            }
            if let Some(ExprKind::EnumVariant { enum_name, .. }) =
                arm.pattern.as_ref().map(|p| &p.kind)
            {
                if scrut_ty.is_none() && self.mod_ctx.layouts.is_payload_enum(enum_name) {
                    return Err(format!(
                        "lower: cannot infer the type of a `match` scrutinee over enum '{}'",
                        enum_name
                    ));
                }
            }
        }
        Ok(())
    }

    fn is_exhaustive_match(&self, scrut_ty: Option<&Type>, arms: &[MatchArm]) -> bool {
        if arms.iter().any(|a| a.pattern.is_none()) {
            return true;
        }
        if scrut_ty == Some(&Type::Bool) {
            let has_true = arms.iter().any(|a| {
                matches!(
                    a.pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::Bool(true))
                )
            });
            let has_false = arms.iter().any(|a| {
                matches!(
                    a.pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::Bool(false))
                )
            });
            return has_true && has_false;
        }
        let Some(Type::Enum(name)) = scrut_ty else {
            return false;
        };
        let Some(variants) = self.mod_ctx.enums.get(name) else {
            return false;
        };
        !variants.is_empty()
            && variants.keys().all(|v| {
                arms.iter().any(|a| {
                    matches!(
                        a.pattern.as_ref().map(|p| &p.kind),
                        Some(ExprKind::EnumVariant { variant, .. }) if variant == v
                    )
                })
            })
    }

    pub(crate) fn join(&mut self, ends: Vec<word_ir::ir::BlockId>) {
        match ends.len() {
            0 => self.cur_terminated = true,
            1 => self.switch_to(ends[0]),
            _ => {
                let merge_bb = self.new_block();
                for bb in ends {
                    self.set_block_term(
                        bb,
                        Terminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        },
                    );
                }
                self.switch_to(merge_bb);
            }
        }
    }

    fn lower_match_arm_body(
        &mut self,
        body: &[Stmt],
        let_target: Option<(SlotId, &Type)>,
    ) -> Result<(), String> {
        let Some((target_slot, target_ty)) = let_target else {
            return self.lower_stmts(body);
        };
        if let Some((last, prefix)) = body.split_last() {
            self.lower_stmts(prefix)?;
            if self.cur_terminated {
                return Ok(());
            }
            match &last.kind {
                StmtKind::Expr(val) if !is_diverging_stmt(last) => {
                    self.exits.begin_transfer();
                    let target_addr = self.emit_slot_addr(target_slot);
                    return self.lower_init_at_addr(target_addr, target_ty, val);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } if !else_body.is_empty() => {
                    return self.lower_value_if(cond, then_body, else_body, target_slot, target_ty);
                }
                _ => self.lower_stmt(last)?,
            }
        }
        if self.cur_terminated || *target_ty == Type::Unit {
            return Ok(());
        }
        Err(format!(
            "lower: E_TYPE_MISMATCH: match arm must end with a `{}` value or diverge (`ret`/`break`); \
             `match`, `while`, `let` and `if` without `else` produce no value",
            target_ty.display()
        ))
    }

    /// `if`/`else` as the value of a match arm: each branch yields into the same slot.
    fn lower_value_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        target_slot: SlotId,
        target_ty: &Type,
    ) -> Result<(), String> {
        let cond_raw = self.lower_scalar_expr(cond)?;
        let cond_bool = self.ensure_bool(cond_raw)?;
        let then_bb = self.new_block();
        let else_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: cond_bool,
            then_bb,
            then_args: Vec::new(),
            else_bb,
            else_args: Vec::new(),
        });
        let saved_vars = self.vars.clone();
        let mut ends = Vec::new();
        for (bb, body) in [(then_bb, then_body), (else_bb, else_body)] {
            self.vars = saved_vars.clone();
            self.switch_to(bb);
            self.push_scope();
            self.lower_match_arm_body(body, Some((target_slot, target_ty)))?;
            self.end_block(body)?;
            if !self.cur_terminated {
                ends.push(self.cur_bb);
            }
        }
        self.vars = saved_vars;
        self.join(ends);
        Ok(())
    }

    fn lower_match_pattern_tag(&mut self, pat: &Expr, tag_ty: IrType) -> Result<ValueId, String> {
        if let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &pat.kind
        {
            let disc = self
                .mod_ctx
                .enums
                .get(enum_name)
                .and_then(|m| m.get(variant))
                .copied()
                .ok_or_else(|| format!("lower: unknown enum variant {}::{}", enum_name, variant))?;
            return Ok(self.emit_const_int(disc, IrType::I64));
        }
        if is_numeric_literal(pat) && tag_ty.is_float() {
            let value = self.lower_scalar_expr(pat)?;
            return Ok(if self.val_type(value) == tag_ty {
                value
            } else {
                self.emit_cast(value, tag_ty)
            });
        }
        if is_numeric_literal(pat) && tag_ty != IrType::Bool {
            return self.lower_literal_operand(pat, tag_ty);
        }
        let v = self.lower_scalar_expr(pat)?;
        self.coerce(v, tag_ty)
    }

    fn bind_arm_payload(
        &mut self,
        arm: &MatchArm,
        hir_arm: &HirMatchArm,
        scrut_addr: ValueId,
        splits: bool,
    ) -> Result<(), String> {
        let Some((bname, bty)) = self.types.binding(hir_arm) else {
            if splits {
                if let Some((layout, pty)) = self.arm_payload(arm) {
                    if self.mod_ctx.drops.needs_drop(&pty) {
                        let addr = self.enum_payload_addr(scrut_addr, &layout);
                        self.register_temp(Place::Ptr(addr), pty);
                    }
                }
            }
            return Ok(());
        };
        let (layout, _) = self.arm_payload(arm).ok_or_else(|| {
            format!(
                "lower: internal: match arm binds '{}' without a payload",
                bname
            )
        })?;
        let payload = self.enum_payload_addr(scrut_addr, &layout);
        if arm.inout {
            return self.bind_named(
                bname,
                Binding::new(Place::Ptr(payload), bty, Ownership::Inout),
                false,
            );
        }
        let slot = self.alloc_slot_for_type(&bty)?;
        let dst = self.emit_slot_addr(slot);
        match &bty {
            Type::Slice(_) => {
                let p = self.emit_load(payload, 0, MemWidth::I64, IrType::Ptr);
                let l = self.emit_load(payload, 8, MemWidth::I64, IrType::I64);
                self.emit_store(dst, 0, p, MemWidth::I64);
                self.emit_store(dst, 8, l, MemWidth::I64);
            }
            ty if self.mod_ctx.layouts.is_aggregate_type(ty) => {
                let sz = self.mod_ctx.layouts.type_size(ty)?;
                if sz > 0 {
                    self.emit(Inst::MemCopy {
                        dst,
                        src: payload,
                        size: sz,
                    });
                }
            }
            _ => {
                let v = self.load_element(payload, &bty);
                self.emit_store(dst, 0, v, mem_width_of(&bty));
            }
        }
        let droppable = self.mod_ctx.drops.needs_drop(&bty);
        let mut binding = Binding::new(
            Place::Slot(slot),
            bty.clone(),
            if droppable && !splits {
                Ownership::View
            } else {
                Ownership::Copy
            },
        );
        if droppable && splits {
            binding.drop = Some(self.register_owned(
                Place::Slot(slot),
                bty,
                self.exits.index.at(&arm.path),
                &bname,
            )?);
        }
        self.bind_named(bname, binding, false)?;
        Ok(())
    }

    pub(crate) fn enum_layout(&self, name: &str) -> Result<EnumLayout, String> {
        self.mod_ctx
            .layouts
            .enums
            .get(name)
            .cloned()
            .ok_or_else(|| format!("lower: unknown payload enum '{}'", name))
    }

    pub(crate) fn load_enum_tag(&mut self, addr: ValueId) -> ValueId {
        self.emit_load(addr, 0, MemWidth::I64, IrType::I64)
    }

    pub(crate) fn enum_payload_addr(&mut self, addr: ValueId, layout: &EnumLayout) -> ValueId {
        self.add_const_offset(addr, layout.payload_offset)
    }

    fn arm_payload(&self, arm: &MatchArm) -> Option<(EnumLayout, Type)> {
        let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &arm.pattern.as_ref()?.kind
        else {
            return None;
        };
        let layout = self.enum_layout(enum_name).ok()?;
        let ty = layout.variants.get(variant)?.1.clone()?;
        Some((layout, ty))
    }

    /// Drops the fields (in declaration order) or the active payload behind `ptr`.
    fn emit_member_drops(
        &mut self,
        ptr: ValueId,
        ty: &Type,
        skip: Option<i64>,
    ) -> Result<(), String> {
        match ty {
            Type::Struct(name) => {
                let fields = self
                    .mod_ctx
                    .layouts
                    .structs
                    .get(name)
                    .map(|l| l.fields.clone())
                    .ok_or_else(|| format!("lower: unknown struct '{}'", name))?;
                for (_, off, fty) in fields {
                    if self.mod_ctx.drops.needs_drop(&fty) {
                        let addr = self.add_const_offset(ptr, off);
                        self.emit_drop(addr, &fty)?;
                    }
                }
            }
            Type::Enum(name) => {
                let Some(layout) = self.mod_ctx.layouts.enums.get(name).cloned() else {
                    return Ok(());
                };
                let mut payloads: Vec<(i64, Type)> = layout
                    .variants
                    .values()
                    .filter_map(|(disc, p)| p.clone().map(|p| (*disc, p)))
                    .filter(|(disc, p)| Some(*disc) != skip && self.mod_ctx.drops.needs_drop(p))
                    .collect();
                payloads.sort_by_key(|(disc, _)| *disc);
                if payloads.is_empty() {
                    return Ok(());
                }
                let tag = self.load_enum_tag(ptr);
                for (disc, pty) in payloads {
                    let want = self.emit_const_int(disc, IrType::I64);
                    let cond = self.emit_binop(IrBinOp::Eq, tag, want, IrType::Bool);
                    let drop_bb = self.new_block();
                    let next_bb = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond,
                        then_bb: drop_bb,
                        then_args: Vec::new(),
                        else_bb: next_bb,
                        else_args: Vec::new(),
                    });
                    self.switch_to(drop_bb);
                    let addr = self.enum_payload_addr(ptr, &layout);
                    self.emit_drop(addr, &pty)?;
                    self.terminate(Terminator::Jump {
                        target: next_bb,
                        args: Vec::new(),
                    });
                    self.switch_to(next_bb);
                }
            }
            other => {
                return Err(format!(
                    "lower: E_UNSUPPORTED_DROP: cannot drop '{}'",
                    other.display()
                ))
            }
        }
        Ok(())
    }
}

pub(crate) fn check_supported_type(mod_ctx: &ModuleLowerCtx, ty: &Type) -> Result<(), String> {
    match ty {
        Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => {
            if mod_ctx.drops.needs_drop(elem) {
                return Err(format!(
                    "lower: E_UNSUPPORTED_DROP: arrays and slices of droppable '{}' are not supported",
                    elem.display()
                ));
            }
            check_supported_type(mod_ctx, elem)
        }
        _ => Ok(()),
    }
}

pub(crate) fn drop_decl_matches(decl: &DropDecl, ty: &Type) -> bool {
    nominal_name(ty).is_some_and(|name| {
        decl.type_name == name
            || !decl.crate_name.is_empty()
                && !decl.type_name.contains("::")
                && name
                    .strip_prefix(decl.crate_name.as_str())
                    .and_then(|rest| rest.strip_prefix("::"))
                    == Some(decl.type_name.as_str())
    })
}

/// Lowers `drop$<Type>`: the user drop body (if any) followed by member drops.
pub(crate) fn lower_drop_fn<'a>(
    id: FuncId,
    ty: &Type,
    crate_name: &str,
    body: DropBody<'a>,
    plans: &'a ExitPlans,
    glue: &'a BodyTypes<'a>,
    mod_ctx: &'a mut ModuleLowerCtx,
) -> Result<IrFunc, String> {
    let type_name = nominal_name(ty).unwrap_or_default().to_string();
    let size = mod_ctx.layouts.type_size(ty)?;
    let (decl, types) = match body {
        DropBody::Declared(decl, types) => {
            check_projection_positions(mod_ctx, types, &types.body, false)?;
            (Some(decl), types)
        }
        _ => (None, glue),
    };
    let mut ctx = FnLowerCtx::new(mod_ctx, types, Type::Unit, IrRetTy::Unit);
    let ptr = ctx.alloc_val(IrType::Ptr);
    let self_name = decl.map_or_else(|| "self".to_string(), |d| d.self_name.clone());
    ctx.params.push(IrParam::AggPtr {
        name: self_name.clone(),
        ptr,
        size,
    });
    if let Some(decl) = decl {
        ctx.exits = BodyExits::destructor(plans, crate_name, decl)?;
        ctx.may_diverge = decl.effects.iter().any(|e| e == "diverge");
        let epilogue = ctx.new_block();
        ctx.epilogue = Some(epilogue);
        ctx.bind_named(
            self_name,
            Binding::new(Place::Ptr(ptr), ty.clone(), Ownership::Inout),
            true,
        )?;
        ctx.set_exit_source(&decl.span, &types.body)?;
        ctx.lower_block(&types.body)?;
        ctx.emit_exit(0, ctx.exits.index.root(), ExitKind::Fallthrough, decl.span)?;
        ctx.terminate(Terminator::Jump {
            target: epilogue,
            args: Vec::new(),
        });
        ctx.switch_to(epilogue);
        ctx.epilogue = None;
        ctx.vars.clear();
    }
    if let DropBody::Chain(chain) = body {
        ctx.checked_mem_type("mem.take", std::slice::from_ref(ty))?;
        chain.emit(&mut ctx, ptr, size)?;
    } else {
        ctx.emit_member_drops(ptr, ty, None)?;
    }
    ctx.emit_return(None, None);
    ctx.finish(
        id,
        drop_fn_name(&type_name),
        false,
        crate_name.to_string(),
        false,
    )
}
