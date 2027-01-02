use crate::nodes::{flatten_field_access, Expr, ExprKind, MatchArm, Origin, Stmt, StmtKind};
use word_ast::ast::*;
use word_own::ExitKind;

use crate::lower::{is_array_literal, Binding, BorrowOrigin, FnLowerCtx, LoopTarget, Place};
use crate::lower_ext::is_diverging_call;
use word_ir::ir::{Inst, IrBinOp, IrRetTy, IrType, IrUnOp, MemWidth, Terminator, ValueId};
use word_ir::layout::{checked_binop, ir_type_of, is_numeric_literal, mem_width_of};

fn is_legacy_class(ty: IrType) -> bool {
    matches!(
        ty,
        IrType::I64 | IrType::U8 | IrType::Bool | IrType::Ptr | IrType::Unit
    )
}

pub(crate) fn ast_int_type(ty: IrType) -> Option<Type> {
    Some(match ty {
        IrType::I8 => Type::I8,
        IrType::I16 => Type::I16,
        IrType::I32 => Type::I32,
        IrType::I64 | IrType::Ptr => Type::I64,
        IrType::U8 => Type::U8,
        IrType::U16 => Type::U16,
        IrType::U32 => Type::U32,
        IrType::U64 => Type::U64,
        IrType::Usize => Type::Usize,
        _ => return None,
    })
}

fn is_narrow(ty: IrType) -> bool {
    !is_legacy_class(ty) && !ty.is_float() && ty.bits() < 64
}

fn common_operand_type(a: IrType, b: IrType) -> Result<IrType, String> {
    if a == IrType::U8 && b == IrType::U8 {
        return Ok(IrType::U8);
    }
    if is_legacy_class(a) && is_legacy_class(b) {
        return Ok(IrType::I64);
    }
    if a == b {
        return Ok(a);
    }
    if let (Some(x), Some(y)) = (ast_int_type(a), ast_int_type(b)) {
        if x.can_widen_to(&y) {
            return Ok(if is_legacy_class(b) { IrType::I64 } else { b });
        }
        if y.can_widen_to(&x) {
            return Ok(if is_legacy_class(a) { IrType::I64 } else { a });
        }
    }
    Err(format!(
        "lower: E_TYPE_MISMATCH: no common operand type for {:?} and {:?} (use `as`)",
        a, b
    ))
}

fn float_op(op: BinOp) -> Result<IrBinOp, String> {
    Ok(match op {
        BinOp::Add => IrBinOp::FAdd,
        BinOp::Sub => IrBinOp::FSub,
        BinOp::Mul => IrBinOp::FMul,
        BinOp::Div => IrBinOp::FDiv,
        BinOp::Eq => IrBinOp::FEq,
        BinOp::Ne => IrBinOp::FNe,
        BinOp::Lt => IrBinOp::FLt,
        BinOp::Le => IrBinOp::FLe,
        BinOp::Gt => IrBinOp::FGt,
        BinOp::Ge => IrBinOp::FGe,
        _ => {
            return Err(format!(
                "lower: operator '{}' is not defined on floats",
                op.sym()
            ))
        }
    })
}

fn int_op(op: BinOp) -> Result<IrBinOp, String> {
    Ok(match op {
        BinOp::Add => IrBinOp::Add,
        BinOp::Sub => IrBinOp::Sub,
        BinOp::Mul => IrBinOp::Mul,
        BinOp::Div => IrBinOp::Div,
        BinOp::Mod => IrBinOp::Mod,
        BinOp::BitAnd => IrBinOp::BitAnd,
        BinOp::BitOr => IrBinOp::BitOr,
        BinOp::BitXor => IrBinOp::BitXor,
        BinOp::Shl => IrBinOp::Shl,
        BinOp::Shr => IrBinOp::Shr,
        BinOp::Eq => IrBinOp::Eq,
        BinOp::Ne => IrBinOp::Ne,
        BinOp::Lt => IrBinOp::Lt,
        BinOp::Le => IrBinOp::Le,
        BinOp::Gt => IrBinOp::Gt,
        BinOp::Ge => IrBinOp::Ge,
        BinOp::And | BinOp::Or => return Err("lower: internal: short-circuit operator".to_string()),
    })
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Literal {
    Int(i64),
    Float(f64),
}

fn literal_int_op(op: BinOp, a: i64, b: i64) -> Option<i64> {
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor
        | BinOp::Shl
        | BinOp::Shr => checked_binop(op, a, b).ok(),
        _ => None,
    }
}

fn literal_float_op(op: BinOp, a: f64, b: f64) -> Option<f64> {
    let value = match op {
        BinOp::Add => a + b,
        BinOp::Sub => a - b,
        BinOp::Mul => a * b,
        BinOp::Div => a / b,
        _ => return None,
    };
    (!value.is_nan()).then_some(value)
}

fn literal_value(expr: &Expr) -> Option<Literal> {
    match &expr.kind {
        ExprKind::Int(n) => Some(Literal::Int(*n)),
        ExprKind::Float(bits) => Some(Literal::Float(f64::from_bits(*bits))),
        ExprKind::UnOp(UnOp::Neg, x) => match literal_value(x)? {
            Literal::Int(n) => n.checked_neg().map(Literal::Int),
            Literal::Float(f) => Some(Literal::Float(-f)),
        },
        ExprKind::BinOp(op, l, r) => match (literal_value(l)?, literal_value(r)?) {
            (Literal::Int(a), Literal::Int(b)) => literal_int_op(*op, a, b).map(Literal::Int),
            (Literal::Float(a), Literal::Float(b)) => {
                literal_float_op(*op, a, b).map(Literal::Float)
            }
            _ => None,
        },
        _ => None,
    }
}

fn deciding_tail<'a, 'b>(arms: &'a [MatchArm<'b>]) -> Option<&'a Expr<'b>> {
    arms.iter()
        .filter_map(|arm| match &arm.body.last()?.kind {
            StmtKind::Expr(tail) => Some(tail),
            _ => None,
        })
        .find(|tail| !is_numeric_literal(tail) && !is_diverging_call(tail))
}

fn is_opaque(expr: &Expr) -> bool {
    let mut base = expr;
    while let ExprKind::Index(inner, _) = &base.kind {
        base = inner;
    }
    is_array_literal(base)
        || matches!(&expr.kind, ExprKind::Call { callee, .. } if callee.contains('.'))
}

fn ends_in_value_if(body: &[Stmt]) -> bool {
    matches!(
        body.last().map(|s| &s.kind),
        Some(StmtKind::If { else_body, .. }) if !else_body.is_empty()
    )
}

impl<'a> FnLowerCtx<'a> {
    pub(crate) fn emit_cast(&mut self, val: ValueId, to: IrType) -> ValueId {
        let from = self.val_type(val);
        let dst = self.alloc_val(to);
        self.emit(Inst::Cast { dst, val, from, to });
        dst
    }

    pub(crate) fn emit_const_float(&mut self, bits: u64, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::ConstFloat { dst, bits, ty });
        dst
    }

    pub(crate) fn coerce(&mut self, val: ValueId, to: IrType) -> Result<ValueId, String> {
        let from = self.val_type(val);
        if from == to || to == IrType::Unit {
            return Ok(val);
        }
        self.reject_unit(val)?;
        if to == IrType::Ptr {
            return Ok(val);
        }
        if from.is_float() != to.is_float() {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: implicit conversion from {:?} to {:?}",
                from, to
            ));
        }
        Ok(match to {
            IrType::Bool => self.ensure_bool(val)?,
            IrType::U8 => self.emit_mask_u8(val),
            IrType::I64 if is_legacy_class(from) => val,
            _ => self.emit_cast(val, to),
        })
    }

    pub(crate) fn coerce_to_i64(&mut self, val: ValueId) -> Result<ValueId, String> {
        let from = self.val_type(val);
        self.reject_unit(val)?;
        if from.is_float() {
            return Err("lower: E_TYPE_MISMATCH: expected an integer, found a float".to_string());
        }
        if is_legacy_class(from) {
            Ok(val)
        } else {
            Ok(self.emit_cast(val, IrType::I64))
        }
    }

    pub(crate) fn lower_i64(&mut self, expr: &Expr) -> Result<ValueId, String> {
        let v = self.lower_scalar_expr(expr)?;
        self.coerce_to_i64(v)
    }

    pub(crate) fn lower_coerced(&mut self, expr: &Expr, ty: &Type) -> Result<ValueId, String> {
        self.lower_as(expr, ir_type_of(ty))
    }

    fn lower_as(&mut self, expr: &Expr, want: IrType) -> Result<ValueId, String> {
        if matches!(expr.kind, ExprKind::U64(_)) && !want.is_unsigned64() {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: literal {} does not fit {:?}",
                expr.to_source(),
                want
            ));
        }
        let v = match literal_value(expr) {
            Some(value) => self.emit_literal(value, want)?,
            None => self.lower_scalar_expr(expr)?,
        };
        self.coerce(v, want)
    }

    pub(crate) fn lower_literal_operand(
        &mut self,
        expr: &Expr,
        other: IrType,
    ) -> Result<ValueId, String> {
        if other == IrType::U8 && matches!(literal_value(expr), Some(Literal::Int(0..=255))) {
            self.lower_as(expr, other)
        } else if is_legacy_class(other) {
            self.lower_scalar_expr(expr)
        } else {
            self.lower_as(expr, other)
        }
    }

    pub(crate) fn lower_scalar_expr(&mut self, expr: &Expr) -> Result<ValueId, String> {
        if let Some(ty) = self.aggregate_type_of(expr) {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: '{}' is `{}`, which has no scalar value",
                expr.to_source(),
                ty.display()
            ));
        }
        self.lower_value(expr)
    }

    fn emit_literal(&mut self, value: Literal, want: IrType) -> Result<ValueId, String> {
        let n = match value {
            Literal::Float(f) if want == IrType::F32 => {
                return Ok(self.emit_const_float((f as f32).to_bits() as u64, IrType::F32));
            }
            Literal::Float(f) => return Ok(self.emit_const_float(f.to_bits(), IrType::F64)),
            Literal::Int(n) => n,
        };
        if is_legacy_class(want) || want.is_float() {
            return Ok(self.emit_const_int(n, IrType::I64));
        }
        let in_range = ast_int_type(want)
            .and_then(|a| a.int_bounds())
            .is_some_and(|(lo, hi)| (lo..=hi).contains(&(n as i128)));
        if !in_range {
            return Err(format!("lower: literal {} does not fit {:?}", n, want));
        }
        Ok(self.emit_const_int(n, want))
    }

    pub(crate) fn aggregate_type_of(&self, expr: &Expr) -> Option<Type> {
        let ty = match &expr.kind {
            ExprKind::ArrayLit(_)
            | ExprKind::ArrayRepeat(_, _)
            | ExprKind::ArrayRepeatConst(_, _) => Type::Array(Box::new(Type::Infer), 0),
            ExprKind::Var(_)
            | ExprKind::Str(_)
            | ExprKind::StructLit { .. }
            | ExprKind::EnumVariant { .. }
            | ExprKind::Call { .. }
            | ExprKind::FieldAccess(_, _)
            | ExprKind::Index(_, _) => self.ty_of(expr)?,
            _ => return None,
        };
        let aggregate = match &ty {
            Type::Slice(_) | Type::Array(_, _) => true,
            Type::Struct(name) => {
                self.mod_ctx.layouts.structs.contains_key(name)
                    || self.mod_ctx.layouts.is_payload_enum(name)
            }
            other => self.mod_ctx.layouts.is_aggregate_type(other),
        };
        aggregate.then_some(ty)
    }

    fn payload_enum_of(&self, expr: &Expr) -> Option<String> {
        match self.aggregate_type_of(expr)? {
            Type::Enum(name) | Type::Struct(name)
                if self.mod_ctx.layouts.is_payload_enum(&name) =>
            {
                Some(name)
            }
            _ => None,
        }
    }

    fn is_unit_only_enum(&self, ty: &Type) -> bool {
        matches!(
            ty,
            Type::Enum(name) | Type::Struct(name)
                if self.mod_ctx.enums.contains_key(name)
                    && !self.mod_ctx.layouts.is_payload_enum(name)
                    && !self.mod_ctx.layouts.structs.contains_key(name)
        )
    }

    fn lower_enum_operand(&mut self, expr: &Expr, ty: &Type) -> Result<(ValueId, bool), String> {
        let size = self.mod_ctx.layouts.type_size(ty)?;
        let borrowed = match self.lower_place(expr)? {
            Some((addr, _)) => Some(addr),
            None if matches!(&expr.kind, ExprKind::Call { callee, .. } if callee == "slice.get") => {
                Some(self.lower_agg_addr(expr)?)
            }
            None => None,
        };
        let Some(src) = borrowed else {
            let addr = self.lower_agg_addr(expr)?;
            return Ok((addr, self.mod_ctx.drops.needs_drop(ty)));
        };
        let slot = self.alloc_slot_for_type(ty)?;
        let dst = self.emit_slot_addr(slot);
        self.emit(Inst::MemCopy { dst, src, size });
        Ok((dst, false))
    }

    fn lower_enum_compare(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<Option<ValueId>, String> {
        let (left, right) = (self.payload_enum_of(lhs), self.payload_enum_of(rhs));
        let Some(name) = left.as_ref().or(right.as_ref()).cloned() else {
            return Ok(None);
        };
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: '{}' is not defined on enum '{}', which carries payloads",
                op.sym(),
                name
            ));
        }
        let constructor = |e: &Expr| matches!(e.kind, ExprKind::EnumVariant { .. });
        let pattern_on_right = constructor(rhs);
        let (value, pattern) = if pattern_on_right {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } = &pattern.kind
        else {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: cannot compare two values of enum '{}'; use `match`",
                name
            ));
        };
        if left.as_ref() != Some(enum_name) || right.as_ref() != Some(enum_name) {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: both sides of '{}' must be enum '{}'",
                op.sym(),
                enum_name
            ));
        }
        let layout = self.enum_layout(enum_name)?;
        let (disc, payload_ty) = layout
            .variants
            .get(variant)
            .cloned()
            .ok_or_else(|| format!("lower: unknown enum variant {}::{}", enum_name, variant))?;
        let field = match (payload.as_deref(), payload_ty) {
            (None, None) => None,
            (Some(arg), Some(ty)) => {
                let comparable = matches!(ty, Type::Bool | Type::Unit)
                    || ty.is_numeric() && !ir_type_of(&ty).is_float();
                if !comparable && !self.is_unit_only_enum(&ty) {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: cannot compare the `{}` payload of {}::{}; use `match`",
                        ty.display(),
                        enum_name,
                        variant
                    ));
                }
                Some((arg, ty))
            }
            _ => {
                return Err(format!(
                    "lower: E_TYPE_MISMATCH: wrong payload for {}::{} in comparison",
                    enum_name, variant
                ))
            }
        };
        let ty = Type::Enum(enum_name.clone());
        let ((addr, temporary), field) = if pattern_on_right {
            let operand = self.lower_enum_operand(value, &ty)?;
            let field = match field {
                Some((arg, fty)) => Some((self.lower_coerced(arg, &fty)?, fty)),
                None => None,
            };
            (operand, field)
        } else {
            let field = match field {
                Some((arg, fty)) => Some((self.lower_coerced(arg, &fty)?, fty)),
                None => None,
            };
            (self.lower_enum_operand(value, &ty)?, field)
        };
        let tag = self.load_enum_tag(addr);
        let want = self.emit_const_int(disc, IrType::I64);
        let mut equal = self.emit_binop(IrBinOp::Eq, tag, want, IrType::Bool);
        if let Some((expected, fty)) = field.filter(|(_, t)| *t != Type::Unit) {
            let payload_bb = self.new_block();
            let (merge_bb, params) = self.new_block_with_params(&[IrType::Bool]);
            let mismatch = self.emit_const_int(0, IrType::Bool);
            self.terminate(Terminator::Branch {
                cond: equal,
                then_bb: payload_bb,
                then_args: Vec::new(),
                else_bb: merge_bb,
                else_args: vec![mismatch],
            });
            self.switch_to(payload_bb);
            let field_addr = self.enum_payload_addr(addr, &layout);
            let actual = self.load_element(field_addr, &fty);
            let same = self.emit_binop(IrBinOp::Eq, actual, expected, IrType::Bool);
            self.terminate(Terminator::Jump {
                target: merge_bb,
                args: vec![same],
            });
            self.switch_to(merge_bb);
            equal = params[0];
        }
        if temporary {
            self.emit_drop(addr, &ty)?;
        }
        Ok(Some(if op == BinOp::Ne {
            self.emit_unop(IrUnOp::Not, equal, IrType::Bool)
        } else {
            equal
        }))
    }

    pub(crate) fn lower_value(&mut self, expr: &Expr) -> Result<ValueId, String> {
        if let Some(value) = literal_value(expr) {
            return self.emit_literal(value, IrType::I64);
        }
        let value = match &expr.kind {
            ExprKind::Int(n) => Ok(self.emit_const_int(*n, IrType::I64)),
            ExprKind::U64(n) => Ok(self.emit_const_int(*n as i64, IrType::U64)),
            ExprKind::Quantifier => {
                Err("lower: E_PROOF_ESCAPE: quantifier used as a runtime value".to_string())
            }
            ExprKind::Proof => {
                Err("lower: refinement expression used as a runtime value".to_string())
            }
            ExprKind::Float(bits) => Ok(self.emit_const_float(*bits, IrType::F64)),
            ExprKind::Cast(inner, ty) => self.lower_cast(inner, ty),
            ExprKind::Bool(b) => Ok(self.emit_const_int(if *b { 1 } else { 0 }, IrType::Bool)),
            ExprKind::Unit => Ok(self.emit_const_int(0, IrType::Unit)),
            ExprKind::NewResource { .. } => Ok(self.emit_const_int(0, IrType::I64)),
            ExprKind::Str(s) => Ok(self.emit_str_ptr(s)),
            ExprKind::Var(name) => self.lower_var(name),
            ExprKind::EnumVariant {
                enum_name, variant, ..
            } => {
                if self.mod_ctx.layouts.is_payload_enum(enum_name) {
                    self.lower_agg_addr(expr)
                } else {
                    let disc = self
                        .mod_ctx
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .copied()
                        .ok_or_else(|| {
                            format!("lower: unknown enum variant {}::{}", enum_name, variant)
                        })?;
                    Ok(self.emit_const_int(disc, IrType::I64))
                }
            }
            ExprKind::UnOp(UnOp::Neg, inner) => {
                let v = self.lower_scalar_expr(inner)?;
                self.reject_unit(v)?;
                let ty = self.val_type(v);
                if ty.is_float() {
                    Ok(self.emit_unop(IrUnOp::FNeg, v, ty))
                } else {
                    let res = if is_legacy_class(ty) && ty != IrType::U8 {
                        IrType::I64
                    } else {
                        ty
                    };
                    self.guard_negation(expr, v, res)?;
                    Ok(self.emit_unop(IrUnOp::Neg, v, res))
                }
            }
            ExprKind::UnOp(UnOp::Not, inner) => {
                let v = self.lower_scalar_expr(inner)?;
                let bv = self.ensure_bool(v)?;
                Ok(self.emit_unop(IrUnOp::Not, bv, IrType::Bool))
            }
            ExprKind::BinOp(op @ (BinOp::And | BinOp::Or), lhs, rhs) => {
                self.lower_short_circuit(*op == BinOp::Or, lhs, rhs)
            }
            ExprKind::BinOp(op, lhs, rhs) => self.lower_binop(expr, *op, lhs, rhs),
            ExprKind::FieldAccess(_, _) => self.lower_field_read(expr),
            ExprKind::Index(arr, idx) => self.lower_index_read(arr, idx),
            ExprKind::StructLit { .. } | ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {
                self.lower_agg_addr(expr)
            }
            ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                "lower: unresolved ArrayRepeatConst length constant '{}'",
                name
            )),
            ExprKind::Call { callee, args, .. } => self.lower_call_expr(expr, callee, args),
            ExprKind::Closure | ExprKind::Try | ExprKind::Unsupported => Err(format!(
                "lower: unresolved surface expression at line {}:{}",
                expr.span.line, expr.span.col
            )),
        }?;
        self.guard_narrowing(expr, value)?;
        Ok(value)
    }

    fn lower_var(&mut self, name: &str) -> Result<ValueId, String> {
        if let Some(binding) = self.vars.get(name).cloned() {
            let addr = self.place_addr(binding.place);
            let ty = binding.ty;
            return Ok(if matches!(ty, Type::Slice(_)) {
                self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr)
            } else if self.mod_ctx.layouts.is_aggregate_type(&ty) {
                addr
            } else {
                self.emit_load(addr, 0, mem_width_of(&ty), ir_type_of(&ty))
            });
        }
        if let Some(&b) = self.mod_ctx.consts.bools.get(name) {
            return Ok(self.emit_const_int(if b { 1 } else { 0 }, IrType::Bool));
        }
        let declared = self.mod_ctx.consts.types.get(name).cloned();
        if let Some(&bits) = self.mod_ctx.consts.floats.get(name) {
            let ty = declared.as_ref().map_or(IrType::F64, ir_type_of);
            return Ok(self.emit_const_float(bits, ty));
        }
        if let Some(&v) = self.mod_ctx.consts.ints.get(name) {
            let ty = declared.as_ref().map_or(IrType::I64, ir_type_of);
            return Ok(self.emit_const_int(v, ty));
        }
        if let Some(s) = self.mod_ctx.consts.get_str(name).map(|s| s.to_string()) {
            return Ok(self.emit_str_ptr(&s));
        }
        Err(format!("lower: unknown variable '{}'", name))
    }

    fn lower_cast(&mut self, inner: &Expr, ty: &Type) -> Result<ValueId, String> {
        if !(ty.is_numeric() || *ty == Type::Bool) {
            return Err(format!("lower: unsupported cast to {}", ty.display()));
        }
        let v = self.lower_scalar_expr(inner)?;
        self.reject_unit(v)?;
        let from = self.val_type(v);
        let to = ir_type_of(ty);
        if from == to {
            return Ok(v);
        }
        if to == IrType::Bool || matches!(from, IrType::Ptr | IrType::Unit) && to.is_float() {
            return Err(format!(
                "lower: unsupported cast from {:?} to {:?}",
                from, to
            ));
        }
        Ok(self.emit_cast(v, to))
    }

    fn lower_short_circuit(
        &mut self,
        is_or: bool,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<ValueId, String> {
        let lv = self.lower_scalar_expr(lhs)?;
        let lb = self.ensure_bool(lv)?;
        let rhs_bb = self.new_block();
        let (merge_bb, params) = self.new_block_with_params(&[IrType::Bool]);
        let short_v = self.emit_const_int(if is_or { 1 } else { 0 }, IrType::Bool);
        let (then_bb, then_args, else_bb, else_args) = if is_or {
            (merge_bb, vec![short_v], rhs_bb, Vec::new())
        } else {
            (rhs_bb, Vec::new(), merge_bb, vec![short_v])
        };
        self.terminate(Terminator::Branch {
            cond: lb,
            then_bb,
            then_args,
            else_bb,
            else_args,
        });

        self.switch_to(rhs_bb);
        let rv = self.lower_scalar_expr(rhs)?;
        let rb = self.ensure_bool(rv)?;
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: vec![rb],
        });

        self.switch_to(merge_bb);
        Ok(params[0])
    }

    fn lower_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        shift: bool,
    ) -> Result<(ValueId, ValueId), String> {
        let mixed = !shift && is_numeric_literal(lhs) != is_numeric_literal(rhs);
        if mixed && is_numeric_literal(lhs) {
            let rv = self.lower_scalar_expr(rhs)?;
            let lv = self.lower_literal_operand(lhs, self.val_type(rv))?;
            return Ok((lv, rv));
        }
        let lv = self.lower_scalar_expr(lhs)?;
        let rv = if mixed {
            self.lower_literal_operand(rhs, self.val_type(lv))?
        } else {
            self.lower_scalar_expr(rhs)?
        };
        Ok((lv, rv))
    }

    fn equality_fields(
        &self,
        ty: &Type,
        offset: i32,
        fields: &mut Vec<(i32, Type)>,
    ) -> Result<(), String> {
        if ty.is_numeric() || *ty == Type::Bool || self.is_unit_only_enum(ty) {
            fields.push((offset, ty.clone()));
            return Ok(());
        }
        let unsupported = || format!("lower: E_TYPE_MISMATCH: cannot compare '{}'", ty.display());
        let Type::Struct(name) = ty else {
            return Err(unsupported());
        };
        if self.mod_ctx.drops.is_move_only(ty)
            || self.types.struct_decl(name).is_none_or(|s| s.is_opaque)
        {
            return Err(unsupported());
        }
        let layout = self
            .mod_ctx
            .layouts
            .structs
            .get(name)
            .ok_or_else(unsupported)?;
        for (_, off, field) in &layout.fields {
            self.equality_fields(
                field,
                offset.checked_add(*off).ok_or_else(unsupported)?,
                fields,
            )?;
        }
        Ok(())
    }

    fn lower_struct_equality(
        &mut self,
        op: BinOp,
        ty: &Type,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<ValueId, String> {
        if self.ty_of(rhs).as_ref() != Some(ty) {
            return Err("lower: E_TYPE_MISMATCH: incompatible struct operands".into());
        }
        let mut fields = Vec::new();
        self.equality_fields(ty, 0, &mut fields)?;
        let left = self.lower_agg_addr(lhs)?;
        let values: Vec<_> = fields
            .iter()
            .map(|(off, field)| self.emit_load(left, *off, mem_width_of(field), ir_type_of(field)))
            .collect();
        let right = self.lower_agg_addr(rhs)?;
        let mut equal = None;
        for ((off, field), a) in fields.into_iter().zip(values) {
            let b = self.emit_load(right, off, mem_width_of(&field), ir_type_of(&field));
            let cmp = if field.is_float() {
                IrBinOp::FEq
            } else {
                IrBinOp::Eq
            };
            let same = self.emit_binop(cmp, a, b, IrType::Bool);
            equal = Some(match equal {
                Some(acc) => self.emit_binop(IrBinOp::BitAnd, acc, same, IrType::Bool),
                None => same,
            });
        }
        let equal = equal.unwrap_or_else(|| self.emit_const_int(1, IrType::Bool));
        Ok(if op == BinOp::Ne {
            self.emit_unop(IrUnOp::Not, equal, IrType::Bool)
        } else {
            equal
        })
    }

    fn lower_binop(
        &mut self,
        expr: &Expr,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<ValueId, String> {
        let compare = matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        );
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        if compare {
            if let Some(result) = self.lower_enum_compare(op, lhs, rhs)? {
                return Ok(result);
            }
            if let Some(ty @ Type::Struct(_)) = self.aggregate_type_of(lhs) {
                if !matches!(op, BinOp::Eq | BinOp::Ne) {
                    return Err("lower: E_TYPE_MISMATCH: structs have no ordering".into());
                }
                return self.lower_struct_equality(op, &ty, lhs, rhs);
            }
        }
        let (mut lv, mut rv) = self.lower_operands(lhs, rhs, shift)?;
        self.reject_unit(lv)?;
        self.reject_unit(rv)?;
        let (a, b) = (self.val_type(lv), self.val_type(rv));
        let operand = if shift {
            if a.is_float() || b.is_float() {
                return Err("lower: shifts are not defined on floats".to_string());
            }
            if is_legacy_class(a) && a != IrType::U8 {
                IrType::I64
            } else {
                a
            }
        } else {
            common_operand_type(a, b)?
        };
        if !shift && !(is_legacy_class(a) && is_legacy_class(b)) {
            lv = self.coerce(lv, operand)?;
            rv = self.coerce(rv, operand)?;
        }
        let ir_op = if operand.is_float() {
            float_op(op)?
        } else {
            int_op(op)?
        };
        let res_ty = if compare { IrType::Bool } else { operand };
        if let Some(guard) = self.checked_site(expr, word_hir::RuntimeCheck::Arithmetic) {
            if !shift {
                return self.checked_op(&guard, ir_op, lv, rv, operand);
            }
            let amount = self.coerce_to_i64(rv)?;
            let width = self.emit_const_int(i64::from(operand.bits()), IrType::I64);
            self.guard_index_value(&guard, amount, width);
        }
        let out = self.emit_binop(ir_op, lv, rv, res_ty);
        let renormalise = is_narrow(operand) && op == BinOp::Shl;
        Ok(if operand == IrType::U8 && op == BinOp::Shl {
            self.emit_mask_u8(out)
        } else if renormalise {
            self.emit_cast(out, operand)
        } else {
            out
        })
    }

    pub(crate) fn lower_math_builtin(
        &mut self,
        callee: &str,
        args: &[Expr],
    ) -> Result<ValueId, String> {
        let (lv, rv) = self.lower_operands(&args[0], &args[1], false)?;
        self.reject_unit(lv)?;
        self.reject_unit(rv)?;
        let (a, b) = (self.val_type(lv), self.val_type(rv));
        let ty = common_operand_type(a, b)?;
        if ty.is_float() {
            return Err(format!("lower: '{}' is not defined on floats", callee));
        }
        let (lv, rv) = if ty == IrType::I64 && is_legacy_class(a) && is_legacy_class(b) {
            (lv, rv)
        } else {
            (self.coerce(lv, ty)?, self.coerce(rv, ty)?)
        };
        let op = match callee {
            "min" => IrBinOp::Min,
            "max" => IrBinOp::Max,
            "sat_sub" => IrBinOp::SatSub,
            "wrapping_add" => IrBinOp::WrappingAdd,
            "wrapping_sub" => IrBinOp::WrappingSub,
            _ => IrBinOp::WrappingMul,
        };
        if op == IrBinOp::SatSub && ty.is_unsigned64() {
            let hi = self.emit_binop(IrBinOp::Max, lv, rv, ty);
            return Ok(self.emit_binop(IrBinOp::Sub, hi, rv, ty));
        }
        let out = self.emit_binop(op, lv, rv, ty);
        let wraps = !matches!(op, IrBinOp::Min | IrBinOp::Max | IrBinOp::SatSub);
        Ok(if wraps && ty == IrType::U8 {
            self.emit_mask_u8(out)
        } else if wraps && is_narrow(ty) {
            self.emit_cast(out, ty)
        } else {
            out
        })
    }

    pub(crate) fn reject_droppable_temp(&self, base: &Expr, ty: &Type) -> Result<(), String> {
        let is_place = matches!(
            base.kind,
            ExprKind::Var(_) | ExprKind::FieldAccess(_, _) | ExprKind::Index(_, _)
        ) || self.is_projection_expr(base);
        if !is_place && self.mod_ctx.drops.needs_drop(ty) {
            return Err(format!(
                "lower: E_DROP_TEMP: bind the temporary '{}' before borrowing from it",
                ty.display()
            ));
        }
        Ok(())
    }

    fn lower_field_read(&mut self, expr: &Expr) -> Result<ValueId, String> {
        if let ExprKind::FieldAccess(base, field) = &expr.kind {
            if field == "len" {
                if let Some(ty @ Type::Array(_, n)) = self.ty_of(base) {
                    self.reject_droppable_temp(base, &ty)?;
                    self.lower_agg_addr(base)?;
                    return Ok(self.emit_const_int(n as i64, IrType::I64));
                }
            }
        }
        let (root, fields) = flatten_field_access(expr);
        let root_ty = self.require_type(root, "lower: cannot infer base type of field access")?;
        let (total_off, final_ty) = self
            .mod_ctx
            .layouts
            .resolve_field_chain(&root_ty, &fields)?;
        if matches!(root_ty, Type::Slice(_)) {
            let (ptr, len) = self.lower_slice_expr(root)?;
            return Ok(if total_off == 8 { len } else { ptr });
        }
        self.reject_droppable_temp(root, &root_ty)?;
        let root_addr = self.lower_agg_addr(root)?;
        Ok(if matches!(final_ty, Type::Slice(_)) {
            self.emit_load(root_addr, total_off, MemWidth::I64, IrType::Ptr)
        } else if self.mod_ctx.layouts.is_aggregate_type(&final_ty) {
            self.add_const_offset(root_addr, total_off)
        } else {
            self.emit_load(
                root_addr,
                total_off,
                mem_width_of(&final_ty),
                ir_type_of(&final_ty),
            )
        })
    }

    fn lower_index_read(&mut self, arr: &Expr, idx: &Expr) -> Result<ValueId, String> {
        let arr_ty = self.require_type(arr, "lower: cannot infer the type of an indexed value")?;
        let elem_ty = self.element_type(&arr_ty)?;
        self.reject_droppable_temp(arr, &arr_ty)?;
        let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
        let elem_addr = self.index_address(arr, &arr_ty, idx, esize)?;
        Ok(self.load_element(elem_addr, &elem_ty))
    }

    pub(crate) fn load_element(&mut self, addr: ValueId, elem: &Type) -> ValueId {
        if matches!(elem, Type::Slice(_)) {
            self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr)
        } else if self.mod_ctx.layouts.is_aggregate_type(elem) {
            addr
        } else {
            self.emit_load(addr, 0, mem_width_of(elem), ir_type_of(elem))
        }
    }

    pub(crate) fn lower_stmts(&mut self, mut stmts: &[Stmt]) -> Result<(), String> {
        while let Some((stmt, rest)) = stmts.split_first() {
            if self.cur_terminated {
                break;
            }
            self.lower_stmt(stmt)?;
            stmts = match &stmt.kind {
                StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. }
                    if !self.cur_terminated =>
                {
                    self.lower_unpack(name, rest)?
                }
                _ => rest,
            };
        }
        Ok(())
    }

    pub(crate) fn lower_unpack<'s, 'n>(
        &mut self,
        temp: &str,
        rest: &'s [Stmt<'n>],
    ) -> Result<&'s [Stmt<'n>], String> {
        let Some(arity) = unpack_arity(temp) else {
            return Ok(rest);
        };
        let malformed = || format!("lower: E_PARTIAL_MOVE: incomplete tuple unpack '{temp}'");
        let tuple = self.binding(temp, "unpack")?;
        let mismatch = || {
            format!(
                "lower: E_TYPE_MISMATCH: expected a tuple of {arity} elements, found '{}'",
                tuple.ty.display()
            )
        };
        let Type::Struct(name) = &tuple.ty else {
            return Err(mismatch());
        };
        let decl = self.types.struct_decl(name).ok_or_else(mismatch)?;
        let origin = decl.mono_origin.as_deref().unwrap_or(name);
        if origin.rsplit("::").next().and_then(tuple_arity) != Some(arity)
            || decl.fields.len() != arity
            || self.mod_ctx.drops.decl(name).is_some()
        {
            return Err(mismatch());
        }
        let (projections, tail) = rest.split_at_checked(arity).ok_or_else(malformed)?;
        let base = self.place_addr(tuple.place);
        for (index, stmt) in projections.iter().enumerate() {
            let StmtKind::Let {
                name: local,
                value,
                ownership,
                ..
            } = &stmt.kind
            else {
                return Err(malformed());
            };
            let ExprKind::FieldAccess(root, field) = &value.kind else {
                return Err(malformed());
            };
            if !matches!(&root.kind, ExprKind::Var(n) if n == temp) || *field != index.to_string() {
                return Err(malformed());
            }
            let (offset, ty) = self
                .mod_ctx
                .layouts
                .resolve_field_chain(&tuple.ty, std::slice::from_ref(field))?;
            if *ownership != Ownership::Copy && (!tuple.borrowed() || *ownership != tuple.ownership)
            {
                return Err(malformed());
            }
            if *ownership != Ownership::Copy || !self.mod_ctx.drops.needs_drop(&ty) {
                self.lower_stmt(stmt)?;
                continue;
            }
            if self.types.local_ty(stmt).as_ref() != Some(&ty) {
                return Err(mismatch());
            }
            let place = Place::Ptr(self.add_const_offset(base, offset));
            let mut binding = Binding::new(place, ty.clone(), tuple.ownership);
            if !tuple.borrowed() {
                binding.drop =
                    Some(self.register_owned(place, ty, self.exits.index.at(&stmt.path), local)?);
            }
            self.bind_named(local.clone(), binding, false)?;
        }
        self.set_drop_flag(&tuple, false);
        self.vars.remove(temp);
        Ok(tail)
    }

    pub(crate) fn lower_block(&mut self, stmts: &[Stmt]) -> Result<(), String> {
        self.push_scope();
        self.lower_stmts(stmts)?;
        self.end_block(stmts)
    }

    fn lower_let(
        &mut self,
        stmt: &Stmt,
        name: &str,
        ownership: Ownership,
        ty: &Type,
        value: &Expr,
    ) -> Result<(), String> {
        let inferred = match self.types.local_ty(stmt) {
            Some(local) => Some(local),
            None if *ty != Type::Infer => Some(ty.clone()),
            None if is_array_literal(value) => {
                Some(self.require_type(value, "lower: cannot infer the type of an array literal")?)
            }
            None => None,
        };
        if matches!(ownership, Ownership::View | Ownership::Inout) {
            let slice_pair = matches!(inferred, Some(Type::Slice(_)))
                && self.types.callee(value).is_some_and(|f| {
                    f.ret_ownership == Ownership::Copy
                        && matches!(f.ret_ty, Type::Slice(_))
                        && f.params.iter().any(|p| p.ownership == Ownership::Inout)
                });
            if ownership == Ownership::Inout && !slice_pair && !self.mutable_place(value) {
                return Err(format!(
                    "lower: E_VIEW_MUTATE: inout binding '{name}' requires a mutable place"
                ));
            }
            if let Some((addr, actual)) = self.lower_place(value)? {
                if inferred.as_ref().is_some_and(|t| t != &actual) {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: incompatible borrow of '{}' for '{name}'",
                        actual.display()
                    ));
                }
                let mut binding = Binding::new(Place::Ptr(addr), actual, ownership);
                let (root, _) = flatten_field_access(value);
                if !matches!(root.kind, ExprKind::Index(..)) && self.is_param_rooted(root) {
                    binding.origin = BorrowOrigin::Reborrow;
                }
                return self.bind_named(name.to_string(), binding, false);
            }
            if ownership == Ownership::Inout && !slice_pair
                || inferred
                    .as_ref()
                    .is_some_and(|t| self.mod_ctx.drops.needs_drop(t))
            {
                return Err(format!(
                    "lower: E_DROP_TEMP: cannot borrow temporary for '{name}'"
                ));
            }
        }
        let needs_value = *ty == Type::Infer && inferred.as_ref().is_none_or(Type::is_numeric);
        if needs_value {
            let v = self.lower_scalar_expr(value)?;
            let Some(eff_ty) = inferred else {
                return Err(format!(
                    "lower: cannot infer the type of 'let {}'; annotate it",
                    name
                ));
            };
            self.check_hir_agreement(name, v, &eff_ty)?;
            let eff_ty = match (eff_ty, self.val_type(v)) {
                (Type::I64, IrType::U8) => Type::U8,
                (ty, _) => ty,
            };
            let slot = self.alloc_slot(8, 8);
            let addr = self.emit_slot_addr(slot);
            self.emit_store(addr, 0, v, mem_width_of(&eff_ty));
            self.bind_named(
                name.to_string(),
                Binding::new(Place::Slot(slot), eff_ty, ownership),
                false,
            )?;
            return Ok(());
        }
        let eff_ty = inferred.ok_or_else(|| format!("lower: cannot infer type of '{}'", name))?;
        let droppable = self.mod_ctx.drops.needs_drop(&eff_ty);
        let slot = self.alloc_slot_for_type(&eff_ty)?;
        let addr = self.emit_slot_addr(slot);
        let take = match &value.kind {
            ExprKind::Var(source) if ownership == Ownership::Own => self
                .vars
                .get(source)
                .filter(|b| b.ty == eff_ty)
                .and_then(|b| Some((b.place, b.inout_live?))),
            _ => None,
        };
        if let Some((place, flag)) = take {
            let src = self.place_addr(place);
            let size = self.mod_ctx.layouts.type_size(&eff_ty)?;
            self.emit(Inst::MemCopy {
                dst: addr,
                src,
                size,
            });
            self.store_flag(flag, false);
        } else {
            self.lower_init_at_addr(addr, &eff_ty, value)?;
        }
        let mut binding = Binding::new(Place::Slot(slot), eff_ty.clone(), ownership);
        if droppable {
            binding.drop = Some(self.register_owned(
                Place::Slot(slot),
                eff_ty,
                self.exits.index.at(&stmt.path),
                name,
            )?);
        }
        self.bind_named(name.to_string(), binding, false)?;
        Ok(())
    }

    fn binding(&self, name: &str, what: &str) -> Result<Binding, String> {
        self.vars
            .get(name)
            .cloned()
            .ok_or_else(|| format!("lower: unknown {} target '{}'", what, name))
    }

    fn writable_binding(&self, name: &str, what: &str) -> Result<Binding, String> {
        let binding = self.binding(name, what)?;
        if binding.ownership == Ownership::View {
            return Err(format!(
                "lower: E_VIEW_MUTATE: cannot assign through view '{name}'"
            ));
        }
        Ok(binding)
    }

    fn lower_assign(&mut self, name: &str, value: &Expr) -> Result<(), String> {
        let binding = self.writable_binding(name, "assign")?;
        let var_ty = binding.ty.clone();
        if matches!(var_ty, Type::Slice(_)) {
            let (ptr, len) = self.lower_slice_expr(value)?;
            let addr = self.place_addr(binding.place);
            self.emit_store(addr, 0, ptr, MemWidth::I64);
            self.emit_store(addr, 8, len, MemWidth::I64);
        } else if self.mod_ctx.drops.needs_drop(&var_ty) {
            let size = self.mod_ctx.layouts.type_size(&var_ty)?;
            let tmp = self.alloc_slot(size, 8);
            let tmp_addr = self.emit_slot_addr(tmp);
            self.lower_init_at_addr(tmp_addr, &var_ty, value)?;
            self.drop_old_value(&binding)?;
            let dst = self.place_addr(binding.place);
            self.emit(Inst::MemCopy {
                dst,
                src: tmp_addr,
                size,
            });
            self.set_drop_flag(&binding, true);
        } else if self.mod_ctx.layouts.is_aggregate_type(&var_ty) {
            let sz = self.mod_ctx.layouts.type_size(&var_ty)?;
            let tmp_slot = self.alloc_slot_for_type(&var_ty)?;
            let tmp_addr = self.emit_slot_addr(tmp_slot);
            self.lower_init_at_addr(tmp_addr, &var_ty, value)?;
            let dst_addr = self.place_addr(binding.place);
            if sz > 0 {
                self.emit(Inst::MemCopy {
                    dst: dst_addr,
                    src: tmp_addr,
                    size: sz,
                });
            }
        } else {
            let val = self.lower_coerced(value, &var_ty)?;
            let addr = self.place_addr(binding.place);
            self.emit_store(addr, 0, val, mem_width_of(&var_ty));
        }
        Ok(())
    }

    fn lower_field_assign(
        &mut self,
        target: &str,
        fields: &[String],
        value: &Expr,
    ) -> Result<(), String> {
        let binding = self.writable_binding(target, "field-assign")?;
        let base_addr = self.place_addr(binding.place);
        self.store_projected(base_addr, &binding.ty, fields, value, binding.drop)
    }

    fn store_projected(
        &mut self,
        base_addr: ValueId,
        base_ty: &Type,
        fields: &[String],
        value: &Expr,
        owner: Option<usize>,
    ) -> Result<(), String> {
        if !self.writable_fields(base_ty, fields, false) {
            return Err("lower: E_VIEW_MUTATE: field is not writable".into());
        }
        let (total_off, final_ty) = self.mod_ctx.layouts.resolve_field_chain(base_ty, fields)?;
        let field_addr = self.add_const_offset(base_addr, total_off);
        let droppable = self.mod_ctx.drops.needs_drop(&final_ty);
        if droppable || self.mod_ctx.layouts.is_aggregate_type(&final_ty) {
            let sz = self.mod_ctx.layouts.type_size(&final_ty)?;
            let tmp_slot = self.alloc_slot(sz, 8);
            let tmp_addr = self.emit_slot_addr(tmp_slot);
            self.lower_init_at_addr(tmp_addr, &final_ty, value)?;
            if droppable {
                if let Some(i) = owner.filter(|i| self.has_field_flags(*i, fields)) {
                    self.drop_registered(i, fields)?;
                    self.set_field_flags(i, fields, true);
                } else {
                    self.emit_drop(field_addr, &final_ty)?;
                }
            }
            if sz > 0 {
                self.emit(Inst::MemCopy {
                    dst: field_addr,
                    src: tmp_addr,
                    size: sz,
                });
            }
            Ok(())
        } else {
            self.lower_init_at_addr(field_addr, &final_ty, value)
        }
    }

    fn lower_index_assign(
        &mut self,
        array: &str,
        index: &Expr,
        fields: &[String],
        value: &Expr,
    ) -> Result<(), String> {
        let binding = self.writable_binding(array, "index-assign")?;
        let elem_ty = self.element_type(&binding.ty)?;
        self.check_supported(&binding.ty)?;
        let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
        let idx_val = self.lower_i64(index)?;
        let mut base_ptr = self.place_addr(binding.place);
        if let Type::Array(_, n) = binding.ty {
            self.guard_array_index(index, idx_val, n);
        } else if matches!(binding.ty, Type::Slice(_)) {
            if let Some(guard) = self.checked_site(index, word_hir::RuntimeCheck::Index) {
                let len = self.emit_load(base_ptr, 8, MemWidth::I64, IrType::I64);
                self.guard_index_value(&guard, idx_val, len);
            }
            base_ptr = self.emit_load(base_ptr, 0, MemWidth::I64, IrType::Ptr);
        }
        let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, esize);
        self.store_projected(elem_addr, &elem_ty, fields, value, None)
    }

    fn lower_if(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
    ) -> Result<(), String> {
        let cond_raw = self.lower_scalar_expr(cond)?;
        let cond_bool = self.ensure_bool(cond_raw)?;
        let saved_vars = self.vars.clone();
        let then_bb = self.new_block();
        let else_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: cond_bool,
            then_bb,
            then_args: Vec::new(),
            else_bb,
            else_args: Vec::new(),
        });

        if else_body.is_empty() {
            self.switch_to(then_bb);
            self.lower_block(then_body)?;
            self.terminate(Terminator::Jump {
                target: else_bb,
                args: Vec::new(),
            });
            self.vars = saved_vars;
            self.switch_to(else_bb);
            return Ok(());
        }

        self.switch_to(then_bb);
        self.lower_block(then_body)?;
        let then_end = (!self.cur_terminated).then_some(self.cur_bb);

        self.vars = saved_vars.clone();
        self.switch_to(else_bb);
        self.lower_block(else_body)?;
        let else_end = (!self.cur_terminated).then_some(self.cur_bb);

        self.vars = saved_vars;
        self.join(then_end.into_iter().chain(else_end).collect());
        Ok(())
    }

    fn lower_while(
        &mut self,
        stmt: &Stmt,
        test_prefix: &[Stmt],
        cond: &Expr,
        body: &[Stmt],
    ) -> Result<(), String> {
        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Jump {
            target: header_bb,
            args: Vec::new(),
        });

        self.switch_to(header_bb);
        let saved_vars = self.vars.clone();
        let depth = self.scopes.len();
        self.loops.push(LoopTarget {
            header: header_bb,
            exit: exit_bb,
            depth,
            has_break: false,
        });
        self.push_scope();
        self.lower_stmts(test_prefix)?;
        if self.cur_terminated {
            self.scopes.pop();
            self.vars = saved_vars;
            if self.loops.pop().is_some_and(|target| target.has_break) {
                self.switch_to(exit_bb);
            }
            return Ok(());
        }
        let cond_raw = self.lower_scalar_expr(cond)?;
        let cond_bool = self.ensure_bool(cond_raw)?;
        self.emit_exit(
            depth,
            self.exits.index.at(&stmt.path),
            ExitKind::Test,
            stmt.span,
        )?;
        self.scopes.pop();
        self.vars = saved_vars.clone();
        self.terminate(Terminator::Branch {
            cond: cond_bool,
            then_bb: body_bb,
            then_args: Vec::new(),
            else_bb: exit_bb,
            else_args: Vec::new(),
        });

        self.switch_to(body_bb);
        self.lower_block(body)?;
        self.terminate(Terminator::Jump {
            target: header_bb,
            args: Vec::new(),
        });
        self.loops.pop();
        self.vars = saved_vars;
        self.switch_to(exit_bb);
        Ok(())
    }

    fn lower_return(&mut self, stmt: &Stmt, expr: &Expr) -> Result<(), String> {
        let key = self.exits.index.at(&stmt.path);
        self.exits.begin_transfer();
        if let Some(epilogue) = self.epilogue {
            if !matches!(expr.kind, ExprKind::Unit) {
                self.lower_expr_discard(expr)?;
            }
            self.emit_exit(0, key, ExitKind::Return, stmt.span)?;
            self.terminate(Terminator::Jump {
                target: epilogue,
                args: Vec::new(),
            });
            return Ok(());
        }
        if is_diverging_call(expr) {
            return self.lower_expr_discard(expr);
        }
        if self.ret_ownership != Ownership::Copy {
            let ptr = self.lower_projection_return(expr)?;
            self.emit_exit(0, key, ExitKind::Return, stmt.span)?;
            self.emit_return(Some(ptr), None);
            return Ok(());
        }
        let ret_ast_ty = self.ret_ast_ty.clone();
        let (val, len) = match self.ret_ty {
            IrRetTy::Unit => {
                if !matches!(expr.kind, ExprKind::Unit) {
                    self.lower_expr_discard(expr)?;
                }
                (None, None)
            }
            IrRetTy::Scalar(_) => {
                let val = self.lower_coerced(expr, &ret_ast_ty)?;
                if self.mod_ctx.drops.needs_drop(&ret_ast_ty) {
                    self.consume(expr)?;
                }
                (Some(val), None)
            }
            IrRetTy::Slice => {
                let (ptr, len) = self.lower_slice_expr(expr)?;
                (Some(ptr), Some(len))
            }
            IrRetTy::SRet(_) => {
                let sret_addr = self.emit_sret_addr();
                self.lower_init_at_addr(sret_addr, &ret_ast_ty, expr)?;
                (None, None)
            }
        };
        self.emit_exit(0, key, ExitKind::Return, stmt.span)?;
        self.emit_return(val, len);
        Ok(())
    }

    pub(crate) fn emit_return(&mut self, val: Option<ValueId>, len: Option<ValueId>) {
        for (ext_ptr, slot) in self.writebacks.clone() {
            let addr = self.emit_slot_addr(slot);
            let v = self.emit_load(addr, 0, MemWidth::I64, IrType::Bool);
            self.emit_store(ext_ptr, 0, v, MemWidth::U8);
        }
        self.terminate(Terminator::Return { val, len });
    }

    pub(crate) fn lower_expr_discard(&mut self, expr: &Expr) -> Result<(), String> {
        if let ExprKind::Call { callee, args, .. } = &expr.kind {
            if self.is_os_result_call(callee) {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                return self.lower_os_result_call_into(addr, callee, args);
            }
        }
        let ty = self.ty_of(expr);
        if let Some(ty) = ty.as_ref() {
            if self.mod_ctx.drops.needs_drop(ty) {
                if matches!(
                    expr.kind,
                    ExprKind::Var(_) | ExprKind::FieldAccess(_, _) | ExprKind::Index(_, _)
                ) {
                    return Ok(());
                }
                let size = self.mod_ctx.layouts.type_size(ty)?;
                let slot = self.alloc_slot(size, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, ty, expr)?;
                return self.emit_drop(addr, ty);
            }
        }
        if matches!(expr.kind, ExprKind::Call { .. }) {
            if let Some(ret) = self.types.callee(expr).map(|f| f.ret_ty.clone()) {
                if self.types.extern_callee(expr).is_none() {
                    if self.mod_ctx.layouts.is_aggregate_type(&ret) {
                        let slot = self.alloc_slot_for_type(&ret)?;
                        let addr = self.emit_slot_addr(slot);
                        self.lower_user_call(expr, Some(addr))?;
                        return Ok(());
                    } else if matches!(ret, Type::Slice(_) | Type::Unit) {
                        self.lower_user_call(expr, None)?;
                        return Ok(());
                    }
                }
            }
        }
        match ty {
            Some(Type::Slice(_)) => {
                self.lower_slice_expr(expr)?;
            }
            Some(ty) if self.mod_ctx.layouts.is_aggregate_type(&ty) => {
                self.lower_agg_addr(expr)?;
            }
            _ => {
                self.lower_scalar_expr(expr)?;
            }
        }
        Ok(())
    }

    pub(crate) fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        if self.types.proof_stmt(stmt) {
            return Ok(());
        }
        if !self.mod_ctx.track_lines {
            return self.lower_stmt_body(stmt);
        }
        let saved = self.source;
        if stmt.span.line != 0 {
            self.source = Some(
                self.mod_ctx
                    .origins
                    .marker(Origin::Statement(self.types.owner, stmt.id), &stmt.span)?,
            );
            self.emit_line();
        }
        let result = self.lower_stmt_body(stmt);
        self.source = saved;
        result
    }

    fn lower_stmt_body(&mut self, stmt: &Stmt) -> Result<(), String> {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => self.lower_let(stmt, name, *ownership, ty, value),
            StmtKind::LetMatch {
                name,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                if *ty == Type::Infer && arms.iter().any(|a| ends_in_value_if(&a.body)) {
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: annotate the type of 'let {}': a match arm ends in `if`",
                        name
                    ));
                }
                let untyped = *ty == Type::Infer
                    && deciding_tail(arms).is_some_and(|t| is_opaque(t) && self.ty_of(t).is_none());
                let eff_ty = self.types.local_ty(stmt).unwrap_or_else(|| ty.clone());
                if untyped || eff_ty == Type::Infer {
                    if !untyped {
                        let slot = self.alloc_slot(8, 8);
                        let hir_arms = self.types.arms(stmt)?;
                        self.lower_match(scrutinee, (arms, hir_arms), Some((slot, &Type::I64)))?;
                    }
                    return Err(format!(
                        "lower: E_TYPE_MISMATCH: annotate the type of 'let {}': a match arm has no single type",
                        name
                    ));
                }
                let target_slot = self.alloc_slot_for_type(&eff_ty)?;
                let hir_arms = self.types.arms(stmt)?;
                self.lower_match(scrutinee, (arms, hir_arms), Some((target_slot, &eff_ty)))?;
                let mut binding =
                    Binding::new(Place::Slot(target_slot), eff_ty.clone(), Ownership::Copy);
                if !self.cur_terminated && self.mod_ctx.drops.needs_drop(&eff_ty) {
                    binding.drop = Some(self.register_owned(
                        Place::Slot(target_slot),
                        eff_ty,
                        self.exits.index.at(&stmt.path),
                        name,
                    )?);
                }
                self.bind_named(name.clone(), binding, false)?;
                Ok(())
            }
            StmtKind::Assign { name, value } => self.lower_assign(name, value),
            StmtKind::PlaceAssign { target, value } => {
                if !self.mutable_place(target) {
                    return Err("lower: E_VIEW_MUTATE: assignment requires a mutable place".into());
                }
                let (addr, ty) = self.lower_place(target)?.ok_or_else(|| {
                    format!("lower: invalid assignment target '{}'", target.to_source())
                })?;
                self.store_projected(addr, &ty, &[], value, None)
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => self.lower_field_assign(target, fields, value),
            StmtKind::IndexAssign {
                array,
                index,
                fields,
                value,
            } => self.lower_index_assign(array, index, fields, value),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => self.lower_if(cond, then_body, else_body),
            StmtKind::Match { scrutinee, arms } => {
                let hir_arms = self.types.arms(stmt)?;
                self.lower_match(scrutinee, (arms, hir_arms), None)
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => self.lower_while(stmt, test_prefix, cond, body),
            StmtKind::Break | StmtKind::Continue => {
                let is_break = matches!(stmt.kind, StmtKind::Break);
                let target = self.loops.last_mut().ok_or_else(|| {
                    let keyword = if is_break { "break" } else { "continue" };
                    format!("lower: {keyword} outside while loop")
                })?;
                let (destination, kind) = if is_break {
                    target.has_break = true;
                    (target.exit, ExitKind::Break)
                } else {
                    (target.header, ExitKind::Continue)
                };
                let depth = target.depth;
                self.emit_exit(depth, self.exits.index.at(&stmt.path), kind, stmt.span)?;
                self.terminate(Terminator::Jump {
                    target: destination,
                    args: Vec::new(),
                });
                Ok(())
            }
            StmtKind::Return(expr) => self.lower_return(stmt, expr),
            StmtKind::GhostLet { .. } => Ok(()),
            StmtKind::Expr(expr) => self.lower_expr_discard(expr),
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => Ok(()),
        }
    }
}
