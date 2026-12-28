use crate::nodes::{Expr, ExprKind, Origin};
use word_ast::ast::*;

use crate::lower::FnLowerCtx;
use crate::lower_ext::fn_ret_ty;
use word_ir::ir::{Inst, IrExtern, IrRetTy, IrType, ValueId};
use word_ir::layout::ir_type_of;

struct CallArgs {
    values: Vec<ValueId>,
    temporaries: Vec<(ValueId, Type)>,
}

pub(crate) fn c_symbol(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// Whether a scalar parameter is passed as the address of its storage.
pub(crate) fn scalar_by_ref(ownership: Ownership, c_abi: bool) -> bool {
    ownership == Ownership::Inout || c_abi && ownership == Ownership::View
}

pub(crate) fn is_c_scalar(ty: &Type) -> bool {
    ty.is_numeric()
        || matches!(ty, Type::Bool | Type::Resource { .. })
        || matches!(ty, Type::Enum(_))
}

impl<'a> FnLowerCtx<'a> {
    /// Address and type of an existing storage location, or `None` for rvalues.
    pub(crate) fn lower_place(&mut self, expr: &Expr) -> Result<Option<(ValueId, Type)>, String> {
        match &expr.kind {
            ExprKind::Call { .. } if self.is_projection_expr(expr) => {
                Ok(Some(self.lower_projection_call(expr)?))
            }
            ExprKind::Var(name) => match self.vars.get(name).cloned() {
                Some(b) => Ok(Some((self.place_addr(b.place), b.ty))),
                None if self.mod_ctx.consts.arrays.contains_key(name) => Ok(Some((
                    self.var_addr(name)?,
                    self.mod_ctx.consts.types[name].clone(),
                ))),
                None => Ok(None),
            },
            ExprKind::FieldAccess(base, field) => {
                if matches!(self.ty_of(base), Some(Type::Slice(_))) {
                    return Ok(None);
                }
                let Some((addr, base_ty)) = self.lower_place(base)? else {
                    return Ok(None);
                };
                let (off, ty) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&base_ty, std::slice::from_ref(field))?;
                Ok(Some((self.add_const_offset(addr, off), ty)))
            }
            ExprKind::Index(arr, idx) => {
                let (base, elem, len) = match self.ty_of(arr) {
                    Some(Type::Slice(elem)) => {
                        let size = self.mod_ctx.layouts.type_size(&elem)?;
                        let addr = self.slice_index_address(arr, idx, size)?;
                        return Ok(Some((addr, *elem)));
                    }
                    Some(Type::Array(elem, n)) => match self.lower_place(arr)? {
                        Some((addr, _)) => (addr, *elem, n),
                        None => return Ok(None),
                    },
                    _ => return Ok(None),
                };
                let size = self.mod_ctx.layouts.type_size(&elem)?;
                let i = self.lower_i64(idx)?;
                self.guard_array_index(idx, i, len);
                Ok(Some((self.offset_ptr_scaled(base, i, size), elem)))
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn writable_fields<'s>(
        &'s self,
        mut current: &'s Type,
        fields: &[String],
        escaping: bool,
    ) -> bool {
        for field in fields {
            let Type::Struct(name) = current else {
                return false;
            };
            let Some(decl) = self.types.struct_decl(name) else {
                return false;
            };
            let Some((idx, (_, next))) = decl
                .fields
                .iter()
                .enumerate()
                .find(|(_, (f, _))| f == field)
            else {
                return false;
            };
            if decl.view_fields.contains(field)
                || escaping
                    && (!decl.invariants.is_empty()
                        || decl.field_ranges.get(idx).is_some_and(Option::is_some))
            {
                return false;
            }
            current = next;
        }
        true
    }

    pub(crate) fn mutable_place(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Var(name) => self
                .vars
                .get(name)
                .is_some_and(|b| b.ownership != Ownership::View),
            ExprKind::FieldAccess(base, field) => {
                self.mutable_place(base)
                    && self.ty_of(base).is_some_and(|ty| {
                        self.writable_fields(&ty, std::slice::from_ref(field), false)
                    })
            }
            ExprKind::Index(base, _) => self.mutable_place(base),
            ExprKind::Call { .. } => self.mod_ctx.is_inout_projection(self.types, expr),
            _ => false,
        }
    }

    fn as_ptr(&mut self, val: ValueId) -> ValueId {
        if self.val_type(val) == IrType::Ptr {
            val
        } else {
            self.emit_cast(val, IrType::Ptr)
        }
    }

    fn lower_by_ref(&mut self, arg: &Expr, param: &Param) -> Result<ValueId, String> {
        let inout = param.ownership == Ownership::Inout;
        if inout && !self.mutable_place(arg) {
            return Err(format!(
                "lower: E_VIEW_MUTATE: inout argument '{}' is not a mutable place",
                arg.to_source()
            ));
        }
        let droppable = self.mod_ctx.drops.needs_drop(&param.ty);
        self.check_array_value(arg, &param.ty)?;
        if let Some((addr, ty)) = self.lower_place(arg)? {
            let same = ir_type_of(&ty) == ir_type_of(&param.ty)
                && self.mod_ctx.layouts.type_size(&ty)?
                    == self.mod_ctx.layouts.type_size(&param.ty)?;
            if same {
                return Ok(addr);
            }
        }
        if inout {
            return Err(format!(
                "lower: inout argument '{}' for '{}' is not a mutable place of type {}",
                arg.to_source(),
                param.name,
                param.ty.display()
            ));
        }
        if droppable {
            return Err(format!(
                "lower: E_DROP_TEMP: bind '{}' before borrowing it",
                arg.to_source()
            ));
        }
        if self.mod_ctx.layouts.is_aggregate_type(&param.ty) {
            return self.lower_agg_as(arg, &param.ty);
        }
        let size = self.mod_ctx.layouts.type_size(&param.ty)?;
        let slot = self.alloc_slot(size.max(8), 8);
        let addr = self.emit_slot_addr(slot);
        let zero = self.emit_const_int(0, IrType::I64);
        self.emit_store(addr, 0, zero, word_ir::ir::MemWidth::I64);
        self.lower_init_at_addr(addr, &param.ty, arg)?;
        Ok(addr)
    }

    fn lower_args(
        &mut self,
        callee: &str,
        params: &[Param],
        args: &[Expr],
        c_abi: bool,
    ) -> Result<CallArgs, String> {
        if args.len() != params.len() {
            return Err(format!(
                "lower: call to '{}' expects {} args, got {}",
                callee,
                params.len(),
                args.len()
            ));
        }
        let mut out = Vec::with_capacity(args.len());
        let mut temporaries = Vec::new();
        for (arg, param) in args.iter().zip(params) {
            let borrowed = matches!(param.ownership, Ownership::View | Ownership::Inout);
            let droppable = self.mod_ctx.drops.needs_drop(&param.ty);
            let ffi_by_value = || {
                format!(
                    "lower: E_FFI_TYPE: parameter '{}' of '{}' must be `view` or `inout`",
                    param.name, callee
                )
            };
            if droppable
                && param.ownership == Ownership::View
                && !self.is_projection_expr(arg)
                && !matches!(
                    arg.kind,
                    ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..)
                )
            {
                let slot = self.alloc_slot_for_type(&param.ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, &param.ty, arg)?;
                temporaries.push((addr, param.ty.clone()));
                let value = if self.mod_ctx.layouts.is_aggregate_type(&param.ty) || c_abi {
                    self.as_ptr(addr)
                } else {
                    self.load_element(addr, &param.ty)
                };
                out.push(value);
            } else if matches!(param.ty, Type::Slice(_)) {
                if param.ownership == Ownership::Inout {
                    let addr = self.lower_by_ref(arg, param)?;
                    out.push(self.as_ptr(addr));
                } else {
                    if c_abi && param.ownership != Ownership::View {
                        return Err(ffi_by_value());
                    }
                    let (mut ptr, mut len) = self.lower_slice_expr(arg)?;
                    if c_abi {
                        ptr = self.as_ptr(ptr);
                        len = self.coerce(len, IrType::Usize)?;
                    }
                    out.push(ptr);
                    out.push(len);
                }
            } else if self.mod_ctx.layouts.is_aggregate_type(&param.ty) {
                if c_abi && !borrowed {
                    return Err(ffi_by_value());
                }
                let addr = if borrowed {
                    self.lower_by_ref(arg, param)?
                } else if droppable && matches!(arg.kind, ExprKind::FieldAccess(..)) {
                    let slot = self.alloc_slot_for_type(&param.ty)?;
                    let dst = self.emit_slot_addr(slot);
                    self.move_field_to(dst, &param.ty, arg)?;
                    dst
                } else {
                    let addr = self.lower_agg_as(arg, &param.ty)?;
                    if droppable {
                        self.consume(arg)?;
                    }
                    if param.ownership == Ownership::Own
                        && matches!(param.ty, Type::Array(..))
                        && !self.mutable_place(arg)
                    {
                        self.load_typed(addr, &param.ty)?
                    } else {
                        addr
                    }
                };
                out.push(self.as_ptr(addr));
            } else if scalar_by_ref(param.ownership, c_abi) {
                let addr = self.lower_by_ref(arg, param)?;
                out.push(self.as_ptr(addr));
            } else {
                let val = self.lower_coerced(arg, &param.ty)?;
                if droppable && !borrowed {
                    self.consume(arg)?;
                }
                out.push(val);
            }
        }
        Ok(CallArgs {
            values: out,
            temporaries,
        })
    }

    fn drop_arguments(&mut self, temporaries: Vec<(ValueId, Type)>) -> Result<(), String> {
        for (addr, ty) in temporaries.into_iter().rev() {
            self.emit_drop(addr, &ty)?;
        }
        Ok(())
    }

    pub(crate) fn lower_user_call(
        &mut self,
        call: &Expr,
        sret: Option<ValueId>,
    ) -> Result<(Option<ValueId>, Option<ValueId>), String> {
        let ExprKind::Call { callee, args, .. } = &call.kind else {
            return Err("lower: internal: a user call is not a call".to_string());
        };
        let callee_id = *self
            .mod_ctx
            .fn_index
            .get(callee)
            .ok_or_else(|| format!("lower: unknown function '{}'", callee))?;
        let decl = self
            .types
            .callee(call)
            .ok_or_else(|| format!("lower: missing signature for function '{}'", callee))?;
        let CallArgs {
            values: ir_args,
            temporaries,
        } = self.lower_args(callee, &decl.params, args, decl.is_extern_c)?;
        self.guard_model_index(call, decl, &ir_args)?;

        let (dst, dst_len) = match fn_ret_ty(&self.mod_ctx.layouts, decl)? {
            IrRetTy::Unit | IrRetTy::SRet(_) => (None, None),
            IrRetTy::Scalar(ir_ty) => (Some(self.alloc_val(ir_ty)), None),
            IrRetTy::Slice => (
                Some(self.alloc_val(IrType::Ptr)),
                Some(self.alloc_val(IrType::I64)),
            ),
        };
        if self.mod_ctx.track_lines && call.span.line != 0 {
            self.emit(Inst::SourceLine(
                self.mod_ctx
                    .origins
                    .marker(Origin::Expression(call.owner, call.id), &call.span)?,
            ));
        }
        self.emit(Inst::Call {
            dst,
            dst_len,
            callee: callee_id,
            args: ir_args,
            sret,
        });
        self.emit_line();
        self.drop_arguments(temporaries)?;
        Ok((dst, dst_len))
    }

    pub(crate) fn lower_extern_call(&mut self, call: &Expr) -> Result<ValueId, String> {
        let ExprKind::Call { callee, args, .. } = &call.kind else {
            return Err("lower: internal: an extern call is not a call".to_string());
        };
        let decl = self
            .types
            .extern_callee(call)
            .ok_or_else(|| format!("lower: unknown extern function '{}'", callee))?;
        if !(decl.ret_ty == Type::Unit || is_c_scalar(&decl.ret_ty))
            || self.mod_ctx.layouts.is_aggregate_type(&decl.ret_ty)
        {
            return Err(format!(
                "lower: E_FFI_TYPE: extern '{}' must return a scalar or unit",
                callee
            ));
        }
        let CallArgs {
            values: ir_args,
            temporaries,
        } = self.lower_args(callee, &decl.params, args, true)?;
        let arg_tys: Vec<IrType> = ir_args.iter().map(|&v| self.val_type(v)).collect();
        let ret_ty = ir_type_of(&decl.ret_ty);
        let name = c_symbol(&decl.name).to_string();
        let sig = IrExtern {
            name: name.clone(),
            arg_tys: arg_tys.clone(),
            ret_ty,
        };
        if let Some(prev) = self.mod_ctx.ir_externs.insert(name.clone(), sig.clone()) {
            if prev != sig {
                return Err(format!(
                    "lower: conflicting signatures for extern symbol '{}'",
                    name
                ));
            }
        }
        let dst = (ret_ty != IrType::Unit).then(|| self.alloc_val(ret_ty));
        self.emit(Inst::ExternCall {
            dst,
            name,
            args: ir_args,
            arg_tys,
            ret_ty,
        });
        self.drop_arguments(temporaries)?;
        Ok(match dst {
            Some(v) => v,
            None => self.emit_const_int(0, IrType::Unit),
        })
    }
}
