use crate::nodes::{flatten_field_access, Expr, ExprKind, Stmt, StmtKind};
use word_ast::ast::*;
use word_hir::DefId;

use word_ir::ir::{
    FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrParam, IrRetTy, IrType, Terminator, ValueId,
};
use word_ir::layout::{ir_type_of, mem_width_of, TypeLayouts};

use crate::hir_types::BodyTypes;
use crate::lower::{ir_ret_ty, BorrowOrigin, FnLowerCtx, Helper, ModuleLowerCtx};
use crate::lower_call::scalar_by_ref;

pub(crate) fn thread_fn_name(target: &str) -> String {
    format!("thread${}", target)
}

pub(crate) fn fn_ret_ty(layouts: &TypeLayouts, f: &FnDecl) -> Result<IrRetTy, String> {
    if f.ret_ownership == Ownership::Copy {
        ir_ret_ty(layouts, &f.ret_ty)
    } else {
        Ok(IrRetTy::Scalar(IrType::Ptr))
    }
}

fn is_ext_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "io.stdin"
            | "io.read"
            | "io.read_line"
            | "time.sleep_ms"
            | "os.cwd"
            | "fs.stat"
            | "fs.read_dir"
            | "fs.remove_file"
            | "fs.seek"
            | "net.set_read_timeout"
            | "net.set_write_timeout"
            | "net.poll_readable"
            | "mem.try_alloc"
            | "mem.size_of"
            | "mem.take"
            | "mem.copy"
            | "mem.put"
            | "mem.place"
            | "mem.slice"
            | "mem.move_bytes"
            | "rt.trap"
            | "atomic.load"
            | "atomic.store"
            | "atomic.cas"
            | "atomic.fetch_add"
            | "sync.wait"
            | "sync.wake_one"
            | "thread.spawn"
            | "thread.join"
            | "os.exit"
            | "os.env"
            | "os.env_len"
            | "os.syscall6"
    )
}

pub(crate) fn is_diverging_call(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
}

fn is_mem_place(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Call { callee, .. } if callee == "mem.place")
}

impl ModuleLowerCtx {
    pub(crate) fn is_projection(&self, types: &BodyTypes, call: &Expr) -> bool {
        is_mem_place(call)
            || types
                .callee(call)
                .is_some_and(|f| f.ret_ownership != Ownership::Copy)
    }

    pub(crate) fn is_inout_projection(&self, types: &BodyTypes, call: &Expr) -> bool {
        is_mem_place(call)
            || types
                .callee(call)
                .is_some_and(|f| f.ret_ownership == Ownership::Inout)
    }

    fn mem_type(&self, callee: &str, type_args: &[Type]) -> Result<Type, String> {
        let [ty] = type_args else {
            return Err(format!(
                "lower: E_TYPE_ARGS: '{}' expects exactly one type argument",
                callee
            ));
        };
        Ok(match ty {
            Type::Struct(n) if self.enums.contains_key(n) => Type::Enum(n.clone()),
            other => other.clone(),
        })
    }

    fn contains_slice(&self, ty: &Type) -> bool {
        match ty {
            Type::Slice(_) => true,
            Type::Array(e, _) | Type::NamedArray(e, _) => self.contains_slice(e),
            Type::Struct(n) => self
                .layouts
                .structs
                .get(n)
                .is_some_and(|l| l.fields.iter().any(|(_, _, t)| self.contains_slice(t))),
            Type::Enum(n) => self.layouts.enums.get(n).is_some_and(|l| {
                l.variants
                    .values()
                    .any(|(_, p)| p.as_ref().is_some_and(|t| self.contains_slice(t)))
            }),
            _ => false,
        }
    }

    fn has_unowned_resource(&self, ty: &Type) -> bool {
        match ty {
            Type::Resource { .. } => true,
            Type::Array(e, _) | Type::NamedArray(e, _) => self.has_unowned_resource(e),
            Type::Struct(n) if self.drops.decl(n).is_none() => {
                self.layouts.structs.get(n).is_some_and(|l| {
                    l.fields
                        .iter()
                        .any(|(_, _, t)| self.has_unowned_resource(t))
                })
            }
            Type::Enum(n) if self.drops.decl(n).is_none() => {
                self.layouts.enums.get(n).is_some_and(|l| {
                    l.variants
                        .values()
                        .any(|(_, p)| p.as_ref().is_some_and(|t| self.has_unowned_resource(t)))
                })
            }
            _ => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Allow {
    No,
    View,
    Inout,
}

pub(crate) fn check_projection_positions(
    ctx: &ModuleLowerCtx,
    types: &BodyTypes,
    body: &[Stmt],
    in_projection: bool,
) -> Result<(), String> {
    let none = |e: &Expr| check_expr(ctx, types, e, Allow::No);
    for stmt in body {
        match &stmt.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Expr(e) if types.proof_call(e) => {}
            StmtKind::Let {
                value, ownership, ..
            } => {
                let mode = match ownership {
                    Ownership::View => Allow::View,
                    Ownership::Inout => Allow::Inout,
                    _ => Allow::No,
                };
                check_expr(ctx, types, value, mode)?;
            }
            StmtKind::PlaceAssign { target, value } => {
                check_expr(ctx, types, target, Allow::Inout)?;
                none(value)?;
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => none(value)?,
            StmtKind::IndexAssign { index, value, .. } => {
                none(index)?;
                none(value)?;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                none(cond)?;
                check_projection_positions(ctx, types, then_body, in_projection)?;
                check_projection_positions(ctx, types, else_body, in_projection)?;
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                let inout = arms.first().is_some_and(|a| a.inout);
                if arms.iter().any(|arm| arm.inout != inout) {
                    return Err("lower: E_HIR_MIRROR: inconsistent match ownership".into());
                }
                check_expr(
                    ctx,
                    types,
                    scrutinee,
                    if inout { Allow::Inout } else { Allow::No },
                )?;
                for arm in arms {
                    if let Some(pattern) = &arm.pattern {
                        none(pattern)?;
                    }
                    check_projection_positions(ctx, types, &arm.body, in_projection)?;
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                check_projection_positions(ctx, types, test_prefix, in_projection)?;
                none(cond)?;
                check_projection_positions(ctx, types, body, in_projection)?;
            }
            StmtKind::Return(e) => check_expr(
                ctx,
                types,
                e,
                if in_projection {
                    Allow::View
                } else {
                    Allow::No
                },
            )?,
            StmtKind::Expr(e) => none(e)?,
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
    Ok(())
}

fn projection_type(ctx: &ModuleLowerCtx, types: &BodyTypes, expr: &Expr) -> Option<Type> {
    let ExprKind::Call {
        callee, type_args, ..
    } = &expr.kind
    else {
        return None;
    };
    if !ctx.is_projection(types, expr) {
        return None;
    }
    if callee == "mem.place" {
        ctx.mem_type(callee, type_args).ok()
    } else {
        types.callee(expr).map(|f| f.ret_ty.clone())
    }
}

fn escape(expr: &Expr) -> String {
    format!(
        "lower: E_STACK_ESCAPE: borrowed result of '{}' cannot be used here",
        expr.to_source()
    )
}

fn check_expr(
    ctx: &ModuleLowerCtx,
    types: &BodyTypes,
    expr: &Expr,
    allow: Allow,
) -> Result<(), String> {
    let none = |e: &Expr| check_expr(ctx, types, e, Allow::No);
    match &expr.kind {
        ExprKind::Call { .. } if types.proof_call(expr) => Err(format!(
            "lower: E_PROOF_ESCAPE: proof call used as a runtime value at {}:{}",
            expr.span.line, expr.span.col
        )),
        ExprKind::Closure => Err(format!(
            "lower: unelaborated closure at {}:{}",
            expr.span.line, expr.span.col
        )),
        ExprKind::Try => Err(format!(
            "lower: E_UNEXPANDED_TRY: unexpanded '?' at {}:{}",
            expr.span.line, expr.span.col
        )),
        ExprKind::Call { callee, args, .. } => {
            if ctx.is_projection(types, expr) {
                let ok = match allow {
                    Allow::No => false,
                    Allow::View => true,
                    Allow::Inout => ctx.is_inout_projection(types, expr),
                };
                if !ok {
                    return Err(escape(expr));
                }
            }
            let params = types.callee(expr).map(|f| &f.params);
            for (i, arg) in args.iter().enumerate() {
                let arg_allow = match params.and_then(|p| p.get(i)) {
                    Some(p) if p.ownership == Ownership::View => Allow::View,
                    Some(p) if p.ownership == Ownership::Inout => Allow::Inout,
                    Some(_) => Allow::No,
                    None if callee != "thread.spawn"
                        && matches!(projection_type(ctx, types, arg), Some(Type::Slice(_))) =>
                    {
                        Allow::View
                    }
                    None => Allow::No,
                };
                check_expr(ctx, types, arg, arg_allow)?;
            }
            Ok(())
        }
        ExprKind::FieldAccess(_, _) => {
            let (root, fields) = flatten_field_access(expr);
            if allow != Allow::No {
                return check_expr(ctx, types, root, allow);
            }
            let Some(root_ty) = projection_type(ctx, types, root) else {
                return none(root);
            };
            let (_, field_ty) = ctx.layouts.resolve_field_chain(&root_ty, &fields)?;
            if ctx.drops.needs_drop(&field_ty) {
                return Err(escape(expr));
            }
            check_expr(ctx, types, root, Allow::View)
        }
        ExprKind::Index(base, index) => {
            check_expr(ctx, types, base, allow)?;
            none(index)
        }
        ExprKind::BinOp(_, l, r) => {
            none(l)?;
            none(r)
        }
        ExprKind::UnOp(_, e)
        | ExprKind::Cast(e, _)
        | ExprKind::ArrayRepeat(e, _)
        | ExprKind::ArrayRepeatConst(e, _) => none(e),
        ExprKind::ArrayLit(elems) => elems.iter().try_for_each(none),
        ExprKind::StructLit { name, fields, .. } => {
            let decl = types.struct_decl(name);
            for (field, value) in fields {
                let mode = if decl.is_some_and(|s| s.view_fields.contains(field))
                    && matches!(types.ty(value), Some(Type::Slice(_)))
                {
                    Allow::View
                } else {
                    Allow::No
                };
                check_expr(ctx, types, value, mode)?;
            }
            Ok(())
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => none(p),
        _ => Ok(()),
    }
}

impl<'a> FnLowerCtx<'a> {
    pub(crate) fn is_projection_expr(&self, expr: &Expr) -> bool {
        self.mod_ctx.is_projection(self.types, expr)
    }

    pub(crate) fn is_ext_call(&self, call: &Expr, callee: &str) -> bool {
        is_ext_intrinsic(callee) || self.is_projection_expr(call)
    }

    fn lower_word(&mut self, expr: &Expr) -> Result<ValueId, String> {
        let v = self.lower_i64(expr)?;
        Ok(
            if matches!(
                self.val_type(v),
                IrType::I64 | IrType::U64 | IrType::Usize | IrType::Ptr
            ) {
                v
            } else {
                self.emit_cast(v, IrType::I64)
            },
        )
    }

    fn lower_offset_ptr(&mut self, base: &Expr, off: &Expr) -> Result<ValueId, String> {
        let base = self.lower_word(base)?;
        let off = self.lower_word(off)?;
        Ok(self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr))
    }

    pub(crate) fn checked_mem_type(
        &self,
        callee: &str,
        type_args: &[Type],
    ) -> Result<Type, String> {
        let ty = self.mod_ctx.mem_type(callee, type_args)?;
        if callee != "mem.size_of" {
            if self.mod_ctx.contains_slice(&ty) {
                return Err(format!(
                    "lower: E_STACK_ESCAPE: '{}' cannot hold '{}' (contains a Slice) in raw memory",
                    callee,
                    ty.display()
                ));
            }
            if self.mod_ctx.has_unowned_resource(&ty) {
                return Err(format!(
                    "lower: E_RESOURCE_LEAK: '{}' of linear '{}' without a drop",
                    callee,
                    ty.display()
                ));
            }
        }
        self.check_supported(&ty)?;
        Ok(ty)
    }

    pub(crate) fn load_typed(&mut self, addr: ValueId, ty: &Type) -> Result<ValueId, String> {
        if self.mod_ctx.layouts.is_aggregate_type(ty) {
            let size = self.mod_ctx.layouts.type_size(ty)?;
            let slot = self.alloc_slot_for_type(ty)?;
            let dst = self.emit_slot_addr(slot);
            if size > 0 {
                self.emit(Inst::MemCopy {
                    dst,
                    src: addr,
                    size,
                });
            }
            Ok(dst)
        } else {
            Ok(self.emit_load(addr, 0, mem_width_of(ty), ir_type_of(ty)))
        }
    }

    fn intrinsic_value(
        &mut self,
        kind: IntrinsicKind,
        args: Vec<ValueId>,
    ) -> Result<ValueId, String> {
        self.emit_intrinsic(kind, args, Some(IrType::I64), None)
            .0
            .ok_or_else(|| format!("lower: internal: {:?} has no result", kind))
    }

    fn intrinsic_unit(&mut self, kind: IntrinsicKind, args: Vec<ValueId>) -> ValueId {
        self.emit_intrinsic(kind, args, None, None);
        self.emit_const_int(0, IrType::I64)
    }

    fn diverge(&mut self, kind: IntrinsicKind, args: Vec<ValueId>) -> ValueId {
        self.emit_intrinsic(kind, args, None, None);
        self.terminate(Terminator::Unreachable);
        self.emit_const_int(0, IrType::Unit)
    }

    fn stdin_read(&mut self, ptr: ValueId, len: ValueId, line: bool) -> Result<ValueId, String> {
        use word_ir::MemWidth;
        let zero = self.emit_const_int(0, IrType::I64);
        if !line {
            return self.intrinsic_value(IntrinsicKind::FsRead, vec![zero, ptr, len]);
        }
        let one = self.emit_const_int(1, IrType::I64);
        let (check, cursor) = self.new_block_with_params(&[IrType::I64]);
        let read = self.new_block();
        let advance = self.new_block();
        let stop = self.new_block();
        let (done, result) = self.new_block_with_params(&[IrType::I64]);
        self.terminate(Terminator::Jump {
            target: check,
            args: vec![zero],
        });
        self.switch_to(check);
        let pos = cursor[0];
        let room = self.emit_binop(IrBinOp::Lt, pos, len, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond: room,
            then_bb: read,
            then_args: vec![],
            else_bb: done,
            else_args: vec![pos],
        });
        self.switch_to(read);
        let at = self.offset_ptr_scaled(ptr, pos, 1);
        let n = self.intrinsic_value(IntrinsicKind::FsRead, vec![zero, at, one])?;
        let got = self.emit_binop(IrBinOp::Eq, n, one, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond: got,
            then_bb: advance,
            then_args: vec![],
            else_bb: stop,
            else_args: vec![],
        });
        self.switch_to(stop);
        let empty = self.emit_binop(IrBinOp::Eq, pos, zero, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond: empty,
            then_bb: done,
            then_args: vec![n],
            else_bb: done,
            else_args: vec![pos],
        });
        self.switch_to(advance);
        let byte = self.emit_load(at, 0, MemWidth::U8, IrType::U8);
        let lf = self.emit_const_int(10, IrType::U8);
        let end = self.emit_binop(IrBinOp::Eq, byte, lf, IrType::Bool);
        let next = self.emit_binop(IrBinOp::Add, pos, one, IrType::I64);
        self.terminate(Terminator::Branch {
            cond: end,
            then_bb: done,
            then_args: vec![next],
            else_bb: check,
            else_args: vec![next],
        });
        self.switch_to(done);
        Ok(result[0])
    }

    pub(crate) fn lower_ext_call(
        &mut self,
        full_expr: &Expr,
        callee: &str,
        args: &[Expr],
    ) -> Result<Option<ValueId>, String> {
        if callee == "old" && self.types.callee(full_expr).is_none() {
            return Err("lower: E_OLD_POSITION: `old` is only meaningful in `ens`".to_string());
        }
        if self.is_projection_expr(full_expr) {
            let (ptr, ty) = self.lower_projection_call(full_expr)?;
            return Ok(Some(self.load_element(ptr, &ty)));
        }
        if !is_ext_intrinsic(callee) {
            return Ok(None);
        }
        let ExprKind::Call { type_args, .. } = &full_expr.kind else {
            return Ok(None);
        };
        let value = match (callee, args) {
            ("io.stdin", []) => self.emit_const_int(0, IrType::I64),
            ("io.read" | "io.read_line", [out] | [_, out]) => {
                if let [handle, _] = args {
                    self.lower_i64(handle)?;
                }
                let (ptr, len) = self.lower_slice_expr(out)?;
                self.stdin_read(ptr, len, callee == "io.read_line")?
            }
            ("time.sleep_ms", [millis]) => {
                let ms = self.lower_i64(millis)?;
                self.intrinsic_value(IntrinsicKind::TimeSleepMs, vec![ms])?
            }
            ("os.cwd", [out]) => {
                let (ptr, len) = self.lower_slice_expr(out)?;
                self.intrinsic_value(IntrinsicKind::OsCwd, vec![ptr, len])?
            }
            ("fs.read_dir" | "fs.stat", [path, out]) => {
                let (p, n) = self.lower_slice_expr(path)?;
                let (buf, len) = self.lower_slice_expr(out)?;
                let kind = if callee == "fs.stat" {
                    IntrinsicKind::FsStat
                } else {
                    IntrinsicKind::FsReadDir
                };
                self.intrinsic_value(kind, vec![p, n, buf, len])?
            }
            ("fs.remove_file", [path]) => {
                let (p, n) = self.lower_slice_expr(path)?;
                self.intrinsic_value(IntrinsicKind::FsRemoveFile, vec![p, n])?
            }
            ("fs.seek", [file, offset, origin]) => {
                let fd = self.lower_i64(file)?;
                let pos = self.lower_i64(offset)?;
                let from = self.lower_i64(origin)?;
                self.intrinsic_value(IntrinsicKind::FsSeek, vec![fd, pos, from])?
            }
            (
                "net.set_read_timeout" | "net.set_write_timeout" | "net.poll_readable",
                [stream, timeout],
            ) => {
                let fd = self.lower_i64(stream)?;
                let ms = self.lower_i64(timeout)?;
                let kind = match callee {
                    "net.set_read_timeout" => IntrinsicKind::NetSetReadTimeout,
                    "net.set_write_timeout" => IntrinsicKind::NetSetWriteTimeout,
                    _ => IntrinsicKind::NetPollReadable,
                };
                self.intrinsic_value(kind, vec![fd, ms])?
            }
            ("mem.try_alloc", [size]) => {
                let size = self.lower_i64(size)?;
                self.emit_intrinsic(
                    IntrinsicKind::MemTryAlloc,
                    vec![size],
                    Some(IrType::Ptr),
                    None,
                )
                .0
                .unwrap()
            }
            ("mem.size_of", []) => {
                let ty = self.checked_mem_type(callee, type_args)?;
                let size = self.mod_ctx.layouts.size_of_type(&ty)?;
                self.emit_const_int(size, IrType::I64)
            }
            ("mem.take" | "mem.copy", [p, off]) => {
                let ty = self.checked_mem_type(callee, type_args)?;
                if callee == "mem.copy" && self.mod_ctx.drops.needs_drop(&ty) {
                    return Err(format!(
                        "lower: E_COPY_MOVE_ONLY: mem.copy of move-only '{}'",
                        ty.display()
                    ));
                }
                let addr = self.lower_offset_ptr(p, off)?;
                self.load_typed(addr, &ty)?
            }
            ("mem.put", [p, off, v]) => {
                let ty = self.checked_mem_type(callee, type_args)?;
                let dst = self.lower_offset_ptr(p, off)?;
                let size = self.mod_ctx.layouts.type_size(&ty)?;
                let slot = self.alloc_slot_for_type(&ty)?;
                let tmp = self.emit_slot_addr(slot);
                self.lower_init_at_addr(tmp, &ty, v)?;
                if self.mod_ctx.layouts.is_aggregate_type(&ty) {
                    if size > 0 {
                        self.emit(Inst::MemCopy {
                            dst,
                            src: tmp,
                            size,
                        });
                    }
                } else {
                    let val = self.emit_load(tmp, 0, mem_width_of(&ty), ir_type_of(&ty));
                    self.emit_store(dst, 0, val, mem_width_of(&ty));
                }
                self.emit_const_int(0, IrType::I64)
            }
            ("mem.slice", [p, off, len]) => self.lower_mem_slice(type_args, p, off, len)?.0,
            ("mem.move_bytes", [d, doff, s, soff, n]) => {
                let dst = self.lower_offset_ptr(d, doff)?;
                let src = self.lower_offset_ptr(s, soff)?;
                let n = self.lower_word(n)?;
                self.intrinsic_unit(IntrinsicKind::MemMove, vec![dst, src, n])
            }
            ("rt.trap", []) => self.diverge(IntrinsicKind::Trap, Vec::new()),
            ("os.exit", [code]) => {
                let code = self.lower_word(code)?;
                self.diverge(IntrinsicKind::OsExit, vec![code])
            }
            ("atomic.load", [p, off]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                self.intrinsic_value(IntrinsicKind::AtomicLoad, vec![addr])?
            }
            ("atomic.store", [p, off, v]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                let v = self.lower_word(v)?;
                self.intrinsic_unit(IntrinsicKind::AtomicStore, vec![addr, v])
            }
            ("atomic.cas", [p, off, expected, new]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                let expected = self.lower_word(expected)?;
                let new = self.lower_word(new)?;
                self.intrinsic_value(IntrinsicKind::AtomicCas, vec![addr, expected, new])?
            }
            ("atomic.fetch_add", [p, off, delta]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                let delta = self.lower_word(delta)?;
                self.intrinsic_value(IntrinsicKind::AtomicFetchAdd, vec![addr, delta])?
            }
            ("sync.wait", [p, off, expected]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                let expected = self.lower_word(expected)?;
                self.intrinsic_unit(IntrinsicKind::SyncWait, vec![addr, expected])
            }
            ("sync.wake_one", [p, off]) => {
                let addr = self.lower_offset_ptr(p, off)?;
                self.intrinsic_unit(IntrinsicKind::SyncWakeOne, vec![addr])
            }
            ("thread.spawn", [f, arg]) => self.lower_thread_spawn(f, arg)?,
            ("thread.join", [t]) => {
                let handle = self.lower_word(t)?;
                self.intrinsic_value(IntrinsicKind::ThreadJoin, vec![handle])?
            }
            ("os.env_len", [key]) => {
                let (ptr, len) = self.lower_slice_expr(key)?;
                self.intrinsic_value(IntrinsicKind::OsEnvLen, vec![ptr, len])?
            }
            ("os.env", [key]) => self.lower_os_env(key)?.0,
            ("os.syscall6", [_, _, _, _, _, _, _]) => {
                let mut words = Vec::with_capacity(args.len());
                for a in args {
                    words.push(match self.aggregate_type_of(a) {
                        Some(Type::Slice(_)) => self.lower_slice_expr(a)?.0,
                        _ => self.lower_word(a)?,
                    });
                }
                self.intrinsic_value(IntrinsicKind::OsSyscall6, words)?
            }
            _ => {
                return Err(format!(
                    "lower: wrong number of arguments ({}) for '{}'",
                    args.len(),
                    callee
                ))
            }
        };
        Ok(Some(value))
    }

    pub(crate) fn lower_mem_slice(
        &mut self,
        type_args: &[Type],
        p: &Expr,
        off: &Expr,
        len: &Expr,
    ) -> Result<(ValueId, ValueId), String> {
        let ty = self.checked_mem_type("mem.slice", type_args)?;
        if self.mod_ctx.layouts.type_size(&ty)? == 0 {
            return Err(format!(
                "lower: E_UNSUPPORTED: mem.slice of zero-sized '{}'",
                ty.display()
            ));
        }
        let ptr = self.lower_offset_ptr(p, off)?;
        let len = self.lower_word(len)?;
        Ok((ptr, len))
    }

    pub(crate) fn lower_os_env(&mut self, key: &Expr) -> Result<(ValueId, ValueId), String> {
        let (ptr, len) = self.lower_slice_expr(key)?;
        match self.emit_intrinsic(
            IntrinsicKind::OsEnv,
            vec![ptr, len],
            Some(IrType::Ptr),
            Some(IrType::I64),
        ) {
            (Some(p), Some(l)) => Ok((p, l)),
            _ => Err("lower: internal: os.env has no result".to_string()),
        }
    }

    pub(crate) fn lower_projection_call(&mut self, expr: &Expr) -> Result<(ValueId, Type), String> {
        let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &expr.kind
        else {
            return Err("lower: internal: projection is not a call".to_string());
        };
        if callee == "mem.place" {
            let [p, off] = args.as_slice() else {
                return Err("lower: mem.place expects 2 args".to_string());
            };
            let ty = self.checked_mem_type(callee, type_args)?;
            return Ok((self.lower_offset_ptr(p, off)?, ty));
        }
        let ty = self
            .types
            .callee(expr)
            .map(|f| f.ret_ty.clone())
            .ok_or_else(|| format!("lower: unknown function '{}'", callee))?;
        match self.lower_user_call(expr, None)? {
            (Some(ptr), None) => Ok((ptr, ty)),
            _ => Err(format!("lower: '{}' is not a projection", callee)),
        }
    }

    pub(crate) fn is_param_rooted(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Var(name) => self
                .vars
                .get(name)
                .is_some_and(|b| b.origin != BorrowOrigin::Local),
            ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) => self.is_param_rooted(base),
            ExprKind::Call { .. } => self.is_projection_expr(expr) && self.roots_outlive_call(expr),
            _ => false,
        }
    }

    fn roots_outlive_call(&self, expr: &Expr) -> bool {
        let ExprKind::Call { callee, args, .. } = &expr.kind else {
            return false;
        };
        let Some(decl) = self.types.callee(expr) else {
            return callee == "mem.place";
        };
        decl.params.iter().zip(args).all(|(p, a)| {
            let by_ref = matches!(p.ownership, Ownership::View | Ownership::Inout)
                && (self.mod_ctx.layouts.is_aggregate_type(&p.ty)
                    || scalar_by_ref(p.ownership, false));
            !by_ref || self.is_param_rooted(a)
        })
    }

    pub(crate) fn lower_projection_return(&mut self, expr: &Expr) -> Result<ValueId, String> {
        let want = self.ret_ast_ty.clone();
        let inout = self.ret_ownership == Ownership::Inout;
        let (ptr, ty) = if matches!(expr.kind, ExprKind::Call { .. }) {
            let allowed = if inout {
                self.mod_ctx.is_inout_projection(self.types, expr)
            } else {
                self.is_projection_expr(expr)
            };
            if !allowed || !self.roots_outlive_call(expr) {
                return Err(escape(expr));
            }
            self.lower_projection_call(expr)?
        } else {
            let (root, fields) = flatten_field_access(expr);
            let ExprKind::Var(name) = &root.kind else {
                return Err(escape(expr));
            };
            if !self.is_param_rooted(root) {
                return Err(escape(expr));
            }
            if inout
                && (fields.is_empty()
                    || !self.vars.get(name).is_some_and(|b| {
                        b.origin == BorrowOrigin::Parameter
                            && b.ownership == Ownership::Inout
                            && self.writable_fields(&b.ty, &fields, true)
                    }))
            {
                return Err(escape(expr));
            }
            self.lower_place(expr)?.ok_or_else(|| escape(expr))?
        };
        if ty != want {
            return Err(format!(
                "lower: E_TYPE_MISMATCH: projection of '{}' cannot return '{}'",
                want.display(),
                ty.display()
            ));
        }
        Ok(ptr)
    }

    fn lower_thread_spawn(&mut self, f: &Expr, arg: &Expr) -> Result<ValueId, String> {
        let ExprKind::Var(name) = &f.kind else {
            return Err(
                "lower: E_THREAD_TARGET: thread.spawn needs a bare function name".to_string(),
            );
        };
        let (target, decl) = self
            .types
            .thread_target(f, name)
            .ok_or_else(|| format!("lower: E_THREAD_TARGET: unknown function '{}'", name))?;
        let scalar = |t: &Type| !self.mod_ctx.layouts.is_aggregate_type(t);
        let param = match decl.params.as_slice() {
            [p] if p.ownership == Ownership::Own
                || p.ownership == Ownership::Copy && scalar(&p.ty) =>
            {
                p.ty.clone()
            }
            _ => {
                return Err(format!(
                    "lower: E_THREAD_TARGET: '{}' must take exactly one `own` or scalar parameter",
                    name
                ))
            }
        };
        if decl.is_extern_c
            || decl.mono_origin.is_some()
            || decl.ret_ownership != Ownership::Copy
            || decl.ret_ty != Type::I64
        {
            return Err(format!(
                "lower: E_THREAD_TARGET: '{}' must be a plain function returning i64",
                name
            ));
        }
        if !self.may_diverge && decl.effects.iter().any(|e| e == "diverge") {
            return Err(format!(
                "lower: E_THREAD_TARGET: spawning '{name}' requires the caller to declare `diverge`"
            ));
        }
        let borrowed = self.is_projection_expr(arg)
            || matches!(&arg.kind, ExprKind::Var(n) if self.vars.get(n).is_some_and(|b| b.borrowed()));
        if borrowed || self.mod_ctx.contains_slice(&param) {
            return Err(format!(
                "lower: E_THREAD_BORROW: '{}' would carry a borrow into another thread",
                arg.to_source()
            ));
        }
        let size = self.mod_ctx.layouts.size_of_type(&param)?;
        let size = self.emit_const_int(size, IrType::I64);
        let cell = self
            .emit_intrinsic(IntrinsicKind::MemAlloc, vec![size], Some(IrType::Ptr), None)
            .0
            .ok_or_else(|| "lower: internal: MemAlloc has no result".to_string())?;
        self.lower_init_at_addr(cell, &param, arg)?;

        let func = self.mod_ctx.helper_id(Helper::Thread(target));
        let fn_ptr = self.alloc_val(IrType::Ptr);
        self.emit(Inst::FuncAddr { dst: fn_ptr, func });
        let handle = self.intrinsic_value(IntrinsicKind::ThreadSpawn, vec![fn_ptr, cell])?;

        let zero = self.emit_const_int(0, IrType::I64);
        let failed = self.emit_binop(IrBinOp::Lt, handle, zero, IrType::Bool);
        let fail_bb = self.new_block();
        let ok_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: failed,
            then_bb: fail_bb,
            then_args: Vec::new(),
            else_bb: ok_bb,
            else_args: Vec::new(),
        });
        self.switch_to(fail_bb);
        self.diverge(IntrinsicKind::Trap, Vec::new());
        self.switch_to(ok_bb);
        Ok(handle)
    }
}

pub(crate) fn lower_trampoline<'a>(
    id: FuncId,
    target: DefId,
    types: &'a BodyTypes<'a>,
    mod_ctx: &'a mut ModuleLowerCtx,
) -> Result<IrFunc, String> {
    let decl = types
        .function(target)
        .ok_or_else(|| "lower: unknown thread function".to_string())?;
    let target = decl.name.as_str();
    let callee = *mod_ctx
        .fn_index
        .get(target)
        .ok_or_else(|| format!("lower: thread function '{}' was not lowered", target))?;
    let ty = decl
        .params
        .first()
        .map(|p| p.ty.clone())
        .ok_or_else(|| format!("lower: thread function '{}' has no parameter", target))?;
    let mut ctx = FnLowerCtx::new(mod_ctx, types, Type::I64, IrRetTy::Scalar(IrType::I64));
    let cell = ctx.alloc_val(IrType::Ptr);
    ctx.params.push(IrParam::Scalar {
        name: "cell".to_string(),
        val: cell,
        ty: IrType::Ptr,
    });
    let arg = if ctx.mod_ctx.layouts.is_aggregate_type(&ty) {
        ctx.load_typed(cell, &ty)?
    } else {
        ctx.emit_load(cell, 0, mem_width_of(&ty), ir_type_of(&ty))
    };
    let size = ctx.mod_ctx.layouts.size_of_type(&ty)?;
    let size = ctx.emit_const_int(size, IrType::I64);
    ctx.intrinsic_unit(IntrinsicKind::MemFree, vec![cell, size]);
    let ret = ctx.alloc_val(IrType::I64);
    ctx.emit(Inst::Call {
        dst: Some(ret),
        dst_len: None,
        callee,
        args: vec![arg],
        sret: None,
    });
    ctx.emit_return(Some(ret), None);
    ctx.finish(
        id,
        thread_fn_name(target),
        false,
        decl.crate_name.clone(),
        false,
    )
}
