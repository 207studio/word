use std::collections::{BTreeMap, BTreeSet, VecDeque};

use word_ast::ast::*;

use crate::ir::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy,
    IrType, IrUnOp, MemWidth, SlotId, StackSlot, StrId, Terminator, ValueId,
};
use crate::layout::{
    build_enum_map, build_scalar_enum_map, eval_program_consts, flatten_field_access,
    infer_effective_let_match_type, infer_effective_let_type, infer_expr_type_with_env,
    resolve_match_arm_binding_type, validate_program_ast, ConstEnv, TypeLayouts,
};

#[derive(Debug, Clone, Copy, Default)]
pub struct LowerOptions {
    pub keep_pub_exports: bool,
}

pub fn lower_program(program: &Program, opts: LowerOptions) -> Result<IrModule, String> {
    validate_program_ast(program)?;
    let layouts = TypeLayouts::build(program)?;
    let mut enums = build_enum_map(program);
    for e in builtin_os_result_enums() {
        let entry = enums.entry(e.name).or_default();
        for v in e.variants {
            entry.entry(v.name).or_insert(v.discriminant);
        }
    }
    let scalar_enums = build_scalar_enum_map(program);
    let consts = eval_program_consts(program, &scalar_enums)?;

    let reachable = collect_reachable_fns(program, &layouts, opts);

    let mut fn_sigs: BTreeMap<String, FnDecl> = BTreeMap::new();
    for f in &program.functions {
        fn_sigs.insert(f.name.clone(), f.clone());
    }

    let mut fn_index: BTreeMap<String, FuncId> = BTreeMap::new();
    for (idx, f) in reachable.iter().enumerate() {
        fn_index.insert(f.name.clone(), FuncId(idx as u32));
    }
    let entry = fn_index.get("main").copied();

    let mut mod_ctx = ModuleLowerCtx {
        layouts,
        consts,
        enums,
        fn_sigs,
        fn_index,
        strings: Vec::new(),
        string_map: BTreeMap::new(),
        used_intrinsics: BTreeSet::new(),
    };

    let mut functions = Vec::with_capacity(reachable.len());
    for (idx, f) in reachable.iter().enumerate() {
        let ir_fn = lower_function(FuncId(idx as u32), f, &mut mod_ctx)?;
        functions.push(ir_fn);
    }

    Ok(IrModule {
        functions,
        fn_index: mod_ctx.fn_index,
        entry,
        strings: mod_ctx.strings,
        layouts: mod_ctx.layouts,
        consts: mod_ctx.consts,
        used_intrinsics: mod_ctx.used_intrinsics,
    })
}

fn collect_reachable_fns<'a>(
    program: &'a Program,
    layouts: &TypeLayouts,
    opts: LowerOptions,
) -> Vec<&'a FnDecl> {
    let fn_map: BTreeMap<&str, &FnDecl> = program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();

    let has_main = fn_map.contains_key("main");
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();

    if opts.keep_pub_exports {
        for f in &program.functions {
            if (f.name == "main" || f.is_pub) && visited.insert(f.name.clone()) {
                queue.push_back(f.name.clone());
            }
        }
    } else if has_main {
        visited.insert("main".to_string());
        queue.push_back("main".to_string());
    } else {
        for f in &program.functions {
            if f.is_pub && visited.insert(f.name.clone()) {
                queue.push_back(f.name.clone());
            }
        }
    }

    while let Some(name) = queue.pop_front() {
        if let Some(f) = fn_map.get(name.as_str()) {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees, layouts);
            for callee in callees {
                if fn_map.contains_key(callee.as_str()) && visited.insert(callee.clone()) {
                    queue.push_back(callee);
                }
            }
        }
    }

    program
        .functions
        .iter()
        .filter(|f| visited.contains(&f.name))
        .collect()
}

fn collect_stmt_callees(stmts: &[Stmt], out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. } => {
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_callees(index, out, layouts);
                collect_expr_callees(value, out, layouts);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(then_body, out, layouts);
                collect_stmt_callees(else_body, out, layouts);
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                collect_expr_callees(scrutinee, out, layouts);
                for arm in arms {
                    if let Some(ref pat) = arm.pattern {
                        collect_expr_callees(pat, out, layouts);
                    }
                    collect_stmt_callees(&arm.body, out, layouts);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(body, out, layouts);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => {
                collect_expr_callees(e, out, layouts);
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn collect_expr_callees(expr: &Expr, out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    match &expr.kind {
        ExprKind::BinOp(_, lhs, rhs) => {
            collect_expr_callees(lhs, out, layouts);
            collect_expr_callees(rhs, out, layouts);
        }
        ExprKind::UnOp(_, inner)
        | ExprKind::FieldAccess(inner, _)
        | ExprKind::ArrayRepeat(inner, _)
        | ExprKind::ArrayRepeatConst(inner, _) => {
            collect_expr_callees(inner, out, layouts);
        }
        ExprKind::Index(arr, idx) => {
            collect_expr_callees(arr, out, layouts);
            collect_expr_callees(idx, out, layouts);
        }
        ExprKind::ArrayLit(elems) => {
            for el in elems {
                collect_expr_callees(el, out, layouts);
            }
        }
        ExprKind::StructLit { name, fields } => {
            for (_, val) in fields {
                collect_expr_callees(val, out, layouts);
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for def in decl.defaults.iter().flatten() {
                    collect_expr_callees(def, out, layouts);
                }
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            collect_expr_callees(p, out, layouts);
        }
        ExprKind::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_expr_callees(a, out, layouts);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::EnumVariant { payload: None, .. }
        | ExprKind::NewResource { .. } => {}
    }
}

struct ModuleLowerCtx {
    layouts: TypeLayouts,
    consts: ConstEnv,
    enums: BTreeMap<String, BTreeMap<String, i64>>,
    fn_sigs: BTreeMap<String, FnDecl>,
    fn_index: BTreeMap<String, FuncId>,
    strings: Vec<String>,
    string_map: BTreeMap<String, StrId>,
    used_intrinsics: BTreeSet<IntrinsicKind>,
}

impl ModuleLowerCtx {
    fn intern_string(&mut self, s: &str) -> StrId {
        if let Some(&id) = self.string_map.get(s) {
            return id;
        }
        let id = StrId(self.strings.len() as u32);
        self.strings.push(s.to_string());
        self.string_map.insert(s.to_string(), id);
        id
    }
}

#[derive(Debug, Clone)]
enum VarBinding {
    Slot { slot: SlotId, ty: Type },
    AggPtr { ptr: ValueId, ty: Type },
}

impl VarBinding {
    fn ty(&self) -> &Type {
        match self {
            VarBinding::Slot { ty, .. } | VarBinding::AggPtr { ty, .. } => ty,
        }
    }
}

struct FnLowerCtx<'a> {
    mod_ctx: &'a mut ModuleLowerCtx,
    ret_ast_ty: Type,
    ret_ty: IrRetTy,
    params: Vec<IrParam>,
    slots: Vec<StackSlot>,
    blocks: Vec<BasicBlock>,
    value_types: Vec<IrType>,
    cur_bb: BlockId,
    cur_terminated: bool,
    vars: BTreeMap<String, VarBinding>,
    break_stack: Vec<BlockId>,
}

fn scalar_ir_type(ty: &Type) -> IrType {
    match ty {
        Type::U8 => IrType::U8,
        Type::Bool => IrType::Bool,
        Type::Unit => IrType::Unit,
        _ => IrType::I64,
    }
}

fn ir_ret_ty(layouts: &TypeLayouts, ty: &Type) -> Result<IrRetTy, String> {
    if *ty == Type::Unit {
        Ok(IrRetTy::Unit)
    } else if matches!(ty, Type::Slice(_)) {
        Ok(IrRetTy::Slice)
    } else if layouts.is_aggregate_type(ty) {
        let size = layouts.type_size(ty)?;
        Ok(IrRetTy::SRet(size))
    } else {
        Ok(IrRetTy::Scalar(scalar_ir_type(ty)))
    }
}

fn type_size_align(layouts: &TypeLayouts, ty: &Type) -> Result<(i32, i32), String> {
    match ty {
        Type::U8 => Ok((1, 1)),
        Type::I64 | Type::Bool | Type::Unit | Type::Resource { .. } => Ok((8, 8)),
        Type::Enum(ename) => {
            if let Some(el) = layouts.enums.get(ename) {
                Ok((el.total_size, el.align))
            } else {
                Ok((8, 8))
            }
        }
        Type::Slice(_) => Ok((16, 8)),
        Type::NamedArray(_, name) => Err(format!(
            "lower: unresolved NamedArray length constant '{}'",
            name
        )),
        Type::Array(elem, n) => {
            let (esize, ealign) = type_size_align(layouts, elem)?;
            let n_i32 = i32::try_from(*n)
                .map_err(|_| "lower: array length exceeds i32::MAX".to_string())?;
            let total = esize
                .checked_mul(n_i32)
                .ok_or_else(|| "lower: array byte size overflow".to_string())?;
            Ok((total, ealign))
        }
        Type::Struct(sname) => layouts
            .structs
            .get(sname)
            .map(|l| (l.size, l.align))
            .ok_or_else(|| format!("lower: unknown struct '{}'", sname)),
    }
}

fn lower_function(id: FuncId, f: &FnDecl, mod_ctx: &mut ModuleLowerCtx) -> Result<IrFunc, String> {
    let ret_ty = ir_ret_ty(&mod_ctx.layouts, &f.ret_ty)?;
    let entry_bb = BasicBlock {
        id: BlockId(0),
        params: Vec::new(),
        insts: Vec::new(),
        term: Terminator::Unreachable,
    };

    let mut ctx = FnLowerCtx {
        mod_ctx,
        ret_ast_ty: f.ret_ty.clone(),
        ret_ty,
        params: Vec::with_capacity(f.params.len()),
        slots: Vec::new(),
        blocks: vec![entry_bb],
        value_types: Vec::new(),
        cur_bb: BlockId(0),
        cur_terminated: false,
        vars: BTreeMap::new(),
        break_stack: Vec::new(),
    };

    for p in &f.params {
        if matches!(p.ty, Type::Slice(_)) {
            let ptr = ctx.alloc_val(IrType::Ptr);
            let len = ctx.alloc_val(IrType::I64);
            ctx.params.push(IrParam::Slice {
                name: p.name.clone(),
                ptr,
                len,
            });
            let slot = ctx.alloc_slot(16, 8);
            let addr = ctx.emit_slot_addr(slot);
            ctx.emit_store(addr, 0, ptr, MemWidth::I64);
            ctx.emit_store(addr, 8, len, MemWidth::I64);
            ctx.vars.insert(
                p.name.clone(),
                VarBinding::Slot {
                    slot,
                    ty: p.ty.clone(),
                },
            );
        } else if ctx.mod_ctx.layouts.is_aggregate_type(&p.ty) {
            let size = ctx.mod_ctx.layouts.type_size(&p.ty)?;
            let ptr = ctx.alloc_val(IrType::Ptr);
            ctx.params.push(IrParam::AggPtr {
                name: p.name.clone(),
                ptr,
                size,
            });
            ctx.vars.insert(
                p.name.clone(),
                VarBinding::AggPtr {
                    ptr,
                    ty: p.ty.clone(),
                },
            );
        } else {
            let ir_ty = scalar_ir_type(&p.ty);
            let val = ctx.alloc_val(ir_ty);
            ctx.params.push(IrParam::Scalar {
                name: p.name.clone(),
                val,
                ty: ir_ty,
            });
            let slot = ctx.alloc_slot(8, 8);
            let addr = ctx.emit_slot_addr(slot);
            if p.ty == Type::U8 {
                let masked = ctx.emit_mask_u8(val);
                ctx.emit_store(addr, 0, masked, MemWidth::U8);
            } else {
                ctx.emit_store(addr, 0, val, MemWidth::I64);
            }
            ctx.vars.insert(
                p.name.clone(),
                VarBinding::Slot {
                    slot,
                    ty: p.ty.clone(),
                },
            );
        }
    }

    ctx.lower_stmts(&f.body)?;

    if !ctx.cur_terminated {
        match ctx.ret_ty {
            IrRetTy::Unit => {
                ctx.terminate(Terminator::Return {
                    val: None,
                    len: None,
                });
            }
            IrRetTy::Scalar(ir_ty) => {
                let zero = ctx.emit_const_int(0, ir_ty);
                ctx.terminate(Terminator::Return {
                    val: Some(zero),
                    len: None,
                });
            }
            IrRetTy::Slice => {
                let ptr = ctx.emit_const_int(0, IrType::Ptr);
                let len = ctx.emit_const_int(0, IrType::I64);
                ctx.terminate(Terminator::Return {
                    val: Some(ptr),
                    len: Some(len),
                });
            }
            IrRetTy::SRet(size) => {
                let sret = ctx.emit_sret_addr();
                if size > 0 {
                    ctx.emit(Inst::MemZero { dst: sret, size });
                }
                ctx.terminate(Terminator::Return {
                    val: None,
                    len: None,
                });
            }
        }
    }

    Ok(IrFunc {
        id,
        name: f.name.clone(),
        is_pub: f.is_pub,
        crate_name: f.crate_name.clone(),
        params: ctx.params,
        ret_ty: ctx.ret_ty,
        slots: ctx.slots,
        blocks: ctx.blocks,
        value_types: ctx.value_types,
        leaf_const_ret: None,
    })
}

impl<'a> FnLowerCtx<'a> {
    fn alloc_val(&mut self, ty: IrType) -> ValueId {
        let id = ValueId(self.value_types.len() as u32);
        self.value_types.push(ty);
        id
    }

    fn val_type(&self, v: ValueId) -> IrType {
        self.value_types[v.0 as usize]
    }

    fn alloc_slot(&mut self, size: i32, align: i32) -> SlotId {
        let id = SlotId(self.slots.len() as u32);
        self.slots.push(StackSlot {
            id,
            size: size.max(1),
            align: align.max(1),
        });
        id
    }

    fn alloc_slot_for_type(&mut self, ty: &Type) -> Result<SlotId, String> {
        if matches!(ty, Type::Slice(_)) {
            Ok(self.alloc_slot(16, 8))
        } else if self.mod_ctx.layouts.is_aggregate_type(ty) {
            let (sz, align) = type_size_align(&self.mod_ctx.layouts, ty)?;
            Ok(self.alloc_slot(sz, align))
        } else {
            Ok(self.alloc_slot(8, 8))
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            id,
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    fn new_block_with_params(&mut self, param_tys: &[IrType]) -> (BlockId, Vec<ValueId>) {
        let id = BlockId(self.blocks.len() as u32);
        let mut params = Vec::with_capacity(param_tys.len());
        let mut vals = Vec::with_capacity(param_tys.len());
        for &ty in param_tys {
            let v = self.alloc_val(ty);
            params.push((v, ty));
            vals.push(v);
        }
        self.blocks.push(BasicBlock {
            id,
            params,
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        (id, vals)
    }

    fn switch_to(&mut self, bb: BlockId) {
        self.cur_bb = bb;
        self.cur_terminated = false;
    }

    fn emit(&mut self, inst: Inst) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].insts.push(inst);
        }
    }

    fn terminate(&mut self, term: Terminator) {
        if !self.cur_terminated {
            self.blocks[self.cur_bb.0 as usize].term = term;
            self.cur_terminated = true;
        }
    }

    fn set_block_term(&mut self, bb: BlockId, term: Terminator) {
        self.blocks[bb.0 as usize].term = term;
    }

    fn emit_const_int(&mut self, val: i64, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::ConstInt { dst, val, ty });
        dst
    }

    fn emit_str_ptr(&mut self, s: &str) -> ValueId {
        let str_id = self.mod_ctx.intern_string(s);
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::StrPtr { dst, str_id });
        dst
    }

    fn emit_slot_addr(&mut self, slot: SlotId) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SlotAddr { dst, slot });
        dst
    }

    fn emit_sret_addr(&mut self) -> ValueId {
        let dst = self.alloc_val(IrType::Ptr);
        self.emit(Inst::SRetAddr { dst });
        dst
    }

    fn emit_binop(&mut self, op: IrBinOp, lhs: ValueId, rhs: ValueId, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::BinOp { dst, op, lhs, rhs });
        dst
    }

    fn emit_unop(&mut self, op: IrUnOp, val: ValueId, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::UnOp { dst, op, val });
        dst
    }

    fn emit_mask_u8(&mut self, val: ValueId) -> ValueId {
        let dst = self.alloc_val(IrType::U8);
        self.emit(Inst::MaskU8 { dst, val });
        dst
    }

    fn emit_load(&mut self, addr: ValueId, offset: i32, width: MemWidth, ty: IrType) -> ValueId {
        let dst = self.alloc_val(ty);
        self.emit(Inst::Load {
            dst,
            addr,
            offset,
            width,
        });
        dst
    }

    fn emit_store(&mut self, addr: ValueId, offset: i32, val: ValueId, width: MemWidth) {
        self.emit(Inst::Store {
            addr,
            offset,
            val,
            width,
        });
    }

    fn emit_intrinsic(
        &mut self,
        kind: IntrinsicKind,
        args: Vec<ValueId>,
        dst_ty: Option<IrType>,
        dst_len_ty: Option<IrType>,
    ) -> (Option<ValueId>, Option<ValueId>) {
        self.mod_ctx.used_intrinsics.insert(kind);
        let dst = dst_ty.map(|t| self.alloc_val(t));
        let dst_len = dst_len_ty.map(|t| self.alloc_val(t));
        self.emit(Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        });
        (dst, dst_len)
    }

    fn add_const_offset(&mut self, base: ValueId, offset: i32) -> ValueId {
        if offset == 0 {
            base
        } else {
            let off_val = self.emit_const_int(offset as i64, IrType::I64);
            self.emit_binop(IrBinOp::Add, base, off_val, IrType::Ptr)
        }
    }

    fn offset_ptr_scaled(&mut self, base: ValueId, idx: ValueId, stride: i32) -> ValueId {
        let byte_off = if stride == 1 {
            idx
        } else {
            let s = self.emit_const_int(stride as i64, IrType::I64);
            self.emit_binop(IrBinOp::Mul, idx, s, IrType::I64)
        };
        self.emit_binop(IrBinOp::Add, base, byte_off, IrType::Ptr)
    }

    fn ensure_bool(&mut self, val: ValueId) -> ValueId {
        if self.val_type(val) == IrType::Bool {
            val
        } else {
            let zero = self.emit_const_int(0, IrType::I64);
            self.emit_binop(IrBinOp::Ne, val, zero, IrType::Bool)
        }
    }

    fn var_types_map(&self) -> BTreeMap<String, Type> {
        self.vars
            .iter()
            .map(|(k, v)| (k.clone(), v.ty().clone()))
            .collect()
    }

    fn resolve_str_literal(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.clone()),
            ExprKind::Var(name) if !self.vars.contains_key(name) => {
                self.mod_ctx.consts.get_str(name).map(|s| s.to_string())
            }
            _ => None,
        }
    }

    fn try_const_i64(&self, expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Bool(b) => Some(if *b { 1 } else { 0 }),
            ExprKind::Var(name) if !self.vars.contains_key(name) => {
                self.mod_ctx.consts.get_i64(name)
            }
            _ => None,
        }
    }

    fn infer_expr_type(&self, expr: &Expr) -> Option<Type> {
        if let ExprKind::Call { callee, args } = &expr.kind {
            match callee.as_str() {
                "slice.subslice" => {
                    return args.first().and_then(|a| self.infer_expr_type(a));
                }
                "slice.get" => {
                    return match args.first().and_then(|a| self.infer_expr_type(a)) {
                        Some(Type::Slice(elem)) => Some(*elem),
                        _ => None,
                    };
                }
                "slice.set" | "mem.free" | "hw.out" => return Some(Type::Unit),
                "clock.now_ns" | "os.argc" | "mem.alloc" | "hw.in" | "io.write_str"
                | "io.write_slice" | "io.write" | "io.print" | "io.println" | "io.print_i64" => {
                    return Some(Type::I64);
                }
                _ => {}
            }
        }
        let var_tys = self.var_types_map();
        infer_expr_type_with_env(
            expr,
            &self.mod_ctx.fn_sigs,
            &var_tys,
            &self.mod_ctx.layouts,
            &self.mod_ctx.consts,
        )
    }

    fn infer_let_type(&self, declared_ty: &Type, value: &Expr) -> Type {
        if *declared_ty != Type::I64 {
            return declared_ty.clone();
        }
        if let Some(ty) = self.infer_expr_type(value) {
            if matches!(
                ty,
                Type::Struct(_)
                    | Type::Enum(_)
                    | Type::Slice(_)
                    | Type::Bool
                    | Type::U8
                    | Type::Array(_, _)
                    | Type::Resource { .. }
            ) {
                return ty;
            }
        }
        let var_tys = self.var_types_map();
        infer_effective_let_type(
            declared_ty,
            value,
            &self.mod_ctx.fn_sigs,
            &var_tys,
            &self.mod_ctx.layouts,
            &self.mod_ctx.consts,
        )
    }

    fn infer_let_match_type(&self, declared_ty: &Type, arms: &[MatchArm]) -> Type {
        if *declared_ty != Type::I64 {
            return declared_ty.clone();
        }
        let var_tys = self.var_types_map();
        let base = infer_effective_let_match_type(
            declared_ty,
            arms,
            &self.mod_ctx.fn_sigs,
            &var_tys,
            &self.mod_ctx.layouts,
            &self.mod_ctx.consts,
        );
        if base != Type::I64 {
            return base;
        }
        for arm in arms {
            if let Some((last, _)) = arm.body.split_last() {
                if let StmtKind::Expr(val) = &last.kind {
                    let eff = self.infer_let_type(declared_ty, val);
                    if eff != Type::I64 {
                        return eff;
                    }
                }
            }
        }
        base
    }

    fn var_addr(&mut self, name: &str) -> Result<ValueId, String> {
        match self.vars.get(name).cloned() {
            Some(VarBinding::Slot { slot, .. }) => Ok(self.emit_slot_addr(slot)),
            Some(VarBinding::AggPtr { ptr, .. }) => Ok(ptr),
            None => Err(format!("lower: unknown variable '{}'", name)),
        }
    }

    fn lower_stmts(&mut self, stmts: &[Stmt]) -> Result<(), String> {
        for stmt in stmts {
            if self.cur_terminated {
                break;
            }
            self.lower_stmt(stmt)?;
        }
        Ok(())
    }

    fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), String> {
        match &stmt.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let eff_ty = self.infer_let_type(ty, value);
                let slot = self.alloc_slot_for_type(&eff_ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, &eff_ty, value)?;
                self.vars
                    .insert(name.clone(), VarBinding::Slot { slot, ty: eff_ty });
            }
            StmtKind::LetMatch {
                name,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                let eff_ty = self.infer_let_match_type(ty, arms);
                let target_slot = self.alloc_slot_for_type(&eff_ty)?;
                self.lower_match_common(scrutinee, arms, Some((target_slot, &eff_ty)))?;
                self.vars.insert(
                    name.clone(),
                    VarBinding::Slot {
                        slot: target_slot,
                        ty: eff_ty,
                    },
                );
            }
            StmtKind::Assign { name, value } => {
                let binding = self
                    .vars
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("lower: assign to unknown variable '{}'", name))?;
                let var_ty = binding.ty().clone();
                if matches!(var_ty, Type::Slice(_)) {
                    let (ptr, len) = self.lower_slice_expr(value)?;
                    let addr = self.var_addr(name)?;
                    self.emit_store(addr, 0, ptr, MemWidth::I64);
                    self.emit_store(addr, 8, len, MemWidth::I64);
                } else if self.mod_ctx.layouts.is_aggregate_type(&var_ty) {
                    let sz = self.mod_ctx.layouts.type_size(&var_ty)?;
                    let tmp_slot = self.alloc_slot_for_type(&var_ty)?;
                    let tmp_addr = self.emit_slot_addr(tmp_slot);
                    self.lower_init_at_addr(tmp_addr, &var_ty, value)?;
                    let dst_addr = self.var_addr(name)?;
                    if sz > 0 {
                        self.emit(Inst::MemCopy {
                            dst: dst_addr,
                            src: tmp_addr,
                            size: sz,
                        });
                    }
                } else {
                    let val = self.lower_scalar_expr(value)?;
                    let addr = self.var_addr(name)?;
                    if var_ty == Type::U8 {
                        let masked = self.emit_mask_u8(val);
                        self.emit_store(addr, 0, masked, MemWidth::U8);
                    } else if var_ty == Type::Bool {
                        let bval = self.ensure_bool(val);
                        self.emit_store(addr, 0, bval, MemWidth::I64);
                    } else {
                        self.emit_store(addr, 0, val, MemWidth::I64);
                    }
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let base_ty = self
                    .vars
                    .get(target)
                    .map(|b| b.ty().clone())
                    .ok_or_else(|| format!("lower: unknown field-assign target '{}'", target))?;
                let (total_off, final_ty) =
                    self.mod_ctx.layouts.resolve_field_chain(&base_ty, fields)?;
                let base_addr = self.var_addr(target)?;
                let field_addr = self.add_const_offset(base_addr, total_off);
                if self.mod_ctx.layouts.is_aggregate_type(&final_ty) {
                    let sz = self.mod_ctx.layouts.type_size(&final_ty)?;
                    let tmp_slot = self.alloc_slot_for_type(&final_ty)?;
                    let tmp_addr = self.emit_slot_addr(tmp_slot);
                    self.lower_init_at_addr(tmp_addr, &final_ty, value)?;
                    if sz > 0 {
                        self.emit(Inst::MemCopy {
                            dst: field_addr,
                            src: tmp_addr,
                            size: sz,
                        });
                    }
                } else {
                    self.lower_init_at_addr(field_addr, &final_ty, value)?;
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let arr_ty = self
                    .vars
                    .get(array)
                    .map(|b| b.ty().clone())
                    .ok_or_else(|| format!("lower: unknown index-assign target '{}'", array))?;
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => Type::I64,
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let idx_val = self.lower_scalar_expr(index)?;
                let base_ptr = match &arr_ty {
                    Type::Slice(_) => {
                        let slot_addr = self.var_addr(array)?;
                        self.emit_load(slot_addr, 0, MemWidth::I64, IrType::Ptr)
                    }
                    _ => self.var_addr(array)?,
                };
                let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, esize);
                if self.mod_ctx.layouts.is_aggregate_type(&elem_ty) {
                    let tmp_slot = self.alloc_slot_for_type(&elem_ty)?;
                    let tmp_addr = self.emit_slot_addr(tmp_slot);
                    self.lower_init_at_addr(tmp_addr, &elem_ty, value)?;
                    if esize > 0 {
                        self.emit(Inst::MemCopy {
                            dst: elem_addr,
                            src: tmp_addr,
                            size: esize,
                        });
                    }
                } else {
                    self.lower_init_at_addr(elem_addr, &elem_ty, value)?;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let cond_raw = self.lower_scalar_expr(cond)?;
                let cond_bool = self.ensure_bool(cond_raw);
                let saved_vars = self.vars.clone();

                if else_body.is_empty() {
                    let then_bb = self.new_block();
                    let merge_bb = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: cond_bool,
                        then_bb,
                        then_args: Vec::new(),
                        else_bb: merge_bb,
                        else_args: Vec::new(),
                    });

                    self.switch_to(then_bb);
                    self.lower_stmts(then_body)?;
                    if !self.cur_terminated {
                        self.terminate(Terminator::Jump {
                            target: merge_bb,
                            args: Vec::new(),
                        });
                    }
                    self.vars = saved_vars;
                    self.switch_to(merge_bb);
                } else {
                    let then_bb = self.new_block();
                    let else_bb = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: cond_bool,
                        then_bb,
                        then_args: Vec::new(),
                        else_bb,
                        else_args: Vec::new(),
                    });

                    self.switch_to(then_bb);
                    self.lower_stmts(then_body)?;
                    let then_end = (!self.cur_terminated).then_some(self.cur_bb);

                    self.vars = saved_vars.clone();
                    self.switch_to(else_bb);
                    self.lower_stmts(else_body)?;
                    let else_end = (!self.cur_terminated).then_some(self.cur_bb);

                    self.vars = saved_vars;

                    match (then_end, else_end) {
                        (None, None) => {
                            self.cur_terminated = true;
                        }
                        (Some(b), None) | (None, Some(b)) => {
                            self.switch_to(b);
                        }
                        (Some(tb), Some(eb)) => {
                            let merge_bb = self.new_block();
                            self.set_block_term(
                                tb,
                                Terminator::Jump {
                                    target: merge_bb,
                                    args: Vec::new(),
                                },
                            );
                            self.set_block_term(
                                eb,
                                Terminator::Jump {
                                    target: merge_bb,
                                    args: Vec::new(),
                                },
                            );
                            self.switch_to(merge_bb);
                        }
                    }
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                self.lower_match_common(scrutinee, arms, None)?;
            }
            StmtKind::While { cond, body, .. } => {
                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                self.terminate(Terminator::Jump {
                    target: header_bb,
                    args: Vec::new(),
                });

                self.switch_to(header_bb);
                let cond_raw = self.lower_scalar_expr(cond)?;
                let cond_bool = self.ensure_bool(cond_raw);
                self.terminate(Terminator::Branch {
                    cond: cond_bool,
                    then_bb: body_bb,
                    then_args: Vec::new(),
                    else_bb: exit_bb,
                    else_args: Vec::new(),
                });

                let saved_vars = self.vars.clone();
                self.break_stack.push(exit_bb);
                self.switch_to(body_bb);
                self.lower_stmts(body)?;
                if !self.cur_terminated {
                    self.terminate(Terminator::Jump {
                        target: header_bb,
                        args: Vec::new(),
                    });
                }
                self.break_stack.pop();
                self.vars = saved_vars;
                self.switch_to(exit_bb);
            }
            StmtKind::Break => {
                let exit_bb = *self
                    .break_stack
                    .last()
                    .ok_or_else(|| "lower: break outside while loop".to_string())?;
                self.terminate(Terminator::Jump {
                    target: exit_bb,
                    args: Vec::new(),
                });
            }
            StmtKind::Return(expr) => match self.ret_ty {
                IrRetTy::Unit => {
                    if !matches!(expr.kind, ExprKind::Unit) {
                        self.lower_expr_discard(expr)?;
                    }
                    self.terminate(Terminator::Return {
                        val: None,
                        len: None,
                    });
                }
                IrRetTy::Scalar(expected_ty) => {
                    let mut val = self.lower_scalar_expr(expr)?;
                    if self.ret_ast_ty == Type::U8 {
                        val = self.emit_mask_u8(val);
                    } else if expected_ty == IrType::Bool {
                        val = self.ensure_bool(val);
                    }
                    self.terminate(Terminator::Return {
                        val: Some(val),
                        len: None,
                    });
                }
                IrRetTy::Slice => {
                    let (ptr, len) = self.lower_slice_expr(expr)?;
                    self.terminate(Terminator::Return {
                        val: Some(ptr),
                        len: Some(len),
                    });
                }
                IrRetTy::SRet(_) => {
                    let sret_addr = self.emit_sret_addr();
                    let ret_ast_ty = self.ret_ast_ty.clone();
                    self.lower_init_at_addr(sret_addr, &ret_ast_ty, expr)?;
                    self.terminate(Terminator::Return {
                        val: None,
                        len: None,
                    });
                }
            },
            StmtKind::Expr(expr) => {
                self.lower_expr_discard(expr)?;
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
        Ok(())
    }

    fn lower_match_common(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        let_target: Option<(SlotId, &Type)>,
    ) -> Result<(), String> {
        let scrut_ty = self.infer_expr_type(scrutinee);
        let is_payload_scrut = matches!(
            &scrut_ty,
            Some(Type::Enum(ename)) if self.mod_ctx.layouts.is_payload_enum(ename)
        );

        let (scrut_addr_opt, scrut_tag) = if is_payload_scrut {
            let addr = self.lower_agg_addr(scrutinee)?;
            let tag = self.emit_load(addr, 0, MemWidth::I64, IrType::I64);
            (Some(addr), tag)
        } else {
            let tag = self.lower_scalar_expr(scrutinee)?;
            (None, tag)
        };

        let saved_vars = self.vars.clone();
        let mut end_jumps: Vec<BlockId> = Vec::new();
        let mut saw_wildcard = false;

        for arm in arms {
            self.vars = saved_vars.clone();
            if let Some(ref pat) = arm.pattern {
                let pat_tag = self.lower_match_pattern_tag(pat)?;
                let cmp = self.emit_binop(IrBinOp::Eq, scrut_tag, pat_tag, IrType::Bool);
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
                if let Some(scrut_addr) = scrut_addr_opt {
                    self.emit_bind_match_arm_payload(arm, scrut_addr)?;
                }
                self.lower_match_arm_body(&arm.body, let_target)?;
                if !self.cur_terminated {
                    end_jumps.push(self.cur_bb);
                }
                self.switch_to(next_bb);
            } else {
                saw_wildcard = true;
                self.lower_match_arm_body(&arm.body, let_target)?;
                if !self.cur_terminated {
                    end_jumps.push(self.cur_bb);
                }
                break;
            }
        }

        if !saw_wildcard && !self.cur_terminated {
            end_jumps.push(self.cur_bb);
        }

        self.vars = saved_vars;

        match end_jumps.len() {
            0 => {
                self.cur_terminated = true;
            }
            1 => {
                self.switch_to(end_jumps[0]);
            }
            _ => {
                let merge_bb = self.new_block();
                for bb in end_jumps {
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

        Ok(())
    }

    fn lower_match_arm_body(
        &mut self,
        body: &[Stmt],
        let_target: Option<(SlotId, &Type)>,
    ) -> Result<(), String> {
        if let Some((target_slot, target_ty)) = let_target {
            if let Some((last, prefix)) = body.split_last() {
                self.lower_stmts(prefix)?;
                if self.cur_terminated {
                    return Ok(());
                }
                if let StmtKind::Expr(val) = &last.kind {
                    let target_addr = self.emit_slot_addr(target_slot);
                    self.lower_init_at_addr(target_addr, target_ty, val)?;
                } else {
                    self.lower_stmt(last)?;
                }
            }
        } else {
            self.lower_stmts(body)?;
        }
        Ok(())
    }

    fn lower_match_pattern_tag(&mut self, pat: &Expr) -> Result<ValueId, String> {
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
        self.lower_scalar_expr(pat)
    }

    fn emit_bind_match_arm_payload(
        &mut self,
        arm: &MatchArm,
        scrut_addr: ValueId,
    ) -> Result<(), String> {
        let Some((bname, bty)) = resolve_match_arm_binding_type(arm, &self.mod_ctx.layouts) else {
            return Ok(());
        };
        let slot = self.alloc_slot_for_type(&bty)?;
        let dst = self.emit_slot_addr(slot);
        match &bty {
            Type::U8 => {
                let v = self.emit_load(scrut_addr, 8, MemWidth::U8, IrType::U8);
                self.emit_store(dst, 0, v, MemWidth::U8);
            }
            Type::Slice(_) => {
                let p = self.emit_load(scrut_addr, 8, MemWidth::I64, IrType::Ptr);
                let l = self.emit_load(scrut_addr, 16, MemWidth::I64, IrType::I64);
                self.emit_store(dst, 0, p, MemWidth::I64);
                self.emit_store(dst, 8, l, MemWidth::I64);
            }
            ty if self.mod_ctx.layouts.is_aggregate_type(ty) => {
                let sz = self.mod_ctx.layouts.type_size(ty)?;
                if sz > 0 {
                    let src = self.add_const_offset(scrut_addr, 8);
                    self.emit(Inst::MemCopy { dst, src, size: sz });
                }
            }
            _ => {
                let ir_ty = scalar_ir_type(&bty);
                let v = self.emit_load(scrut_addr, 8, MemWidth::I64, ir_ty);
                self.emit_store(dst, 0, v, MemWidth::I64);
            }
        }
        self.vars.insert(bname, VarBinding::Slot { slot, ty: bty });
        Ok(())
    }

    fn lower_init_at_addr(
        &mut self,
        dest_addr: ValueId,
        ty: &Type,
        value: &Expr,
    ) -> Result<(), String> {
        match ty {
            Type::U8 => {
                let v = self.lower_scalar_expr(value)?;
                let masked = self.emit_mask_u8(v);
                self.emit_store(dest_addr, 0, masked, MemWidth::U8);
                Ok(())
            }
            Type::Slice(_) => {
                let (ptr, len) = self.lower_slice_expr(value)?;
                self.emit_store(dest_addr, 0, ptr, MemWidth::I64);
                self.emit_store(dest_addr, 8, len, MemWidth::I64);
                Ok(())
            }
            Type::Array(elem, len) => {
                let esize = self.mod_ctx.layouts.type_size(elem)?;
                match &value.kind {
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = (i as i32)
                                .checked_mul(esize)
                                .ok_or_else(|| "lower: array offset overflow".to_string())?;
                            let el_addr = self.add_const_offset(dest_addr, off);
                            self.lower_init_at_addr(el_addr, elem, el)?;
                        }
                        if elems.len() < *len {
                            let start = (elems.len() as i32) * esize;
                            let rem = ((*len - elems.len()) as i32) * esize;
                            if rem > 0 {
                                let rem_addr = self.add_const_offset(dest_addr, start);
                                self.emit(Inst::MemZero {
                                    dst: rem_addr,
                                    size: rem,
                                });
                            }
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        self.lower_array_repeat(dest_addr, elem, esize, val_expr, *count)
                    }
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "lower: unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::Call { callee, args } if self.is_user_sret_callee(callee) => {
                        self.lower_user_call(callee, args, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "lower: array byte size overflow".to_string())?;
                        let src_addr = self.lower_agg_addr(value)?;
                        if total > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: total,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Struct(sname) => {
                let layout = self
                    .mod_ctx
                    .layouts
                    .structs
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                let decl = self
                    .mod_ctx
                    .layouts
                    .struct_decls
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown struct '{}'", sname))?;
                match &value.kind {
                    ExprKind::StructLit { fields, .. } => {
                        if layout.fields.is_empty() && layout.size > 0 {
                            self.emit(Inst::MemZero {
                                dst: dest_addr,
                                size: layout.size,
                            });
                            return Ok(());
                        }
                        let mut provided: BTreeMap<&str, &Expr> = BTreeMap::new();
                        for (fname, fval) in fields {
                            provided.insert(fname.as_str(), fval);
                        }
                        for (idx, (fname, foff, fty)) in layout.fields.iter().enumerate() {
                            let val_opt = provided
                                .get(fname.as_str())
                                .copied()
                                .or_else(|| decl.defaults.get(idx).and_then(|d| d.as_ref()));
                            let faddr = self.add_const_offset(dest_addr, *foff);
                            if let Some(fval) = val_opt {
                                self.lower_init_at_addr(faddr, fty, fval)?;
                            } else {
                                let fsize = self.mod_ctx.layouts.type_size(fty)?;
                                if fsize > 0 {
                                    self.emit(Inst::MemZero {
                                        dst: faddr,
                                        size: fsize,
                                    });
                                }
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args } if self.is_user_sret_callee(callee) => {
                        self.lower_user_call(callee, args, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if layout.size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: layout.size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            Type::Enum(ename) if self.mod_ctx.layouts.is_payload_enum(ename) => {
                let elayout = self
                    .mod_ctx
                    .layouts
                    .enums
                    .get(ename)
                    .cloned()
                    .ok_or_else(|| format!("lower: unknown payload enum '{}'", ename))?;
                match &value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                    } => {
                        let (disc, payload_ty_opt) =
                            elayout.variants.get(variant).cloned().ok_or_else(|| {
                                format!("lower: unknown variant {}::{}", enum_name, variant)
                            })?;
                        let payload_area = elayout.total_size - elayout.payload_offset;
                        if payload_area > 0 {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.emit(Inst::MemZero {
                                dst: paddr,
                                size: payload_area,
                            });
                        }
                        let tag = self.emit_const_int(disc, IrType::I64);
                        self.emit_store(dest_addr, 0, tag, MemWidth::I64);
                        if let (Some(p_expr), Some(p_ty)) = (payload, payload_ty_opt) {
                            let paddr = self.add_const_offset(dest_addr, elayout.payload_offset);
                            self.lower_init_at_addr(paddr, &p_ty, p_expr)?;
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args } if self.is_os_result_call(callee) => {
                        self.lower_os_result_call_into(dest_addr, callee, args)
                    }
                    ExprKind::Call { callee, args } if self.is_user_sret_callee(callee) => {
                        self.lower_user_call(callee, args, Some(dest_addr))?;
                        Ok(())
                    }
                    _ => {
                        let src_addr = self.lower_agg_addr(value)?;
                        if elayout.total_size > 0 {
                            self.emit(Inst::MemCopy {
                                dst: dest_addr,
                                src: src_addr,
                                size: elayout.total_size,
                            });
                        }
                        Ok(())
                    }
                }
            }
            _ => {
                let mut v = self.lower_scalar_expr(value)?;
                if *ty == Type::Bool {
                    v = self.ensure_bool(v);
                }
                self.emit_store(dest_addr, 0, v, MemWidth::I64);
                Ok(())
            }
        }
    }

    fn lower_array_repeat(
        &mut self,
        dest_addr: ValueId,
        elem: &Type,
        esize: i32,
        val_expr: &Expr,
        count: usize,
    ) -> Result<(), String> {
        if count == 0 {
            return Ok(());
        }
        let total = esize
            .checked_mul(count as i32)
            .ok_or_else(|| "lower: array repeat byte size overflow".to_string())?;
        if (*elem == Type::U8 || self.mod_ctx.layouts.is_scalar8_type(elem))
            && self.try_const_i64(val_expr) == Some(0)
        {
            if total > 0 {
                self.emit(Inst::MemZero {
                    dst: dest_addr,
                    size: total,
                });
            }
            return Ok(());
        }

        const UNROLL_LIMIT: usize = 8;

        if *elem == Type::U8 {
            let v = self.lower_scalar_expr(val_expr)?;
            let masked = self.emit_mask_u8(v);
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    self.emit_store(dest_addr, i as i32, masked, MemWidth::U8);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, 1);
                    ctx.emit_store(el_addr, 0, masked, MemWidth::U8);
                });
            }
        } else if self.mod_ctx.layouts.is_scalar8_type(elem) {
            let v = self.lower_scalar_expr(val_expr)?;
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    self.emit_store(dest_addr, (i as i32) * 8, v, MemWidth::I64);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, 8);
                    ctx.emit_store(el_addr, 0, v, MemWidth::I64);
                });
            }
        } else if matches!(elem, Type::Slice(_)) {
            let (ptr, len) = self.lower_slice_expr(val_expr)?;
            if count <= UNROLL_LIMIT {
                for i in 0..count {
                    let off = (i as i32) * 16;
                    self.emit_store(dest_addr, off, ptr, MemWidth::I64);
                    self.emit_store(dest_addr, off + 8, len, MemWidth::I64);
                }
            } else {
                self.emit_repeat_loop(0, count, |ctx, idx| {
                    let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, 16);
                    ctx.emit_store(el_addr, 0, ptr, MemWidth::I64);
                    ctx.emit_store(el_addr, 8, len, MemWidth::I64);
                });
            }
        } else {
            self.lower_init_at_addr(dest_addr, elem, val_expr)?;
            if count > 1 && esize > 0 {
                if count <= UNROLL_LIMIT {
                    for i in 1..count {
                        let el_addr = self.add_const_offset(dest_addr, (i as i32) * esize);
                        self.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    }
                } else {
                    self.emit_repeat_loop(1, count, |ctx, idx| {
                        let el_addr = ctx.offset_ptr_scaled(dest_addr, idx, esize);
                        ctx.emit(Inst::MemCopy {
                            dst: el_addr,
                            src: dest_addr,
                            size: esize,
                        });
                    });
                }
            }
        }
        Ok(())
    }

    fn emit_repeat_loop<F>(&mut self, start: usize, end: usize, mut body: F)
    where
        F: FnMut(&mut Self, ValueId),
    {
        let init_idx = self.emit_const_int(start as i64, IrType::I64);
        let (hdr_bb, hdr_params) = self.new_block_with_params(&[IrType::I64]);
        let idx_val = hdr_params[0];
        let body_bb = self.new_block();
        let exit_bb = self.new_block();

        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![init_idx],
        });

        self.switch_to(hdr_bb);
        let limit = self.emit_const_int(end as i64, IrType::I64);
        let cond = self.emit_binop(IrBinOp::Lt, idx_val, limit, IrType::Bool);
        self.terminate(Terminator::Branch {
            cond,
            then_bb: body_bb,
            then_args: Vec::new(),
            else_bb: exit_bb,
            else_args: Vec::new(),
        });

        self.switch_to(body_bb);
        body(self, idx_val);
        let one = self.emit_const_int(1, IrType::I64);
        let next_idx = self.emit_binop(IrBinOp::Add, idx_val, one, IrType::I64);
        self.terminate(Terminator::Jump {
            target: hdr_bb,
            args: vec![next_idx],
        });

        self.switch_to(exit_bb);
    }

    fn is_user_sret_callee(&self, callee: &str) -> bool {
        self.mod_ctx
            .fn_sigs
            .get(callee)
            .is_some_and(|f| self.mod_ctx.layouts.is_aggregate_type(&f.ret_ty))
    }

    fn is_os_result_call(&self, callee: &str) -> bool {
        matches!(
            callee,
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect"
        )
    }

    fn lower_os_result_call_into(
        &mut self,
        dst_addr: ValueId,
        callee: &str,
        args: &[Expr],
    ) -> Result<(), String> {
        let (kind, ir_args) = match callee {
            "fs.open" => {
                if args.len() != 3 {
                    return Err(format!("lower: fs.open expects 3 args, got {}", args.len()));
                }
                let (path_ptr, path_len) = self.lower_slice_expr(&args[0])?;
                let flags = self.lower_scalar_expr(&args[1])?;
                let mode = self.lower_scalar_expr(&args[2])?;
                (IntrinsicKind::FsOpen, vec![path_ptr, path_len, flags, mode])
            }
            "net.tcp_listen" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_listen expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let port = self.lower_scalar_expr(&args[0])?;
                (IntrinsicKind::NetTcpListen, vec![port])
            }
            "net.tcp_accept" => {
                if args.len() != 1 {
                    return Err(format!(
                        "lower: net.tcp_accept expects 1 arg, got {}",
                        args.len()
                    ));
                }
                let lfd = self.lower_scalar_expr(&args[0])?;
                (IntrinsicKind::NetTcpAccept, vec![lfd])
            }
            "net.tcp_connect" => {
                if args.len() != 2 {
                    return Err(format!(
                        "lower: net.tcp_connect expects 2 args, got {}",
                        args.len()
                    ));
                }
                let ip = self.lower_scalar_expr(&args[0])?;
                let port = self.lower_scalar_expr(&args[1])?;
                (IntrinsicKind::NetTcpConnect, vec![ip, port])
            }
            _ => {
                return Err(format!("lower: unexpected OS result call '{}'", callee));
            }
        };

        let (raw_fd_opt, _) = self.emit_intrinsic(kind, ir_args, Some(IrType::I64), None);
        let raw_fd = raw_fd_opt.unwrap();

        let zero = self.emit_const_int(0, IrType::I64);
        let is_ok = self.emit_binop(IrBinOp::Ge, raw_fd, zero, IrType::Bool);

        let then_bb = self.new_block();
        let else_bb = self.new_block();
        let merge_bb = self.new_block();

        self.terminate(Terminator::Branch {
            cond: is_ok,
            then_bb,
            then_args: Vec::new(),
            else_bb,
            else_args: Vec::new(),
        });

        self.switch_to(then_bb);
        let ok_tag = self.emit_const_int(0, IrType::I64);
        self.emit_store(dst_addr, 0, ok_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(else_bb);
        let err_tag = self.emit_const_int(1, IrType::I64);
        self.emit_store(dst_addr, 0, err_tag, MemWidth::I64);
        self.emit_store(dst_addr, 8, raw_fd, MemWidth::I64);
        self.terminate(Terminator::Jump {
            target: merge_bb,
            args: Vec::new(),
        });

        self.switch_to(merge_bb);
        Ok(())
    }

    fn lower_indexable_base(&mut self, expr: &Expr, arr_ty: &Type) -> Result<ValueId, String> {
        match arr_ty {
            Type::Slice(_) => {
                let (ptr, _) = self.lower_slice_expr(expr)?;
                Ok(ptr)
            }
            _ => self.lower_agg_addr(expr),
        }
    }

    fn lower_agg_addr(&mut self, expr: &Expr) -> Result<ValueId, String> {
        match &expr.kind {
            ExprKind::Var(name) => self.var_addr(name),
            ExprKind::StructLit { name, .. } => {
                let ty = Type::Struct(name.clone());
                let slot = self.alloc_slot_for_type(&ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, &ty, expr)?;
                Ok(addr)
            }
            ExprKind::EnumVariant { enum_name, .. }
                if self.mod_ctx.layouts.is_payload_enum(enum_name) =>
            {
                let ty = Type::Enum(enum_name.clone());
                let slot = self.alloc_slot_for_type(&ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, &ty, expr)?;
                Ok(addr)
            }
            ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {
                let arr_ty = self.infer_expr_type(expr).ok_or_else(|| {
                    "lower: cannot infer array type for aggregate literal".to_string()
                })?;
                let slot = self.alloc_slot_for_type(&arr_ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_init_at_addr(addr, &arr_ty, expr)?;
                Ok(addr)
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root).ok_or_else(|| {
                    "lower: cannot infer base type of aggregate field access".to_string()
                })?;
                let (total_off, _) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                let root_addr = self.lower_agg_addr(root)?;
                Ok(self.add_const_offset(root_addr, total_off))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.infer_expr_type(arr).ok_or_else(|| {
                    "lower: cannot infer indexable type for aggregate index".to_string()
                })?;
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => {
                        return Err(format!(
                            "lower: cannot index non-indexable type '{}'",
                            arr_ty.display()
                        ));
                    }
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_scalar_expr(idx)?;
                Ok(self.offset_ptr_scaled(base_ptr, idx_val, esize))
            }
            ExprKind::Call { callee, args } if self.is_os_result_call(callee) => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                Ok(addr)
            }
            ExprKind::Call { callee, args } if callee == "slice.get" && args.len() == 2 => {
                let elem_ty = match self.infer_expr_type(&args[0]) {
                    Some(Type::Slice(e)) => *e,
                    _ => return Err("lower: slice.get expects a Slice".to_string()),
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (s_ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx_val = self.lower_scalar_expr(&args[1])?;
                Ok(self.offset_ptr_scaled(s_ptr, idx_val, esize))
            }
            ExprKind::Call { callee, args } => {
                let ret_ty = self
                    .mod_ctx
                    .fn_sigs
                    .get(callee)
                    .map(|f| f.ret_ty.clone())
                    .ok_or_else(|| format!("lower: unknown aggregate callee '{}'", callee))?;
                let slot = self.alloc_slot_for_type(&ret_ty)?;
                let addr = self.emit_slot_addr(slot);
                self.lower_user_call(callee, args, Some(addr))?;
                Ok(addr)
            }
            _ => self.lower_scalar_expr(expr),
        }
    }

    fn lower_slice_expr(&mut self, expr: &Expr) -> Result<(ValueId, ValueId), String> {
        if let Some(s) = self.resolve_str_literal(expr) {
            let ptr = self.emit_str_ptr(&s);
            let len = self.emit_const_int(s.len() as i64, IrType::I64);
            return Ok((ptr, len));
        }

        match &expr.kind {
            ExprKind::ArrayLit(elems) if elems.is_empty() => {
                let ptr = self.emit_const_int(0, IrType::Ptr);
                let len = self.emit_const_int(0, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Var(name) => {
                let addr = self.var_addr(name)?;
                let ptr = self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self.infer_expr_type(root).ok_or_else(|| {
                    "lower: cannot infer base type of slice field access".to_string()
                })?;
                let (total_off, final_ty) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "lower: expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                let root_addr = self.lower_agg_addr(root)?;
                let field_addr = self.add_const_offset(root_addr, total_off);
                let ptr = self.emit_load(field_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(field_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self
                    .infer_expr_type(arr)
                    .ok_or_else(|| "lower: cannot infer array type for slice index".to_string())?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_scalar_expr(idx)?;
                let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, 16);
                let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                Ok((ptr, len))
            }
            ExprKind::Call { callee, args } => match callee.as_str() {
                "slice.from_str" if args.len() == 1 => {
                    if let Some(s) = self.resolve_str_literal(&args[0]) {
                        let ptr = self.emit_str_ptr(&s);
                        let len = self.emit_const_int(s.len() as i64, IrType::I64);
                        Ok((ptr, len))
                    } else {
                        self.lower_slice_expr(&args[0])
                    }
                }
                "slice.from_buf" if args.len() == 3 => {
                    let buf_ptr = self.lower_scalar_expr(&args[0])?;
                    let off = self.lower_scalar_expr(&args[1])?;
                    let len = self.lower_scalar_expr(&args[2])?;
                    let ptr = self.emit_binop(IrBinOp::Add, buf_ptr, off, IrType::Ptr);
                    Ok((ptr, len))
                }
                "slice.from_array" if args.len() == 3 => {
                    let arr_ty = self.infer_expr_type(&args[0]).ok_or_else(|| {
                        "lower: slice.from_array requires array/slice".to_string()
                    })?;
                    let esize = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => {
                            self.mod_ctx.layouts.type_size(elem)?
                        }
                        _ => {
                            return Err(format!(
                                "lower: slice.from_array expects array/slice, got '{}'",
                                arr_ty.display()
                            ));
                        }
                    };
                    let base_ptr = self.lower_indexable_base(&args[0], &arr_ty)?;
                    let start = self.lower_scalar_expr(&args[1])?;
                    let len = self.lower_scalar_expr(&args[2])?;
                    let ptr = self.offset_ptr_scaled(base_ptr, start, esize);
                    Ok((ptr, len))
                }
                "slice.sub" | "slice.subslice" if args.len() == 3 => {
                    let esize = match self.infer_expr_type(&args[0]) {
                        Some(Type::Slice(elem)) => self.mod_ctx.layouts.type_size(&elem)?,
                        _ => 1,
                    };
                    let (s_ptr, _s_len) = self.lower_slice_expr(&args[0])?;
                    let lo = self.lower_scalar_expr(&args[1])?;
                    let hi = self.lower_scalar_expr(&args[2])?;
                    let new_len = self.emit_binop(IrBinOp::Sub, hi, lo, IrType::I64);
                    let new_ptr = self.offset_ptr_scaled(s_ptr, lo, esize);
                    Ok((new_ptr, new_len))
                }
                "slice.get" if args.len() == 2 => {
                    let (s_ptr, _) = self.lower_slice_expr(&args[0])?;
                    let idx_val = self.lower_scalar_expr(&args[1])?;
                    let elem_addr = self.offset_ptr_scaled(s_ptr, idx_val, 16);
                    let ptr = self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr);
                    let len = self.emit_load(elem_addr, 8, MemWidth::I64, IrType::I64);
                    Ok((ptr, len))
                }
                "os.argv" if args.len() == 1 => {
                    let idx = self.lower_scalar_expr(&args[0])?;
                    let (ptr_opt, len_opt) = self.emit_intrinsic(
                        IntrinsicKind::OsArgv,
                        vec![idx],
                        Some(IrType::Ptr),
                        Some(IrType::I64),
                    );
                    Ok((ptr_opt.unwrap(), len_opt.unwrap()))
                }
                _ => {
                    let (dst, dst_len) = self.lower_user_call(callee, args, None)?;
                    match (dst, dst_len) {
                        (Some(p), Some(l)) => Ok((p, l)),
                        _ => Err(format!("lower: call '{}' does not return a Slice", callee)),
                    }
                }
            },
            _ => Err(format!(
                "lower: unsupported slice expression '{}'",
                expr.to_source()
            )),
        }
    }

    fn lower_expr_discard(&mut self, expr: &Expr) -> Result<(), String> {
        if let ExprKind::Call { callee, args } = &expr.kind {
            if self.is_os_result_call(callee) {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                return Ok(());
            }
            if let Some(f) = self.mod_ctx.fn_sigs.get(callee).cloned() {
                if self.mod_ctx.layouts.is_aggregate_type(&f.ret_ty) {
                    let slot = self.alloc_slot_for_type(&f.ret_ty)?;
                    let addr = self.emit_slot_addr(slot);
                    self.lower_user_call(callee, args, Some(addr))?;
                    return Ok(());
                } else if matches!(f.ret_ty, Type::Slice(_)) {
                    let _ = self.lower_user_call(callee, args, None)?;
                    return Ok(());
                } else if f.ret_ty == Type::Unit {
                    let _ = self.lower_user_call(callee, args, None)?;
                    return Ok(());
                }
            }
        }
        if matches!(self.infer_expr_type(expr), Some(Type::Slice(_))) {
            let _ = self.lower_slice_expr(expr)?;
            return Ok(());
        }
        if let Some(ty) = self.infer_expr_type(expr) {
            if self.mod_ctx.layouts.is_aggregate_type(&ty) {
                let _ = self.lower_agg_addr(expr)?;
                return Ok(());
            }
        }
        let _ = self.lower_scalar_expr(expr)?;
        Ok(())
    }

    fn lower_scalar_expr(&mut self, expr: &Expr) -> Result<ValueId, String> {
        match &expr.kind {
            ExprKind::Int(n) => Ok(self.emit_const_int(*n, IrType::I64)),
            ExprKind::Bool(b) => Ok(self.emit_const_int(if *b { 1 } else { 0 }, IrType::Bool)),
            ExprKind::Unit => Ok(self.emit_const_int(0, IrType::Unit)),
            ExprKind::NewResource { .. } => Ok(self.emit_const_int(0, IrType::I64)),
            ExprKind::Str(s) => Ok(self.emit_str_ptr(s)),
            ExprKind::Var(name) => {
                if let Some(binding) = self.vars.get(name).cloned() {
                    match binding {
                        VarBinding::Slot { slot, ty } => {
                            let addr = self.emit_slot_addr(slot);
                            if ty == Type::U8 {
                                Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8))
                            } else if matches!(ty, Type::Slice(_)) {
                                Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::Ptr))
                            } else if self.mod_ctx.layouts.is_aggregate_type(&ty) {
                                Ok(addr)
                            } else {
                                let ir_ty = scalar_ir_type(&ty);
                                Ok(self.emit_load(addr, 0, MemWidth::I64, ir_ty))
                            }
                        }
                        VarBinding::AggPtr { ptr, .. } => Ok(ptr),
                    }
                } else if let Some(&b) = self.mod_ctx.consts.bools.get(name) {
                    Ok(self.emit_const_int(if b { 1 } else { 0 }, IrType::Bool))
                } else if let Some(&v) = self.mod_ctx.consts.ints.get(name) {
                    Ok(self.emit_const_int(v, IrType::I64))
                } else if let Some(s) = self.mod_ctx.consts.get_str(name).map(|s| s.to_string()) {
                    Ok(self.emit_str_ptr(&s))
                } else {
                    Err(format!("lower: unknown variable '{}'", name))
                }
            }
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
            ExprKind::UnOp(op, inner) => {
                let v = self.lower_scalar_expr(inner)?;
                match op {
                    UnOp::Neg => Ok(self.emit_unop(IrUnOp::Neg, v, IrType::I64)),
                    UnOp::Not => {
                        let bv = self.ensure_bool(v);
                        Ok(self.emit_unop(IrUnOp::Not, bv, IrType::Bool))
                    }
                }
            }
            ExprKind::BinOp(BinOp::And, lhs, rhs) => {
                let lv = self.lower_scalar_expr(lhs)?;
                let lb = self.ensure_bool(lv);
                let rhs_bb = self.new_block();
                let (merge_bb, params) = self.new_block_with_params(&[IrType::Bool]);
                let false_v = self.emit_const_int(0, IrType::Bool);
                self.terminate(Terminator::Branch {
                    cond: lb,
                    then_bb: rhs_bb,
                    then_args: Vec::new(),
                    else_bb: merge_bb,
                    else_args: vec![false_v],
                });

                self.switch_to(rhs_bb);
                let rv = self.lower_scalar_expr(rhs)?;
                let rb = self.ensure_bool(rv);
                self.terminate(Terminator::Jump {
                    target: merge_bb,
                    args: vec![rb],
                });

                self.switch_to(merge_bb);
                Ok(params[0])
            }
            ExprKind::BinOp(BinOp::Or, lhs, rhs) => {
                let lv = self.lower_scalar_expr(lhs)?;
                let lb = self.ensure_bool(lv);
                let rhs_bb = self.new_block();
                let (merge_bb, params) = self.new_block_with_params(&[IrType::Bool]);
                let true_v = self.emit_const_int(1, IrType::Bool);
                self.terminate(Terminator::Branch {
                    cond: lb,
                    then_bb: merge_bb,
                    then_args: vec![true_v],
                    else_bb: rhs_bb,
                    else_args: Vec::new(),
                });

                self.switch_to(rhs_bb);
                let rv = self.lower_scalar_expr(rhs)?;
                let rb = self.ensure_bool(rv);
                self.terminate(Terminator::Jump {
                    target: merge_bb,
                    args: vec![rb],
                });

                self.switch_to(merge_bb);
                Ok(params[0])
            }
            ExprKind::BinOp(op, lhs, rhs) => {
                let lv = self.lower_scalar_expr(lhs)?;
                let rv = self.lower_scalar_expr(rhs)?;
                let (ir_op, res_ty) = match op {
                    BinOp::Add => (IrBinOp::Add, IrType::I64),
                    BinOp::Sub => (IrBinOp::Sub, IrType::I64),
                    BinOp::Mul => (IrBinOp::Mul, IrType::I64),
                    BinOp::Div => (IrBinOp::Div, IrType::I64),
                    BinOp::Mod => (IrBinOp::Mod, IrType::I64),
                    BinOp::BitAnd => (IrBinOp::BitAnd, IrType::I64),
                    BinOp::BitOr => (IrBinOp::BitOr, IrType::I64),
                    BinOp::BitXor => (IrBinOp::BitXor, IrType::I64),
                    BinOp::Shl => (IrBinOp::Shl, IrType::I64),
                    BinOp::Shr => (IrBinOp::Shr, IrType::I64),
                    BinOp::Eq => (IrBinOp::Eq, IrType::Bool),
                    BinOp::Ne => (IrBinOp::Ne, IrType::Bool),
                    BinOp::Lt => (IrBinOp::Lt, IrType::Bool),
                    BinOp::Le => (IrBinOp::Le, IrType::Bool),
                    BinOp::Gt => (IrBinOp::Gt, IrType::Bool),
                    BinOp::Ge => (IrBinOp::Ge, IrType::Bool),
                    BinOp::And | BinOp::Or => unreachable!(),
                };
                Ok(self.emit_binop(ir_op, lv, rv, res_ty))
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self
                    .infer_expr_type(root)
                    .ok_or_else(|| "lower: cannot infer base type of field access".to_string())?;
                let (total_off, final_ty) = self
                    .mod_ctx
                    .layouts
                    .resolve_field_chain(&root_ty, &fields)?;
                if matches!(root_ty, Type::Slice(_)) {
                    let (ptr, len) = self.lower_slice_expr(root)?;
                    return if total_off == 8 { Ok(len) } else { Ok(ptr) };
                }
                let root_addr = self.lower_agg_addr(root)?;
                if final_ty == Type::U8 {
                    Ok(self.emit_load(root_addr, total_off, MemWidth::U8, IrType::U8))
                } else if self.mod_ctx.layouts.is_scalar8_type(&final_ty) {
                    let ir_ty = scalar_ir_type(&final_ty);
                    Ok(self.emit_load(root_addr, total_off, MemWidth::I64, ir_ty))
                } else if matches!(final_ty, Type::Slice(_)) {
                    Ok(self.emit_load(root_addr, total_off, MemWidth::I64, IrType::Ptr))
                } else {
                    Ok(self.add_const_offset(root_addr, total_off))
                }
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self
                    .infer_expr_type(arr)
                    .unwrap_or_else(|| Type::Array(Box::new(Type::I64), 0));
                let elem_ty = match &arr_ty {
                    Type::Array(e, _) | Type::Slice(e) => (**e).clone(),
                    _ => Type::I64,
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let base_ptr = self.lower_indexable_base(arr, &arr_ty)?;
                let idx_val = self.lower_scalar_expr(idx)?;
                let elem_addr = self.offset_ptr_scaled(base_ptr, idx_val, esize);
                if elem_ty == Type::U8 {
                    Ok(self.emit_load(elem_addr, 0, MemWidth::U8, IrType::U8))
                } else if self.mod_ctx.layouts.is_scalar8_type(&elem_ty) {
                    let ir_ty = scalar_ir_type(&elem_ty);
                    Ok(self.emit_load(elem_addr, 0, MemWidth::I64, ir_ty))
                } else if matches!(elem_ty, Type::Slice(_)) {
                    Ok(self.emit_load(elem_addr, 0, MemWidth::I64, IrType::Ptr))
                } else {
                    Ok(elem_addr)
                }
            }
            ExprKind::StructLit { .. } | ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(_, _) => {
                self.lower_agg_addr(expr)
            }
            ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                "lower: unresolved ArrayRepeatConst length constant '{}'",
                name
            )),
            ExprKind::Call { callee, args } => self.lower_call_expr(expr, callee, args),
        }
    }

    fn lower_call_expr(
        &mut self,
        full_expr: &Expr,
        callee: &str,
        args: &[Expr],
    ) -> Result<ValueId, String> {
        match callee {
            "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                if args.len() == 2 =>
            {
                let lhs = self.lower_scalar_expr(&args[0])?;
                let rhs = self.lower_scalar_expr(&args[1])?;
                let op = match callee {
                    "min" => IrBinOp::Min,
                    "max" => IrBinOp::Max,
                    "sat_sub" => IrBinOp::SatSub,
                    "wrapping_add" => IrBinOp::WrappingAdd,
                    "wrapping_sub" => IrBinOp::WrappingSub,
                    _ => IrBinOp::WrappingMul,
                };
                return Ok(self.emit_binop(op, lhs, rhs, IrType::I64));
            }
            "slice.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                let (_, len) = self.lower_slice_expr(&args[0])?;
                return Ok(len);
            }
            "slice.ptr" if args.len() == 1 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                return Ok(ptr);
            }
            "slice.load_u8" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "slice.load_i64" if args.len() == 2 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "slice.get" if args.len() == 2 => {
                let elem_ty = match self.infer_expr_type(&args[0]) {
                    Some(Type::Slice(e)) => *e,
                    _ => Type::I64,
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                return if elem_ty == Type::U8 {
                    Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8))
                } else if self.mod_ctx.layouts.is_scalar8_type(&elem_ty) {
                    let ir_ty = scalar_ir_type(&elem_ty);
                    Ok(self.emit_load(addr, 0, MemWidth::I64, ir_ty))
                } else {
                    Ok(addr)
                };
            }
            "slice.store_u8" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let val = self.lower_scalar_expr(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.offset_ptr_scaled(ptr, idx, 1);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "slice.store_i64" if args.len() == 3 => {
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let val = self.lower_scalar_expr(&args[2])?;
                let addr = self.offset_ptr_scaled(ptr, idx, 8);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "slice.set" if args.len() == 3 => {
                let elem_ty = match self.infer_expr_type(&args[0]) {
                    Some(Type::Slice(e)) => *e,
                    _ => Type::I64,
                };
                let esize = self.mod_ctx.layouts.type_size(&elem_ty)?;
                let (ptr, _) = self.lower_slice_expr(&args[0])?;
                let idx = self.lower_scalar_expr(&args[1])?;
                let addr = self.offset_ptr_scaled(ptr, idx, esize);
                self.lower_init_at_addr(addr, &elem_ty, &args[2])?;
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "slice.from_str" | "slice.from_buf" | "slice.from_array" | "slice.sub"
            | "slice.subslice" => {
                let (ptr, _) = self.lower_slice_expr(full_expr)?;
                return Ok(ptr);
            }
            "str.ptr" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_str_ptr(&s));
                }
                if matches!(self.infer_expr_type(&args[0]), Some(Type::Slice(_))) {
                    let (ptr, _) = self.lower_slice_expr(&args[0])?;
                    return Ok(ptr);
                }
                return self.lower_scalar_expr(&args[0]);
            }
            "str.len" if args.len() == 1 => {
                if let Some(s) = self.resolve_str_literal(&args[0]) {
                    return Ok(self.emit_const_int(s.len() as i64, IrType::I64));
                }
                if matches!(self.infer_expr_type(&args[0]), Some(Type::Slice(_))) {
                    let (_, len) = self.lower_slice_expr(&args[0])?;
                    return Ok(len);
                }
                return Err(
                    "lower: str.len expects a string literal, const string, or slice".to_string(),
                );
            }
            "mem.alloc" if args.len() == 1 => {
                let size = self.lower_scalar_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::MemAlloc,
                    vec![size],
                    Some(IrType::Ptr),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "mem.free" if args.len() == 2 => {
                let ptr = self.lower_scalar_expr(&args[0])?;
                let size = self.lower_scalar_expr(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::MemFree, vec![ptr, size], None, None);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "mem.load_u8" if args.len() == 2 => {
                let base = self.lower_scalar_expr(&args[0])?;
                let off = self.lower_scalar_expr(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::U8, IrType::U8));
            }
            "mem.load_i64" | "mem.load_u64" if args.len() == 2 => {
                let base = self.lower_scalar_expr(&args[0])?;
                let off = self.lower_scalar_expr(&args[1])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "mem.store_u8" if args.len() == 3 => {
                let base = self.lower_scalar_expr(&args[0])?;
                let off = self.lower_scalar_expr(&args[1])?;
                let val = self.lower_scalar_expr(&args[2])?;
                let masked = self.emit_mask_u8(val);
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, masked, MemWidth::U8);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "mem.store_i64" | "mem.store_u64" if args.len() == 3 => {
                let base = self.lower_scalar_expr(&args[0])?;
                let off = self.lower_scalar_expr(&args[1])?;
                let val = self.lower_scalar_expr(&args[2])?;
                let addr = self.emit_binop(IrBinOp::Add, base, off, IrType::Ptr);
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "io.write_str" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_str" if args.len() == 2 => {
                let ptr = self.lower_scalar_expr(&args[0])?;
                let len = self.lower_scalar_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write_slice" if args.len() == 2 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let (ptr, len) = self.lower_slice_expr(&args[1])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_scalar_expr(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 1 => {
                let val = self.lower_scalar_expr(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::IoWrite, vec![val], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 2 => {
                let ptr = self.lower_scalar_expr(&args[0])?;
                let len = self.lower_scalar_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.write" if args.len() == 3 => {
                let fd_is_stdout = self.try_const_i64(&args[0]) == Some(1);
                if fd_is_stdout {
                    let ptr = self.lower_scalar_expr(&args[1])?;
                    let len = self.lower_scalar_expr(&args[2])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let fd = self.lower_scalar_expr(&args[0])?;
                let ptr = self.lower_scalar_expr(&args[1])?;
                let len = self.lower_scalar_expr(&args[2])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.print_i64" if args.len() == 1 => {
                let val = self.lower_scalar_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintI64,
                    vec![val],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.print" if args.len() == 1 => {
                if self.is_string_or_slice_expr(&args[0]) {
                    let (ptr, len) = self.lower_slice_expr(&args[0])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoWriteStr,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let val = self.lower_scalar_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintI64,
                    vec![val],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.println" if args.is_empty() => {
                let ptr = self.emit_str_ptr("");
                let len = self.emit_const_int(0, IrType::I64);
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintln,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "io.println" if args.len() == 1 => {
                if self.is_string_or_slice_expr(&args[0]) {
                    let (ptr, len) = self.lower_slice_expr(&args[0])?;
                    let (dst, _) = self.emit_intrinsic(
                        IntrinsicKind::IoPrintln,
                        vec![ptr, len],
                        Some(IrType::I64),
                        None,
                    );
                    return Ok(dst.unwrap());
                }
                let val = self.lower_scalar_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::IoPrintI64,
                    vec![val],
                    Some(IrType::I64),
                    None,
                );
                let nl_ptr = self.emit_str_ptr("\n");
                let nl_len = self.emit_const_int(1, IrType::I64);
                self.emit_intrinsic(
                    IntrinsicKind::IoWriteStr,
                    vec![nl_ptr, nl_len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "clock.now_ns" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "os.argc" if args.is_empty() => {
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::OsArgc, Vec::new(), Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "os.argv" if args.len() == 1 => {
                let idx = self.lower_scalar_expr(&args[0])?;
                let (ptr, _) = self.emit_intrinsic(
                    IntrinsicKind::OsArgv,
                    vec![idx],
                    Some(IrType::Ptr),
                    Some(IrType::I64),
                );
                return Ok(ptr.unwrap());
            }
            "os.exec_sh" if args.len() == 1 => {
                let (ptr, len) = self.lower_slice_expr(&args[0])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::OsExecSh,
                    vec![ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.open" | "net.tcp_listen" | "net.tcp_accept" | "net.tcp_connect" => {
                let slot = self.alloc_slot(16, 8);
                let addr = self.emit_slot_addr(slot);
                self.lower_os_result_call_into(addr, callee, args)?;
                return Ok(addr);
            }
            "fs.read" if args.len() == 2 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsRead,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.write" if args.len() == 2 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::FsWrite,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "fs.close" if args.len() == 1 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::FsClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "net.send" if args.len() == 2 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetSend,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.recv" if args.len() == 2 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (ptr, len) = self.lower_slice_expr(&args[1])?;
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::NetRecv,
                    vec![fd, ptr, len],
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            "net.close" if args.len() == 1 => {
                let fd = self.lower_scalar_expr(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::NetClose, vec![fd], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.out" if args.len() == 2 => {
                let port = self.lower_scalar_expr(&args[0])?;
                let val = self.lower_scalar_expr(&args[1])?;
                self.emit_intrinsic(IntrinsicKind::HwOut, vec![port, val], None, None);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "hw.in" if args.len() == 1 => {
                let port = self.lower_scalar_expr(&args[0])?;
                let (dst, _) =
                    self.emit_intrinsic(IntrinsicKind::HwIn, vec![port], Some(IrType::I64), None);
                return Ok(dst.unwrap());
            }
            "hw.mmio_read64" if args.len() == 1 => {
                let addr = self.lower_scalar_expr(&args[0])?;
                return Ok(self.emit_load(addr, 0, MemWidth::I64, IrType::I64));
            }
            "hw.mmio_write64" if args.len() == 2 => {
                let addr = self.lower_scalar_expr(&args[0])?;
                let val = self.lower_scalar_expr(&args[1])?;
                self.emit_store(addr, 0, val, MemWidth::I64);
                return Ok(self.emit_const_int(0, IrType::Unit));
            }
            "hw.rdtsc" if args.is_empty() => {
                let (dst, _) = self.emit_intrinsic(
                    IntrinsicKind::ClockNowNs,
                    Vec::new(),
                    Some(IrType::I64),
                    None,
                );
                return Ok(dst.unwrap());
            }
            _ => {}
        }

        if self.is_user_sret_callee(callee) {
            let ret_ty = self.mod_ctx.fn_sigs[callee].ret_ty.clone();
            let slot = self.alloc_slot_for_type(&ret_ty)?;
            let addr = self.emit_slot_addr(slot);
            self.lower_user_call(callee, args, Some(addr))?;
            Ok(addr)
        } else {
            let (dst, _) = self.lower_user_call(callee, args, None)?;
            match dst {
                Some(v) => Ok(v),
                None => Ok(self.emit_const_int(0, IrType::Unit)),
            }
        }
    }

    fn is_string_or_slice_expr(&self, expr: &Expr) -> bool {
        self.resolve_str_literal(expr).is_some()
            || matches!(self.infer_expr_type(expr), Some(Type::Slice(_)))
    }

    fn lower_user_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        sret: Option<ValueId>,
    ) -> Result<(Option<ValueId>, Option<ValueId>), String> {
        let callee_id = *self
            .mod_ctx
            .fn_index
            .get(callee)
            .ok_or_else(|| format!("lower: unknown function '{}'", callee))?;
        let callee_decl = self
            .mod_ctx
            .fn_sigs
            .get(callee)
            .cloned()
            .ok_or_else(|| format!("lower: missing signature for function '{}'", callee))?;

        if args.len() != callee_decl.params.len() {
            return Err(format!(
                "lower: call to '{}' expects {} args, got {}",
                callee,
                callee_decl.params.len(),
                args.len()
            ));
        }

        let mut ir_args = Vec::with_capacity(args.len());
        for (arg_expr, param) in args.iter().zip(callee_decl.params.iter()) {
            if matches!(param.ty, Type::Slice(_)) {
                let (ptr, len) = self.lower_slice_expr(arg_expr)?;
                ir_args.push(ptr);
                ir_args.push(len);
            } else if self.mod_ctx.layouts.is_aggregate_type(&param.ty) {
                let addr = self.lower_agg_addr(arg_expr)?;
                ir_args.push(addr);
            } else {
                let mut val = self.lower_scalar_expr(arg_expr)?;
                if param.ty == Type::U8 {
                    val = self.emit_mask_u8(val);
                } else if param.ty == Type::Bool {
                    val = self.ensure_bool(val);
                }
                ir_args.push(val);
            }
        }

        let callee_ret = ir_ret_ty(&self.mod_ctx.layouts, &callee_decl.ret_ty)?;
        let (dst, dst_len) = match callee_ret {
            IrRetTy::Unit | IrRetTy::SRet(_) => (None, None),
            IrRetTy::Scalar(ir_ty) => (Some(self.alloc_val(ir_ty)), None),
            IrRetTy::Slice => (
                Some(self.alloc_val(IrType::Ptr)),
                Some(self.alloc_val(IrType::I64)),
            ),
        };

        self.emit(Inst::Call {
            dst,
            dst_len,
            callee: callee_id,
            args: ir_args,
            sret,
        });

        Ok((dst, dst_len))
    }
}
