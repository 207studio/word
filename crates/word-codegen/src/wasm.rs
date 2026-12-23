use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use word_ast::ast::*;

use crate::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, infer_effective_let_match_type,
    infer_effective_let_type, infer_expr_type_with_env, resolve_match_arm_binding_type,
    validate_program_ast, ConstEnv, TypeLayouts,
};

/// Direct zero-dependency WebAssembly 1.0 (.wasm) binary compiler for WORD v2.0.
/// Features:
/// - 100% deterministic BTreeMap/BTreeSet lowering (bit-identical SHA-256 rebuilds)
/// - Dynamic `$sp` stack frame global (Global 0, growing downward from 65536) so nested & recursive
///   calls with local structs/arrays NEVER clobber caller frames!
/// - Optional shadow return global (Global 1 `$ret1`) emitted ONLY when a function returns `Slice<T>`
///   so WASM 1.0 single-return handles 2-word fat pointers `(ptr, len)` with 0 B overhead otherwise!
/// - True short-circuit `&&` / `||` using WASM structured `if (result i64)` blocks
/// - Active Data Section (Section 11) for string literals above stack top
/// - Dead-function tree-shaking + deduplicated Type section for minimal `.wasm` output size
pub struct CodegenWasm {
    fn_indices: BTreeMap<String, u32>,
    fn_map: BTreeMap<String, FnDecl>,
    layouts: TypeLayouts,
    enums: BTreeMap<String, BTreeMap<String, i64>>,
    scalar_enums: BTreeMap<String, BTreeMap<String, i64>>,
    consts: ConstEnv,
    data_buf: Vec<u8>,
    string_offsets: BTreeMap<String, i32>,
}

const WASM_STACK_TOP: i32 = 65536;
const WASM_RODATA_BASE: i32 = 65536;

fn is_forbidden_wasm_builtin(callee: &str) -> bool {
    callee.starts_with("fs.")
        || callee.starts_with("net.")
        || callee.starts_with("os.")
        || callee.starts_with("io.")
        || callee.starts_with("clock.")
        || callee.starts_with("hw.")
        || callee == "mem.alloc"
        || callee == "mem.free"
}

fn wasm_param_slots(params: &[Param], ret_ty: &Type, layouts: &TypeLayouts) -> usize {
    let sret = if layouts.is_aggregate_type(ret_ty) { 1 } else { 0 };
    sret + params
        .iter()
        .map(|p| if matches!(p.ty, Type::Slice(_)) { 2 } else { 1 })
        .sum::<usize>()
}

struct WasmFnCtx {
    locals: BTreeMap<String, u32>,
    slice_locals: BTreeMap<String, (u32, u32)>, // Slice var -> (ptr_local, len_local)
    var_types: BTreeMap<String, Type>,
    ret_ty: Type,
    sret_local: Option<u32>,
    next_local_idx: u32,
    extra_local_count: u32, // extra i64 locals beyond params
    next_rel_off: i32,
    frame_bytes: i32,
    fp_local: Option<u32>, // i64 local holding frame base pointer when frame_bytes > 0
    loop_break_depth: Vec<u32>,
}

impl WasmFnCtx {
    fn new(params: &[Param], ret_ty: Type, frame_bytes: i32, layouts: &TypeLayouts) -> Self {
        let mut locals = BTreeMap::new();
        let mut slice_locals = BTreeMap::new();
        let mut var_types = BTreeMap::new();
        let mut idx: u32 = 0;
        let sret_local = if layouts.is_aggregate_type(&ret_ty) {
            idx = 1;
            Some(0)
        } else {
            None
        };
        for p in params {
            var_types.insert(p.name.clone(), p.ty.clone());
            if matches!(p.ty, Type::Slice(_)) {
                slice_locals.insert(p.name.clone(), (idx, idx + 1));
                idx += 2;
            } else {
                locals.insert(p.name.clone(), idx);
                idx += 1;
            }
        }
        let mut ctx = Self {
            locals,
            slice_locals,
            var_types,
            ret_ty,
            sret_local,
            next_local_idx: idx,
            extra_local_count: 0,
            next_rel_off: 0,
            frame_bytes,
            fp_local: None,
            loop_break_depth: Vec::new(),
        };
        if frame_bytes > 0 {
            let fp = ctx.alloc_local("__word_fp");
            ctx.fp_local = Some(fp);
        }
        ctx
    }

    fn alloc_raw_local(&mut self) -> u32 {
        let idx = self.next_local_idx;
        self.next_local_idx += 1;
        self.extra_local_count += 1;
        idx
    }

    fn alloc_local(&mut self, name: &str) -> u32 {
        if let Some(&idx) = self.locals.get(name) {
            return idx;
        }
        let idx = self.alloc_raw_local();
        self.locals.insert(name.to_string(), idx);
        idx
    }

    fn alloc_slice_local(&mut self, name: &str) -> (u32, u32) {
        if let Some(&pair) = self.slice_locals.get(name) {
            return pair;
        }
        let p = self.alloc_raw_local();
        let l = self.alloc_raw_local();
        self.slice_locals.insert(name.to_string(), (p, l));
        (p, l)
    }

    fn alloc_temp(&mut self) -> u32 {
        self.alloc_raw_local()
    }

    fn alloc_frame_slot(&mut self, bytes: i32) -> Result<i32, String> {
        let off = self.next_rel_off;
        let aligned = align_up_i32(bytes.max(1), 8)?;
        self.next_rel_off = self
            .next_rel_off
            .checked_add(aligned)
            .ok_or_else(|| "wasm: stack frame offset overflow".to_string())?;
        Ok(off)
    }
}

impl CodegenWasm {
    pub fn compile_to_wasm_bytes(program: &Program) -> Result<Vec<u8>, String> {
        validate_program_ast(program)?;
        let enums = build_enum_map(program);
        let scalar_enums = build_scalar_enum_map(program);
        let consts = eval_program_consts(program, &scalar_enums)?;
        let layouts = TypeLayouts::build(program)?;

        // Dead function elimination (tree-shaking from `main` when present) for ultra-light `.wasm`
        let active_fns: Vec<&FnDecl> = collect_reachable_fns(program, &layouts);

        // Fail-closed upfront rejection of POSIX/OS/hardware syscalls on wasm32
        for f in &active_fns {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees, &layouts);
            for callee in &callees {
                if is_forbidden_wasm_builtin(callee) {
                    return Err(format!(
                        "wasm: POSIX/OS/hardware intrinsic '{}' is not supported on wasm32 target",
                        callee
                    ));
                }
            }
        }

        let mut fn_indices = BTreeMap::new();
        let mut fn_map = BTreeMap::new();
        for (i, f) in active_fns.iter().enumerate() {
            fn_indices.insert(f.name.clone(), i as u32);
            fn_map.insert(f.name.clone(), (*f).clone());
        }

        let needs_slice_ret = active_fns
            .iter()
            .any(|f| matches!(f.ret_ty, Type::Slice(_)));

        let mut cg = Self {
            fn_indices,
            fn_map,
            layouts,
            enums,
            scalar_enums,
            consts,
            data_buf: Vec::new(),
            string_offsets: BTreeMap::new(),
        };

        // Compile function bodies first so string literals populate data_buf!
        let mut compiled_bodies: Vec<Vec<u8>> = Vec::with_capacity(active_fns.len());
        for f in &active_fns {
            compiled_bodies.push(cg.compile_fn(f)?);
        }

        // Deduplicate WASM function type signatures by flattened i64 arity (deterministic order)
        let mut arity_to_type_idx: BTreeMap<usize, u32> = BTreeMap::new();
        let mut unique_arities: Vec<usize> = Vec::new();
        let mut fn_type_indices: Vec<u32> = Vec::with_capacity(active_fns.len());
        for f in &active_fns {
            let arity = wasm_param_slots(&f.params, &f.ret_ty, &cg.layouts);
            let tidx = if let Some(&idx) = arity_to_type_idx.get(&arity) {
                idx
            } else {
                let idx = unique_arities.len() as u32;
                unique_arities.push(arity);
                arity_to_type_idx.insert(arity, idx);
                idx
            };
            fn_type_indices.push(tidx);
        }

        let mut wasm = Vec::with_capacity(1024);
        // Magic + version 1
        wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);

        // Section 1: Deduplicated Type section
        let mut type_sec = Vec::new();
        write_uleb(&mut type_sec, unique_arities.len() as u32);
        for arity in &unique_arities {
            type_sec.push(0x60); // func
            write_uleb(&mut type_sec, *arity as u32);
            for _ in 0..*arity {
                type_sec.push(0x7e); // i64
            }
            type_sec.push(1); // 1 result
            type_sec.push(0x7e); // i64
        }
        emit_section(&mut wasm, 1, &type_sec);

        // Section 3: Function section
        let mut func_sec = Vec::new();
        write_uleb(&mut func_sec, fn_type_indices.len() as u32);
        for tidx in &fn_type_indices {
            write_uleb(&mut func_sec, *tidx);
        }
        emit_section(&mut wasm, 3, &func_sec);

        // Section 5: Memory section (1 memory, min 2 pages = 128 KB: [0..64K stack, 64K..128K rodata/heap])
        let mut mem_sec = Vec::new();
        write_uleb(&mut mem_sec, 1);
        mem_sec.push(0x00); // no max
        write_uleb(&mut mem_sec, 2);
        emit_section(&mut wasm, 5, &mem_sec);

        // Section 6: Global section
        // Global 0 = mutable i32 stack pointer `$sp` initialized to 65536
        // Optional Global 1 = mutable i64 `$ret1` for Slice<T> second return word (emitted ONLY if needed!)
        let mut glob_sec = Vec::new();
        write_uleb(&mut glob_sec, if needs_slice_ret { 2 } else { 1 });
        glob_sec.push(0x7f); // i32
        glob_sec.push(0x01); // mutable
        glob_sec.push(0x41); // i32.const WASM_STACK_TOP
        write_sleb(&mut glob_sec, WASM_STACK_TOP as i64);
        glob_sec.push(0x0b); // end init expr
        if needs_slice_ret {
            glob_sec.push(0x7e); // i64
            glob_sec.push(0x01); // mutable
            glob_sec.push(0x42); // i64.const 0
            write_sleb(&mut glob_sec, 0);
            glob_sec.push(0x0b); // end init expr
        }
        emit_section(&mut wasm, 6, &glob_sec);

        // Section 7: Export section (export memory + active functions)
        let mut exp_sec = Vec::new();
        write_uleb(&mut exp_sec, (active_fns.len() + 1) as u32);
        write_str(&mut exp_sec, "memory");
        exp_sec.push(0x02); // memory export
        write_uleb(&mut exp_sec, 0);
        for (i, f) in active_fns.iter().enumerate() {
            write_str(&mut exp_sec, &f.name);
            exp_sec.push(0x00); // func export
            write_uleb(&mut exp_sec, i as u32);
        }
        emit_section(&mut wasm, 7, &exp_sec);

        // Section 10: Code section
        let mut code_sec = Vec::new();
        write_uleb(&mut code_sec, compiled_bodies.len() as u32);
        for body_bytes in &compiled_bodies {
            write_uleb(&mut code_sec, body_bytes.len() as u32);
            code_sec.extend_from_slice(body_bytes);
        }
        emit_section(&mut wasm, 10, &code_sec);

        // Section 11: Active Data section (only emitted when string literals exist!)
        if !cg.data_buf.is_empty() {
            let mut data_sec = Vec::new();
            write_uleb(&mut data_sec, 1); // 1 segment
            data_sec.push(0x00); // active segment, memory 0
            data_sec.push(0x41); // i32.const WASM_RODATA_BASE
            write_sleb(&mut data_sec, WASM_RODATA_BASE as i64);
            data_sec.push(0x0b); // end offset expr
            write_uleb(&mut data_sec, cg.data_buf.len() as u32);
            data_sec.extend_from_slice(&cg.data_buf);
            emit_section(&mut wasm, 11, &data_sec);
        }

        Ok(wasm)
    }

    pub fn compile_to_wasm(program: &Program, out_path: &str) -> Result<usize, String> {
        let wasm = Self::compile_to_wasm_bytes(program)?;
        fs::write(out_path, &wasm).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        Ok(wasm.len())
    }

    fn resolve_str_literal<'a>(&'a self, expr: &'a Expr, ctx: &WasmFnCtx) -> Option<&'a str> {
        match &expr.kind {
            ExprKind::Str(s) => Some(s.as_str()),
            ExprKind::Var(name)
                if !ctx.locals.contains_key(name) && !ctx.slice_locals.contains_key(name) =>
            {
                self.consts.get_str(name)
            }
            _ => None,
        }
    }

    fn intern_string(&mut self, s: &str) -> i32 {
        if let Some(&off) = self.string_offsets.get(s) {
            return off;
        }
        let addr = WASM_RODATA_BASE + self.data_buf.len() as i32;
        self.data_buf.extend_from_slice(s.as_bytes());
        self.data_buf.push(0);
        self.string_offsets.insert(s.to_string(), addr);
        addr
    }

    fn try_eval_const(&self, e: &Expr, ctx: &WasmFnCtx) -> Option<i64> {
        eval_checked_const_i64(e, &self.scalar_enums, &self.consts, &|name| {
            if ctx.locals.contains_key(name) || ctx.slice_locals.contains_key(name) {
                Some(None) // shadowed by runtime local/param
            } else {
                None
            }
        })
    }

    fn infer_expr_type(&self, expr: &Expr, ctx: &WasmFnCtx) -> Option<Type> {
        infer_expr_type_with_env(expr, &self.fn_map, &ctx.var_types, &self.layouts, &self.consts)
    }

    fn expr_guaranteed_u8(&self, expr: &Expr, ctx: &WasmFnCtx) -> bool {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            return (0..=255).contains(&cv);
        }
        matches!(self.infer_expr_type(expr, ctx), Some(Type::U8))
    }

    fn calc_frame_bytes(&self, params: &[Param], stmts: &[Stmt]) -> Result<i32, String> {
        let mut var_tys = BTreeMap::new();
        for p in params {
            var_tys.insert(p.name.clone(), p.ty.clone());
        }
        let total = self.calc_frame_bytes_raw(stmts, &mut var_tys)?;
        align_up_i32(total, 16)
    }

    fn calc_frame_bytes_expr(&self, e: &Expr) -> Result<i32, String> {
        let mut total = 0i32;
        match &e.kind {
            ExprKind::BinOp(_, l, r) => {
                let lb = self.calc_frame_bytes_expr(l)?;
                let rb = self.calc_frame_bytes_expr(r)?;
                total = total
                    .checked_add(lb)
                    .and_then(|t| t.checked_add(rb))
                    .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
            }
            ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                let xb = self.calc_frame_bytes_expr(x)?;
                total = total
                    .checked_add(xb)
                    .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
            }
            ExprKind::Index(a, i) => {
                let ab = self.calc_frame_bytes_expr(a)?;
                let ib = self.calc_frame_bytes_expr(i)?;
                total = total
                    .checked_add(ab)
                    .and_then(|t| t.checked_add(ib))
                    .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
            }
            ExprKind::ArrayLit(es) => {
                for el in es {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(el)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
            }
            ExprKind::StructLit { name, fields } => {
                let sz = self.layouts.type_size(&Type::Struct(name.clone()))?;
                let aligned = align_up_i32(sz.max(1), 8)?;
                total = total
                    .checked_add(aligned)
                    .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                for (_, fe) in fields {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(fe)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                if let Some(decl) = self.layouts.struct_decls.get(name) {
                    for d in decl.defaults.iter().flatten() {
                        total = total
                            .checked_add(self.calc_frame_bytes_expr(d)?)
                            .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                    }
                }
            }
            ExprKind::EnumVariant {
                enum_name, payload, ..
            } => {
                if self.layouts.is_payload_enum(enum_name) {
                    let sz = self.layouts.type_size(&Type::Enum(enum_name.clone()))?;
                    let aligned = align_up_i32(sz.max(1), 8)?;
                    total = total
                        .checked_add(aligned)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                if let Some(p) = payload {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(p)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
            }
            ExprKind::Call { callee, args } => {
                if let Some(f) = self.fn_map.get(callee) {
                    if self.layouts.is_aggregate_type(&f.ret_ty) {
                        let sz = self.layouts.type_size(&f.ret_ty)?;
                        let aligned = align_up_i32(sz.max(1), 8)?;
                        total = total
                            .checked_add(aligned)
                            .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                    }
                }
                for a in args {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(a)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
            }
            _ => {}
        }
        Ok(total)
    }

    fn calc_frame_bytes_arms(
        &self,
        arms: &[MatchArm],
        var_tys: &mut BTreeMap<String, Type>,
    ) -> Result<i32, String> {
        let mut total = 0i32;
        for a in arms {
            if let Some(ref p) = a.pattern {
                if !matches!(p.kind, ExprKind::EnumVariant { .. }) {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(p)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
            }
            let saved = if let Some((bname, bty)) = resolve_match_arm_binding_type(a, &self.layouts)
            {
                if self.layouts.is_aggregate_type(&bty) {
                    let sz = self.layouts.type_size(&bty)?;
                    let aligned = align_up_i32(sz.max(1), 8)?;
                    total = total
                        .checked_add(aligned)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                let old = var_tys.insert(bname.clone(), bty);
                Some((bname, old))
            } else {
                None
            };
            total = total
                .checked_add(self.calc_frame_bytes_raw(&a.body, var_tys)?)
                .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
            if let Some((bname, old)) = saved {
                match old {
                    Some(t) => {
                        var_tys.insert(bname, t);
                    }
                    None => {
                        var_tys.remove(&bname);
                    }
                }
            }
        }
        Ok(total)
    }

    fn calc_frame_bytes_raw(
        &self,
        stmts: &[Stmt],
        var_tys: &mut BTreeMap<String, Type>,
    ) -> Result<i32, String> {
        let mut total = 0i32;
        for s in stmts {
            match &s.kind {
                StmtKind::Let {
                    name, ty, value, ..
                } => {
                    let eff_ty = infer_effective_let_type(
                        ty,
                        value,
                        &self.fn_map,
                        var_tys,
                        &self.layouts,
                        &self.consts,
                    );
                    var_tys.insert(name.clone(), eff_ty.clone());
                    if self.layouts.is_aggregate_type(&eff_ty) {
                        let sz = self.layouts.type_size(&eff_ty)?;
                        let aligned = align_up_i32(sz.max(1), 8)?;
                        total = total
                            .checked_add(aligned)
                            .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                    }
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(value)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    scrutinee,
                    arms,
                    ..
                } => {
                    let eff_ty = infer_effective_let_match_type(
                        ty,
                        arms,
                        &self.fn_map,
                        var_tys,
                        &self.layouts,
                        &self.consts,
                    );
                    var_tys.insert(name.clone(), eff_ty.clone());
                    if self.layouts.is_aggregate_type(&eff_ty) {
                        let sz = self.layouts.type_size(&eff_ty)?;
                        let aligned = align_up_i32(sz.max(1), 8)?;
                        total = total
                            .checked_add(aligned)
                            .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                    }
                    let sb = self.calc_frame_bytes_expr(scrutinee)?;
                    let ab = self.calc_frame_bytes_arms(arms, var_tys)?;
                    total = total
                        .checked_add(sb)
                        .and_then(|t| t.checked_add(ab))
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::Assign { name, value } => {
                    if let Some(ty) = var_tys.get(name).cloned() {
                        if self.layouts.is_aggregate_type(&ty) {
                            let sz = self.layouts.type_size(&ty)?;
                            let aligned = align_up_i32(sz.max(1), 8)?;
                            total = total
                                .checked_add(aligned)
                                .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                        }
                    }
                    let vb = self.calc_frame_bytes_expr(value)?;
                    total = total
                        .checked_add(vb)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    if let Some(base_ty) = var_tys.get(target).cloned() {
                        if let Ok((_, final_ty)) = self.layouts.resolve_field_chain(&base_ty, fields)
                        {
                            if self.layouts.is_aggregate_type(&final_ty) {
                                let sz = self.layouts.type_size(&final_ty)?;
                                let aligned = align_up_i32(sz.max(1), 8)?;
                                total = total
                                    .checked_add(aligned)
                                    .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                            }
                        }
                    }
                    let vb = self.calc_frame_bytes_expr(value)?;
                    total = total
                        .checked_add(vb)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    let ib = self.calc_frame_bytes_expr(index)?;
                    let vb = self.calc_frame_bytes_expr(value)?;
                    total = total
                        .checked_add(ib)
                        .and_then(|t| t.checked_add(vb))
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let cb = self.calc_frame_bytes_expr(cond)?;
                    let tb = self.calc_frame_bytes_raw(then_body, var_tys)?;
                    let eb = self.calc_frame_bytes_raw(else_body, var_tys)?;
                    total = total
                        .checked_add(cb)
                        .and_then(|t| t.checked_add(tb))
                        .and_then(|t| t.checked_add(eb))
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    let sb = self.calc_frame_bytes_expr(scrutinee)?;
                    let ab = self.calc_frame_bytes_arms(arms, var_tys)?;
                    total = total
                        .checked_add(sb)
                        .and_then(|t| t.checked_add(ab))
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::While { cond, body, .. } => {
                    let cb = self.calc_frame_bytes_expr(cond)?;
                    let bb = self.calc_frame_bytes_raw(body, var_tys)?;
                    total = total
                        .checked_add(cb)
                        .and_then(|t| t.checked_add(bb))
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    total = total
                        .checked_add(self.calc_frame_bytes_expr(e)?)
                        .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
                }
                _ => {}
            }
        }
        Ok(total)
    }

    fn emit_sp_restore(&self, ctx: &WasmFnCtx, out: &mut Vec<u8>) {
        if let Some(fp) = ctx.fp_local {
            out.push(0x20); // local.get $fp (i64)
            write_uleb(out, fp);
            out.push(0xa7); // i32.wrap_i64
            out.push(0x41); // i32.const frame_bytes
            write_sleb(out, ctx.frame_bytes as i64);
            out.push(0x6a); // i32.add
            out.push(0x24); // global.set 0 ($sp)
            write_uleb(out, 0);
        }
    }

    fn compile_fn(&mut self, f: &FnDecl) -> Result<Vec<u8>, String> {
        let frame_bytes = self.calc_frame_bytes(&f.params, &f.body)?;
        let mut ctx = WasmFnCtx::new(&f.params, f.ret_ty.clone(), frame_bytes, &self.layouts);
        let mut body = Vec::new();

        // Prologue: allocate isolated stack frame from dynamic `$sp` global (safe for nested & recursive calls!)
        if let Some(fp) = ctx.fp_local {
            body.push(0x23); // global.get 0 ($sp)
            write_uleb(&mut body, 0);
            body.push(0x41); // i32.const frame_bytes
            write_sleb(&mut body, frame_bytes as i64);
            body.push(0x6b); // i32.sub
            body.push(0x24); // global.set 0 ($sp)
            write_uleb(&mut body, 0);
            body.push(0x23); // global.get 0 ($sp)
            write_uleb(&mut body, 0);
            body.push(0xad); // i64.extend_i32_u
            body.push(0x21); // local.set $fp
            write_uleb(&mut body, fp);
        }

        let ends_with_ret = matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_)));
        let stmt_count = f.body.len();
        for (i, s) in f.body.iter().enumerate() {
            if ends_with_ret && i + 1 == stmt_count {
                if let StmtKind::Return(e) = &s.kind {
                    self.emit_return_value(e, &mut ctx, &mut body)?;
                    self.emit_sp_restore(&ctx, &mut body);
                    body.push(0x0b); // end (implicit return of top-of-stack i64!)
                    break;
                }
            }
            self.emit_stmt(s, &mut ctx, &mut body)?;
        }

        if !ends_with_ret {
            if matches!(f.ret_ty, Type::Slice(_)) {
                body.push(0x42);
                write_sleb(&mut body, 0);
                body.push(0x24); // global.set 1 ($ret1 = 0)
                write_uleb(&mut body, 1);
            }
            self.emit_sp_restore(&ctx, &mut body);
            if let Some(sret_loc) = ctx.sret_local {
                body.push(0x20); // local.get $sret
                write_uleb(&mut body, sret_loc);
            } else {
                body.push(0x42); // i64.const 0
                write_sleb(&mut body, 0);
            }
            body.push(0x0b); // end
        }

        let mut out = Vec::new();
        if ctx.extra_local_count == 0 {
            write_uleb(&mut out, 0);
        } else {
            write_uleb(&mut out, 1);
            write_uleb(&mut out, ctx.extra_local_count);
            out.push(0x7e); // i64
        }
        out.extend_from_slice(&body);
        Ok(out)
    }

    fn emit_return_value(
        &mut self,
        e: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if self.layouts.is_aggregate_type(&ctx.ret_ty) {
            let sret_loc = ctx.sret_local.ok_or("wasm: missing sret parameter")?;
            let ret_ty = ctx.ret_ty.clone();
            self.emit_init_at_addr(sret_loc, 0, &ret_ty, e, ctx, out)?;
            out.push(0x20); // local.get $sret
            write_uleb(out, sret_loc);
        } else if matches!(ctx.ret_ty, Type::Slice(_)) {
            self.emit_slice_expr(e, ctx, out)?; // pushes [ptr, len]
            out.push(0x24); // global.set 1 ($ret1 = len), leaving [ptr]
            write_uleb(out, 1);
        } else {
            let skip_mask = ctx.ret_ty != Type::U8 || self.expr_guaranteed_u8(e, ctx);
            self.emit_expr(e, ctx, out)?;
            if !skip_mask {
                out.push(0x42);
                write_sleb(out, 255);
                out.push(0x83); // i64.and
            }
        }
        Ok(())
    }

    fn emit_scale_top(&self, elem_size: i32, out: &mut Vec<u8>) {
        match elem_size {
            1 => {}
            2 => {
                out.push(0x42);
                write_sleb(out, 1);
                out.push(0x86); // i64.shl
            }
            4 => {
                out.push(0x42);
                write_sleb(out, 2);
                out.push(0x86);
            }
            8 => {
                out.push(0x42);
                write_sleb(out, 3);
                out.push(0x86);
            }
            16 => {
                out.push(0x42);
                write_sleb(out, 4);
                out.push(0x86);
            }
            n => {
                out.push(0x42);
                write_sleb(out, n as i64);
                out.push(0x7e); // i64.mul
            }
        }
    }

    fn emit_zero_mem(
        &self,
        base_local: u32,
        byte_off: i32,
        bytes: i32,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) {
        if bytes <= 0 {
            return;
        }
        if bytes <= 32 {
            let mut off = byte_off;
            let mut rem = bytes;
            while rem >= 8 {
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7);
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x37); // i64.store
                out.push(0x00);
                write_uleb(out, off as u32);
                off += 8;
                rem -= 8;
            }
            while rem > 0 {
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7);
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x3c); // i64.store8
                out.push(0x00);
                write_uleb(out, off as u32);
                off += 1;
                rem -= 1;
            }
            return;
        }
        let idx = ctx.alloc_temp();
        out.push(0x42);
        write_sleb(out, 0);
        out.push(0x21);
        write_uleb(out, idx);
        out.push(0x02); // block
        out.push(0x40);
        out.push(0x03); // loop
        out.push(0x40);
        // if idx >= bytes: br 1
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x42);
        write_sleb(out, bytes as i64);
        out.push(0x59); // i64.ge_s
        out.push(0x0d);
        write_uleb(out, 1);
        // store8(base + idx + byte_off, 0)
        out.push(0x20);
        write_uleb(out, base_local);
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x7c);
        out.push(0xa7);
        out.push(0x42);
        write_sleb(out, 0);
        out.push(0x3c);
        out.push(0x00);
        write_uleb(out, byte_off as u32);
        // idx += 1
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x42);
        write_sleb(out, 1);
        out.push(0x7c);
        out.push(0x21);
        write_uleb(out, idx);
        out.push(0x0c);
        write_uleb(out, 0);
        out.push(0x0b);
        out.push(0x0b);
    }

    fn emit_memcpy(
        &self,
        dst_local: u32,
        dst_off: i32,
        src_local: u32,
        bytes: i32,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) {
        if bytes <= 0 {
            return;
        }
        let idx = ctx.alloc_temp();
        out.push(0x42);
        write_sleb(out, 0);
        out.push(0x21);
        write_uleb(out, idx);
        out.push(0x02);
        out.push(0x40);
        out.push(0x03);
        out.push(0x40);
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x42);
        write_sleb(out, bytes as i64);
        out.push(0x59); // i64.ge_s
        out.push(0x0d);
        write_uleb(out, 1);
        // dst[dst_off + idx] = src[idx]
        out.push(0x20);
        write_uleb(out, dst_local);
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x7c);
        out.push(0xa7);
        out.push(0x20);
        write_uleb(out, src_local);
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x7c);
        out.push(0xa7);
        out.push(0x31); // i64.load8_u
        out.push(0x00);
        write_uleb(out, 0);
        out.push(0x3c); // i64.store8
        out.push(0x00);
        write_uleb(out, dst_off as u32);
        // idx += 1
        out.push(0x20);
        write_uleb(out, idx);
        out.push(0x42);
        write_sleb(out, 1);
        out.push(0x7c);
        out.push(0x21);
        write_uleb(out, idx);
        out.push(0x0c);
        write_uleb(out, 0);
        out.push(0x0b);
        out.push(0x0b);
    }

    fn emit_init_at_addr(
        &mut self,
        base_local: u32,
        byte_off: i32,
        ty: &Type,
        value: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        match ty {
            Type::NamedArray(_, name) => Err(format!(
                "wasm: unresolved NamedArray length constant '{}'",
                name
            )),
            Type::U8 => {
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7); // i32.wrap_i64
                self.emit_expr(value, ctx, out)?;
                out.push(0x3c); // i64.store8
                out.push(0x00); // align=1
                write_uleb(out, byte_off as u32);
                Ok(())
            }
            Type::Slice(_) => {
                let tmp_ptr = ctx.alloc_temp();
                let tmp_len = ctx.alloc_temp();
                self.emit_slice_expr(value, ctx, out)?;
                out.push(0x21);
                write_uleb(out, tmp_len);
                out.push(0x21);
                write_uleb(out, tmp_ptr);
                // store ptr at +0
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7);
                out.push(0x20);
                write_uleb(out, tmp_ptr);
                out.push(0x37);
                out.push(0x03);
                write_uleb(out, byte_off as u32);
                // store len at +8
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7);
                out.push(0x20);
                write_uleb(out, tmp_len);
                out.push(0x37);
                out.push(0x03);
                write_uleb(out, (byte_off + 8) as u32);
                Ok(())
            }
            Type::Array(elem, len) => {
                let esize = self.layouts.type_size(elem)?;
                match &value.kind {
                    ExprKind::ArrayRepeatConst(_, name) => Err(format!(
                        "wasm: unresolved ArrayRepeatConst length constant '{}'",
                        name
                    )),
                    ExprKind::ArrayLit(elems) => {
                        for (i, el) in elems.iter().enumerate() {
                            let off = byte_off
                                .checked_add((i as i32) * esize)
                                .ok_or_else(|| "wasm: array offset overflow".to_string())?;
                            self.emit_init_at_addr(base_local, off, elem, el, ctx, out)?;
                        }
                        Ok(())
                    }
                    ExprKind::ArrayRepeat(val_expr, count) => {
                        if *count == 0 {
                            return Ok(());
                        }
                        if **elem == Type::U8 || self.layouts.is_scalar8_type(elem) {
                            let is_u8 = **elem == Type::U8;
                            let val_tmp = ctx.alloc_temp();
                            self.emit_expr(val_expr, ctx, out)?;
                            out.push(0x21);
                            write_uleb(out, val_tmp);
                            if *count <= 8 {
                                for i in 0..*count {
                                    out.push(0x20);
                                    write_uleb(out, base_local);
                                    out.push(0xa7);
                                    out.push(0x20);
                                    write_uleb(out, val_tmp);
                                    if is_u8 {
                                        out.push(0x3c); // i64.store8
                                        out.push(0x00);
                                    } else {
                                        out.push(0x37); // i64.store
                                        out.push(0x03);
                                    }
                                    write_uleb(out, (byte_off + (i as i32) * esize) as u32);
                                }
                            } else {
                                let idx = ctx.alloc_temp();
                                out.push(0x42);
                                write_sleb(out, 0);
                                out.push(0x21);
                                write_uleb(out, idx);
                                out.push(0x02);
                                out.push(0x40);
                                out.push(0x03);
                                out.push(0x40);
                                out.push(0x20);
                                write_uleb(out, idx);
                                out.push(0x42);
                                write_sleb(out, *count as i64);
                                out.push(0x59); // i64.ge_s
                                out.push(0x0d);
                                write_uleb(out, 1);
                                // addr = base + idx * esize
                                out.push(0x20);
                                write_uleb(out, base_local);
                                out.push(0x20);
                                write_uleb(out, idx);
                                self.emit_scale_top(esize, out);
                                out.push(0x7c);
                                out.push(0xa7);
                                out.push(0x20);
                                write_uleb(out, val_tmp);
                                if is_u8 {
                                    out.push(0x3c);
                                    out.push(0x00);
                                } else {
                                    out.push(0x37);
                                    out.push(0x03);
                                }
                                write_uleb(out, byte_off as u32);
                                // idx += 1
                                out.push(0x20);
                                write_uleb(out, idx);
                                out.push(0x42);
                                write_sleb(out, 1);
                                out.push(0x7c);
                                out.push(0x21);
                                write_uleb(out, idx);
                                out.push(0x0c);
                                write_uleb(out, 0);
                                out.push(0x0b);
                                out.push(0x0b);
                            }
                        } else if matches!(**elem, Type::Slice(_)) {
                            let tmp_ptr = ctx.alloc_temp();
                            let tmp_len = ctx.alloc_temp();
                            self.emit_slice_expr(val_expr, ctx, out)?;
                            out.push(0x21);
                            write_uleb(out, tmp_len);
                            out.push(0x21);
                            write_uleb(out, tmp_ptr);
                            if *count <= 8 {
                                for i in 0..*count {
                                    let off = byte_off + (i as i32) * 16;
                                    out.push(0x20);
                                    write_uleb(out, base_local);
                                    out.push(0xa7);
                                    out.push(0x20);
                                    write_uleb(out, tmp_ptr);
                                    out.push(0x37);
                                    out.push(0x03);
                                    write_uleb(out, off as u32);
                                    out.push(0x20);
                                    write_uleb(out, base_local);
                                    out.push(0xa7);
                                    out.push(0x20);
                                    write_uleb(out, tmp_len);
                                    out.push(0x37);
                                    out.push(0x03);
                                    write_uleb(out, (off + 8) as u32);
                                }
                            } else {
                                let idx = ctx.alloc_temp();
                                out.push(0x42);
                                write_sleb(out, 0);
                                out.push(0x21);
                                write_uleb(out, idx);
                                out.push(0x02);
                                out.push(0x40);
                                out.push(0x03);
                                out.push(0x40);
                                out.push(0x20);
                                write_uleb(out, idx);
                                out.push(0x42);
                                write_sleb(out, *count as i64);
                                out.push(0x59);
                                out.push(0x0d);
                                write_uleb(out, 1);
                                let addr_tmp = ctx.alloc_temp();
                                out.push(0x20);
                                write_uleb(out, base_local);
                                out.push(0x20);
                                write_uleb(out, idx);
                                self.emit_scale_top(16, out);
                                out.push(0x7c);
                                out.push(0x21);
                                write_uleb(out, addr_tmp);
                                out.push(0x20);
                                write_uleb(out, addr_tmp);
                                out.push(0xa7);
                                out.push(0x20);
                                write_uleb(out, tmp_ptr);
                                out.push(0x37);
                                out.push(0x03);
                                write_uleb(out, byte_off as u32);
                                out.push(0x20);
                                write_uleb(out, addr_tmp);
                                out.push(0xa7);
                                out.push(0x20);
                                write_uleb(out, tmp_len);
                                out.push(0x37);
                                out.push(0x03);
                                write_uleb(out, (byte_off + 8) as u32);
                                out.push(0x20);
                                write_uleb(out, idx);
                                out.push(0x42);
                                write_sleb(out, 1);
                                out.push(0x7c);
                                out.push(0x21);
                                write_uleb(out, idx);
                                out.push(0x0c);
                                write_uleb(out, 0);
                                out.push(0x0b);
                                out.push(0x0b);
                            }
                        } else if *count <= 8 {
                            for i in 0..*count {
                                self.emit_init_at_addr(
                                    base_local,
                                    byte_off + (i as i32) * esize,
                                    elem,
                                    val_expr,
                                    ctx,
                                    out,
                                )?;
                            }
                        } else {
                            // Init element 0, then copy element 0 to elements 1..count
                            self.emit_init_at_addr(base_local, byte_off, elem, val_expr, ctx, out)?;
                            let src_addr = ctx.alloc_temp();
                            out.push(0x20);
                            write_uleb(out, base_local);
                            if byte_off != 0 {
                                out.push(0x42);
                                write_sleb(out, byte_off as i64);
                                out.push(0x7c);
                            }
                            out.push(0x21);
                            write_uleb(out, src_addr);
                            let k = ctx.alloc_temp();
                            out.push(0x42);
                            write_sleb(out, 1);
                            out.push(0x21);
                            write_uleb(out, k);
                            out.push(0x02);
                            out.push(0x40);
                            out.push(0x03);
                            out.push(0x40);
                            out.push(0x20);
                            write_uleb(out, k);
                            out.push(0x42);
                            write_sleb(out, *count as i64);
                            out.push(0x59);
                            out.push(0x0d);
                            write_uleb(out, 1);
                            let dst_elem = ctx.alloc_temp();
                            out.push(0x20);
                            write_uleb(out, src_addr);
                            out.push(0x20);
                            write_uleb(out, k);
                            self.emit_scale_top(esize, out);
                            out.push(0x7c);
                            out.push(0x21);
                            write_uleb(out, dst_elem);
                            self.emit_memcpy(dst_elem, 0, src_addr, esize, ctx, out);
                            out.push(0x20);
                            write_uleb(out, k);
                            out.push(0x42);
                            write_sleb(out, 1);
                            out.push(0x7c);
                            out.push(0x21);
                            write_uleb(out, k);
                            out.push(0x0c);
                            write_uleb(out, 0);
                            out.push(0x0b);
                            out.push(0x0b);
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.emit_user_call_with_sret(
                            callee,
                            args,
                            Some((base_local, byte_off)),
                            ctx,
                            out,
                        )?;
                        out.push(0x1a); // drop returned sret ptr
                        Ok(())
                    }
                    _ => {
                        let total = esize
                            .checked_mul(*len as i32)
                            .ok_or_else(|| "wasm: array byte size overflow".to_string())?;
                        let src_tmp = ctx.alloc_temp();
                        self.emit_expr(value, ctx, out)?;
                        out.push(0x21);
                        write_uleb(out, src_tmp);
                        self.emit_memcpy(base_local, byte_off, src_tmp, total, ctx, out);
                        Ok(())
                    }
                }
            }
            Type::Struct(sname) => {
                let layout = self
                    .layouts
                    .structs
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("wasm: unknown struct '{}'", sname))?;
                let decl = self
                    .layouts
                    .struct_decls
                    .get(sname)
                    .cloned()
                    .ok_or_else(|| format!("wasm: unknown struct '{}'", sname))?;
                match &value.kind {
                    ExprKind::StructLit { fields, .. } => {
                        let mut provided: BTreeMap<&str, &Expr> = BTreeMap::new();
                        for (fname, fval) in fields {
                            provided.insert(fname.as_str(), fval);
                        }
                        for (idx, (fname, foff, fty)) in layout.fields.iter().enumerate() {
                            let val_opt = provided
                                .get(fname.as_str())
                                .copied()
                                .or_else(|| decl.defaults.get(idx).and_then(|d| d.as_ref()));
                            if let Some(fval) = val_opt {
                                self.emit_init_at_addr(
                                    base_local,
                                    byte_off + *foff,
                                    fty,
                                    fval,
                                    ctx,
                                    out,
                                )?;
                            } else {
                                let fsize = self.layouts.type_size(fty)?;
                                self.emit_zero_mem(base_local, byte_off + *foff, fsize, ctx, out);
                            }
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.emit_user_call_with_sret(
                            callee,
                            args,
                            Some((base_local, byte_off)),
                            ctx,
                            out,
                        )?;
                        out.push(0x1a); // drop returned sret ptr
                        Ok(())
                    }
                    _ => {
                        let src_tmp = ctx.alloc_temp();
                        self.emit_expr(value, ctx, out)?;
                        out.push(0x21);
                        write_uleb(out, src_tmp);
                        self.emit_memcpy(base_local, byte_off, src_tmp, layout.size, ctx, out);
                        Ok(())
                    }
                }
            }
            Type::Enum(ename) if self.layouts.is_payload_enum(ename) => {
                let elayout = self
                    .layouts
                    .enums
                    .get(ename)
                    .cloned()
                    .ok_or_else(|| format!("wasm: unknown payload enum '{}'", ename))?;
                match &value.kind {
                    ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload,
                    } => {
                        let (disc, payload_ty_opt) = elayout
                            .variants
                            .get(variant)
                            .cloned()
                            .ok_or_else(|| {
                                format!("wasm: unknown variant {}::{}", enum_name, variant)
                            })?;
                        if elayout.total_size > 8 {
                            self.emit_zero_mem(
                                base_local,
                                byte_off + elayout.payload_offset,
                                elayout.total_size - elayout.payload_offset,
                                ctx,
                                out,
                            );
                        }
                        // Store discriminant i64 at byte_off
                        out.push(0x20);
                        write_uleb(out, base_local);
                        out.push(0xa7);
                        out.push(0x42);
                        write_sleb(out, disc);
                        out.push(0x37); // i64.store
                        out.push(0x03);
                        write_uleb(out, byte_off as u32);
                        if let (Some(p_expr), Some(p_ty)) = (payload, payload_ty_opt) {
                            self.emit_init_at_addr(
                                base_local,
                                byte_off + elayout.payload_offset,
                                &p_ty,
                                p_expr,
                                ctx,
                                out,
                            )?;
                        }
                        Ok(())
                    }
                    ExprKind::Call { callee, args }
                        if self
                            .fn_map
                            .get(callee)
                            .is_some_and(|f| self.layouts.is_aggregate_type(&f.ret_ty)) =>
                    {
                        self.emit_user_call_with_sret(
                            callee,
                            args,
                            Some((base_local, byte_off)),
                            ctx,
                            out,
                        )?;
                        out.push(0x1a);
                        Ok(())
                    }
                    _ => {
                        let src_tmp = ctx.alloc_temp();
                        self.emit_expr(value, ctx, out)?;
                        out.push(0x21);
                        write_uleb(out, src_tmp);
                        self.emit_memcpy(base_local, byte_off, src_tmp, elayout.total_size, ctx, out);
                        Ok(())
                    }
                }
            }
            _ => {
                out.push(0x20);
                write_uleb(out, base_local);
                out.push(0xa7);
                self.emit_expr(value, ctx, out)?;
                out.push(0x37); // i64.store
                out.push(0x03);
                write_uleb(out, byte_off as u32);
                Ok(())
            }
        }
    }

    /// Evaluates a slice expression, pushing `(ptr: i64, len: i64)` onto the WASM stack (`len` on top).
    fn emit_slice_expr(
        &mut self,
        expr: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if let Some(s) = self.resolve_str_literal(expr, ctx).map(|s| s.to_string()) {
            let addr = self.intern_string(&s);
            out.push(0x42);
            write_sleb(out, addr as i64);
            out.push(0x42);
            write_sleb(out, s.len() as i64);
            return Ok(());
        }

        match &expr.kind {
            ExprKind::Var(name) => {
                let &(p_loc, l_loc) = ctx
                    .slice_locals
                    .get(name)
                    .ok_or_else(|| format!("wasm: variable '{}' is not a Slice", name))?;
                out.push(0x20);
                write_uleb(out, p_loc);
                out.push(0x20);
                write_uleb(out, l_loc);
                Ok(())
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self
                    .infer_expr_type(root, ctx)
                    .ok_or_else(|| "wasm: cannot infer type of field access base".to_string())?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                if !matches!(final_ty, Type::Slice(_)) {
                    return Err(format!(
                        "wasm: expected Slice field, found '{}'",
                        final_ty.display()
                    ));
                }
                let base_tmp = ctx.alloc_temp();
                self.emit_expr(root, ctx, out)?;
                out.push(0x21);
                write_uleb(out, base_tmp);
                // push ptr
                out.push(0x20);
                write_uleb(out, base_tmp);
                out.push(0xa7);
                out.push(0x29);
                out.push(0x03);
                write_uleb(out, total_off as u32);
                // push len
                out.push(0x20);
                write_uleb(out, base_tmp);
                out.push(0xa7);
                out.push(0x29);
                out.push(0x03);
                write_uleb(out, (total_off + 8) as u32);
                Ok(())
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self
                    .infer_expr_type(arr, ctx)
                    .ok_or_else(|| "wasm: cannot infer array type for slice index".to_string())?;
                match arr_ty {
                    Type::Array(ref elem, _) | Type::Slice(ref elem)
                        if matches!(**elem, Type::Slice(_)) =>
                    {
                        let addr_tmp = ctx.alloc_temp();
                        self.emit_base_ptr_of_indexable(arr, &arr_ty, ctx, out)?;
                        self.emit_expr(idx, ctx, out)?;
                        self.emit_scale_top(16, out);
                        out.push(0x7c); // i64.add
                        out.push(0x21);
                        write_uleb(out, addr_tmp);
                        // ptr
                        out.push(0x20);
                        write_uleb(out, addr_tmp);
                        out.push(0xa7);
                        out.extend_from_slice(&[0x29, 0x03, 0x00]);
                        // len
                        out.push(0x20);
                        write_uleb(out, addr_tmp);
                        out.push(0xa7);
                        out.push(0x29);
                        out.push(0x03);
                        write_uleb(out, 8);
                        Ok(())
                    }
                    _ => Err("wasm: indexed element is not a Slice".to_string()),
                }
            }
            ExprKind::Call { callee, args } => {
                if callee == "slice.from_str" && args.len() == 1 {
                    let s = self
                        .resolve_str_literal(&args[0], ctx)
                        .map(|s| s.to_string())
                        .ok_or_else(|| {
                            "wasm: slice.from_str expects a string literal or const string"
                                .to_string()
                        })?;
                    let addr = self.intern_string(&s);
                    out.push(0x42);
                    write_sleb(out, addr as i64);
                    out.push(0x42);
                    write_sleb(out, s.len() as i64);
                    return Ok(());
                }
                if callee == "slice.from_buf" && args.len() == 3 {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c); // i64.add -> ptr
                    self.emit_expr(&args[2], ctx, out)?; // len
                    return Ok(());
                }
                if callee == "slice.from_array" && args.len() == 3 {
                    let arr_ty = self
                        .infer_expr_type(&args[0], ctx)
                        .ok_or_else(|| "wasm: slice.from_array requires array/slice".to_string())?;
                    let elem_size = match &arr_ty {
                        Type::Array(elem, _) | Type::Slice(elem) => self.layouts.type_size(elem)?,
                        _ => {
                            return Err(format!(
                                "wasm: slice.from_array expects array, got '{}'",
                                arr_ty.display()
                            ))
                        }
                    };
                    self.emit_base_ptr_of_indexable(&args[0], &arr_ty, ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    self.emit_scale_top(elem_size, out);
                    out.push(0x7c); // i64.add -> ptr
                    self.emit_expr(&args[2], ctx, out)?; // len
                    return Ok(());
                }
                if callee == "slice.sub" && args.len() == 3 {
                    let elem_size = match self.infer_expr_type(&args[0], ctx) {
                        Some(Type::Slice(elem)) => self.layouts.type_size(&elem)?,
                        _ => 1,
                    };
                    let tmp_ptr = ctx.alloc_temp();
                    let tmp_lo = ctx.alloc_temp();
                    self.emit_slice_expr(&args[0], ctx, out)?;
                    out.push(0x1a); // drop old len
                    out.push(0x21);
                    write_uleb(out, tmp_ptr);
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x21);
                    write_uleb(out, tmp_lo);
                    // push new ptr = tmp_ptr + tmp_lo * elem_size
                    out.push(0x20);
                    write_uleb(out, tmp_ptr);
                    out.push(0x20);
                    write_uleb(out, tmp_lo);
                    self.emit_scale_top(elem_size, out);
                    out.push(0x7c);
                    // push new len = hi - tmp_lo
                    self.emit_expr(&args[2], ctx, out)?;
                    out.push(0x20);
                    write_uleb(out, tmp_lo);
                    out.push(0x7d); // i64.sub
                    return Ok(());
                }
                // User function returning Slice<T>: returns ptr on stack and len in global 1!
                self.emit_user_call(callee, args, ctx, out)?;
                out.push(0x23); // global.get 1 ($ret1 = len)
                write_uleb(out, 1);
                Ok(())
            }
            _ => Err(format!(
                "wasm: expression '{}' does not produce a Slice",
                expr.to_source()
            )),
        }
    }

    fn emit_base_ptr_of_indexable(
        &mut self,
        arr: &Expr,
        arr_ty: &Type,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if matches!(arr_ty, Type::Slice(_)) {
            if let ExprKind::Var(vname) = &arr.kind {
                if let Some(&(p_loc, _)) = ctx.slice_locals.get(vname) {
                    out.push(0x20);
                    write_uleb(out, p_loc);
                    return Ok(());
                }
            }
            self.emit_slice_expr(arr, ctx, out)?;
            out.push(0x1a); // drop len, leave ptr
            Ok(())
        } else {
            self.emit_expr(arr, ctx, out)
        }
    }

    fn emit_user_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        self.emit_user_call_with_sret(callee, args, None, ctx, out)
    }

    fn emit_user_call_with_sret(
        &mut self,
        callee: &str,
        args: &[Expr],
        sret_dest: Option<(u32, i32)>,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        let fidx = *self
            .fn_indices
            .get(callee)
            .ok_or_else(|| format!("wasm: unknown function '{}'", callee))?;
        let param_types: Vec<Type> = self
            .fn_map
            .get(callee)
            .map(|f| f.params.iter().map(|p| p.ty.clone()).collect())
            .unwrap_or_default();
        if let Some((base_loc, off)) = sret_dest {
            out.push(0x20);
            write_uleb(out, base_loc);
            if off != 0 {
                out.push(0x42);
                write_sleb(out, off as i64);
                out.push(0x7c); // i64.add
            }
        }
        for (i, a) in args.iter().enumerate() {
            if matches!(param_types.get(i), Some(Type::Slice(_))) {
                self.emit_slice_expr(a, ctx, out)?;
            } else {
                self.emit_expr(a, ctx, out)?;
            }
        }
        out.push(0x10); // call
        write_uleb(out, fidx);
        Ok(())
    }

    fn emit_stmt(
        &mut self,
        stmt: &Stmt,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        match &stmt.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                let eff_ty = infer_effective_let_type(
                    ty,
                    value,
                    &self.fn_map,
                    &ctx.var_types,
                    &self.layouts,
                    &self.consts,
                );
                self.alloc_let_slot(name, &eff_ty, ctx, out)?;
                self.emit_store_let_value(name, &eff_ty, value, ctx, out)?;
            }
            StmtKind::LetMatch {
                name,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                let eff_ty = infer_effective_let_match_type(
                    ty,
                    arms,
                    &self.fn_map,
                    &ctx.var_types,
                    &self.layouts,
                    &self.consts,
                );
                let is_payload = matches!(
                    self.infer_expr_type(scrutinee, ctx),
                    Some(Type::Enum(ref ename)) if self.layouts.is_payload_enum(ename)
                );
                let tmp = ctx.alloc_temp();
                self.emit_expr(scrutinee, ctx, out)?;
                out.push(0x21);
                write_uleb(out, tmp);
                self.alloc_let_slot(name, &eff_ty, ctx, out)?;
                self.emit_match_arms(
                    tmp,
                    is_payload,
                    arms,
                    Some((name.as_str(), &eff_ty)),
                    ctx,
                    out,
                )?;
            }
            StmtKind::Assign { name, value } => {
                let var_ty = ctx.var_types.get(name).cloned();
                if matches!(var_ty, Some(Type::Slice(_))) {
                    let (p_loc, l_loc) = ctx.alloc_slice_local(name);
                    self.emit_slice_expr(value, ctx, out)?;
                    out.push(0x21);
                    write_uleb(out, l_loc);
                    out.push(0x21);
                    write_uleb(out, p_loc);
                    return Ok(());
                }
                if let Some(ref ty) = var_ty {
                    if self.layouts.is_aggregate_type(ty) {
                        let dest_loc = *ctx
                            .locals
                            .get(name)
                            .ok_or_else(|| format!("wasm: unknown var '{}'", name))?;
                        let sz = self.layouts.type_size(ty)?;
                        let rel = ctx.alloc_frame_slot(sz)?;
                        let tmp_loc = ctx.alloc_temp();
                        let fp = ctx
                            .fp_local
                            .ok_or("wasm: missing frame pointer for aggregate assign")?;
                        out.push(0x20);
                        write_uleb(out, fp);
                        if rel != 0 {
                            out.push(0x42);
                            write_sleb(out, rel as i64);
                            out.push(0x7c); // i64.add
                        }
                        out.push(0x21);
                        write_uleb(out, tmp_loc);
                        self.emit_init_at_addr(tmp_loc, 0, ty, value, ctx, out)?;
                        self.emit_memcpy(dest_loc, 0, tmp_loc, sz, ctx, out);
                        return Ok(());
                    }
                }
                let loc = ctx.alloc_local(name);
                let is_u8 = var_ty == Some(Type::U8);
                let skip_mask = !is_u8 || self.expr_guaranteed_u8(value, ctx);
                self.emit_expr(value, ctx, out)?;
                if !skip_mask {
                    out.push(0x42);
                    write_sleb(out, 255);
                    out.push(0x83);
                }
                out.push(0x21);
                write_uleb(out, loc);
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let base_ty = ctx
                    .var_types
                    .get(target)
                    .cloned()
                    .ok_or_else(|| format!("wasm: '{}' is not a struct", target))?;
                let ptr_local = *ctx
                    .locals
                    .get(target)
                    .ok_or_else(|| format!("wasm: unknown struct var '{}'", target))?;
                let (total_off, final_ty) = self.layouts.resolve_field_chain(&base_ty, fields)?;
                if self.layouts.is_aggregate_type(&final_ty) {
                    let sz = self.layouts.type_size(&final_ty)?;
                    let rel = ctx.alloc_frame_slot(sz)?;
                    let tmp_loc = ctx.alloc_temp();
                    let fp = ctx
                        .fp_local
                        .ok_or("wasm: missing frame pointer for aggregate field assign")?;
                    out.push(0x20);
                    write_uleb(out, fp);
                    if rel != 0 {
                        out.push(0x42);
                        write_sleb(out, rel as i64);
                        out.push(0x7c); // i64.add
                    }
                    out.push(0x21);
                    write_uleb(out, tmp_loc);
                    self.emit_init_at_addr(tmp_loc, 0, &final_ty, value, ctx, out)?;
                    self.emit_memcpy(ptr_local, total_off, tmp_loc, sz, ctx, out);
                } else {
                    self.emit_init_at_addr(ptr_local, total_off, &final_ty, value, ctx, out)?;
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                let arr_ty = ctx.var_types.get(array).cloned();
                let elem_ty = match &arr_ty {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => (**e).clone(),
                    _ => Type::I64,
                };
                let ptr_loc = if matches!(arr_ty, Some(Type::Slice(_))) {
                    ctx.slice_locals
                        .get(array)
                        .map(|(p, _)| *p)
                        .ok_or_else(|| format!("wasm: unknown slice '{}'", array))?
                } else {
                    *ctx.locals
                        .get(array)
                        .ok_or_else(|| format!("wasm: unknown array '{}'", array))?
                };
                if elem_ty == Type::U8 {
                    out.push(0x20);
                    write_uleb(out, ptr_loc);
                    self.emit_expr(index, ctx, out)?;
                    out.push(0x7c); // i64.add (stride 1)
                    out.push(0xa7); // i32.wrap_i64
                    self.emit_expr(value, ctx, out)?;
                    out.extend_from_slice(&[0x3c, 0x00, 0x00]); // i64.store8
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    out.push(0x20);
                    write_uleb(out, ptr_loc);
                    self.emit_expr(index, ctx, out)?;
                    out.push(0x42);
                    write_sleb(out, 3);
                    out.push(0x86); // i64.shl
                    out.push(0x7c); // i64.add
                    out.push(0xa7); // i32.wrap_i64
                    self.emit_expr(value, ctx, out)?;
                    out.extend_from_slice(&[0x37, 0x03, 0x00]); // i64.store
                } else {
                    let esize = self.layouts.type_size(&elem_ty)?;
                    let elem_ptr = ctx.alloc_temp();
                    out.push(0x20);
                    write_uleb(out, ptr_loc);
                    self.emit_expr(index, ctx, out)?;
                    self.emit_scale_top(esize, out);
                    out.push(0x7c);
                    out.push(0x21);
                    write_uleb(out, elem_ptr);
                    self.emit_init_at_addr(elem_ptr, 0, &elem_ty, value, ctx, out)?;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.emit_expr(cond, ctx, out)?;
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x52); // i64.ne -> i32
                out.push(0x04); // if
                out.push(0x40); // void
                for d in ctx.loop_break_depth.iter_mut() {
                    *d += 1;
                }
                for s in then_body {
                    self.emit_stmt(s, ctx, out)?;
                }
                if !else_body.is_empty() {
                    out.push(0x05); // else
                    for s in else_body {
                        self.emit_stmt(s, ctx, out)?;
                    }
                }
                for d in ctx.loop_break_depth.iter_mut() {
                    *d -= 1;
                }
                out.push(0x0b); // end
            }
            StmtKind::Match { scrutinee, arms } => {
                let is_payload = matches!(
                    self.infer_expr_type(scrutinee, ctx),
                    Some(Type::Enum(ref ename)) if self.layouts.is_payload_enum(ename)
                );
                let tmp = ctx.alloc_temp();
                self.emit_expr(scrutinee, ctx, out)?;
                out.push(0x21);
                write_uleb(out, tmp);
                self.emit_match_arms(tmp, is_payload, arms, None, ctx, out)?;
            }
            StmtKind::While { cond, body, .. } => {
                out.push(0x02); // block
                out.push(0x40);
                out.push(0x03); // loop
                out.push(0x40);
                for d in ctx.loop_break_depth.iter_mut() {
                    *d += 2;
                }
                ctx.loop_break_depth.push(1);

                self.emit_expr(cond, ctx, out)?;
                out.push(0x50); // i64.eqz -> i32
                out.push(0x0d); // br_if 1 ($exit)
                write_uleb(out, 1);

                for s in body {
                    self.emit_stmt(s, ctx, out)?;
                }
                out.push(0x0c); // br 0 ($cont)
                write_uleb(out, 0);

                ctx.loop_break_depth.pop();
                for d in ctx.loop_break_depth.iter_mut() {
                    *d -= 2;
                }
                out.push(0x0b); // end loop
                out.push(0x0b); // end block
            }
            StmtKind::Break => {
                if let Some(&depth) = ctx.loop_break_depth.last() {
                    out.push(0x0c); // br depth
                    write_uleb(out, depth);
                }
            }
            StmtKind::Return(e) => {
                self.emit_return_value(e, ctx, out)?;
                self.emit_sp_restore(ctx, out);
                out.push(0x0f); // return
            }
            StmtKind::Expr(e) => {
                self.emit_expr(e, ctx, out)?;
                out.push(0x1a); // drop
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
        Ok(())
    }

    fn alloc_let_slot(
        &mut self,
        name: &str,
        ty: &Type,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        ctx.var_types.insert(name.to_string(), ty.clone());
        if self.layouts.is_aggregate_type(ty) {
            let sz = self.layouts.type_size(ty)?;
            let rel = ctx.alloc_frame_slot(sz)?;
            let loc = ctx.alloc_local(name);
            let fp = ctx
                .fp_local
                .ok_or("wasm: missing frame pointer for aggregate local")?;
            // local[name] = $fp + rel
            out.push(0x20);
            write_uleb(out, fp);
            if rel != 0 {
                out.push(0x42);
                write_sleb(out, rel as i64);
                out.push(0x7c); // i64.add
            }
            out.push(0x21); // local.set
            write_uleb(out, loc);
        } else if matches!(ty, Type::Slice(_)) {
            ctx.alloc_slice_local(name);
        } else {
            ctx.alloc_local(name);
        }
        Ok(())
    }

    fn emit_store_let_value(
        &mut self,
        name: &str,
        ty: &Type,
        value: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if self.layouts.is_aggregate_type(ty) {
            let loc = *ctx
                .locals
                .get(name)
                .ok_or_else(|| format!("wasm: missing local slot for '{}'", name))?;
            self.emit_init_at_addr(loc, 0, ty, value, ctx, out)?;
        } else if matches!(ty, Type::Slice(_)) {
            let (p_loc, l_loc) = *ctx
                .slice_locals
                .get(name)
                .ok_or_else(|| format!("wasm: missing slice slot for '{}'", name))?;
            self.emit_slice_expr(value, ctx, out)?;
            out.push(0x21);
            write_uleb(out, l_loc);
            out.push(0x21);
            write_uleb(out, p_loc);
        } else {
            let loc = *ctx
                .locals
                .get(name)
                .ok_or_else(|| format!("wasm: missing local slot for '{}'", name))?;
            let skip_mask = *ty != Type::U8 || self.expr_guaranteed_u8(value, ctx);
            self.emit_expr(value, ctx, out)?;
            if !skip_mask {
                out.push(0x42);
                write_sleb(out, 255);
                out.push(0x83); // i64.and
            }
            out.push(0x21); // local.set
            write_uleb(out, loc);
        }
        Ok(())
    }

    fn emit_match_arm_body(
        &mut self,
        body: &[Stmt],
        target: Option<(&str, &Type)>,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if let Some((name, ty)) = target {
            if let Some((last, prefix)) = body.split_last() {
                for s in prefix {
                    self.emit_stmt(s, ctx, out)?;
                }
                if let StmtKind::Expr(val) = &last.kind {
                    self.emit_store_let_value(name, ty, val, ctx, out)?;
                } else {
                    self.emit_stmt(last, ctx, out)?;
                }
            }
        } else {
            for s in body {
                self.emit_stmt(s, ctx, out)?;
            }
        }
        Ok(())
    }

    fn emit_bind_wasm_arm_payload(
        &mut self,
        scr_local: u32,
        arm: &MatchArm,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<Option<(String, Option<u32>, Option<(u32, u32)>, Option<Type>)>, String> {
        let Some((bname, bty)) = resolve_match_arm_binding_type(arm, &self.layouts) else {
            return Ok(None);
        };
        let prev_loc = ctx.locals.remove(&bname);
        let prev_slice = ctx.slice_locals.remove(&bname);
        let prev_ty = ctx.var_types.insert(bname.clone(), bty.clone());

        match &bty {
            Type::U8 => {
                let loc = ctx.alloc_raw_local();
                ctx.locals.insert(bname.clone(), loc);
                out.push(0x20);
                write_uleb(out, scr_local);
                out.push(0xa7);
                out.push(0x31); // i64.load8_u
                out.push(0x00);
                write_uleb(out, 8);
                out.push(0x21);
                write_uleb(out, loc);
            }
            Type::Slice(_) => {
                let p_loc = ctx.alloc_raw_local();
                let l_loc = ctx.alloc_raw_local();
                ctx.slice_locals.insert(bname.clone(), (p_loc, l_loc));
                // ptr = [scr + 8]
                out.push(0x20);
                write_uleb(out, scr_local);
                out.push(0xa7);
                out.push(0x29); // i64.load
                out.push(0x03);
                write_uleb(out, 8);
                out.push(0x21);
                write_uleb(out, p_loc);
                // len = [scr + 16]
                out.push(0x20);
                write_uleb(out, scr_local);
                out.push(0xa7);
                out.push(0x29); // i64.load
                out.push(0x03);
                write_uleb(out, 16);
                out.push(0x21);
                write_uleb(out, l_loc);
            }
            ty if self.layouts.is_aggregate_type(ty) => {
                let sz = self.layouts.type_size(ty)?;
                let rel = ctx.alloc_frame_slot(sz)?;
                let loc = ctx.alloc_raw_local();
                let fp = ctx
                    .fp_local
                    .ok_or("wasm: missing frame pointer for aggregate match binding")?;
                out.push(0x20);
                write_uleb(out, fp);
                if rel != 0 {
                    out.push(0x42);
                    write_sleb(out, rel as i64);
                    out.push(0x7c);
                }
                out.push(0x21);
                write_uleb(out, loc);
                let src_tmp = ctx.alloc_temp();
                out.push(0x20);
                write_uleb(out, scr_local);
                out.push(0x42);
                write_sleb(out, 8);
                out.push(0x7c);
                out.push(0x21);
                write_uleb(out, src_tmp);
                self.emit_memcpy(loc, 0, src_tmp, sz, ctx, out);
                ctx.locals.insert(bname.clone(), loc);
            }
            _ => {
                let loc = ctx.alloc_raw_local();
                ctx.locals.insert(bname.clone(), loc);
                out.push(0x20);
                write_uleb(out, scr_local);
                out.push(0xa7);
                out.push(0x29); // i64.load
                out.push(0x03);
                write_uleb(out, 8);
                out.push(0x21);
                write_uleb(out, loc);
            }
        }

        Ok(Some((bname, prev_loc, prev_slice, prev_ty)))
    }

    fn restore_wasm_arm_binding(
        ctx: &mut WasmFnCtx,
        saved: Option<(String, Option<u32>, Option<(u32, u32)>, Option<Type>)>,
    ) {
        if let Some((bname, prev_loc, prev_slice, prev_ty)) = saved {
            ctx.locals.remove(&bname);
            ctx.slice_locals.remove(&bname);
            if let Some(l) = prev_loc {
                ctx.locals.insert(bname.clone(), l);
            }
            if let Some(s) = prev_slice {
                ctx.slice_locals.insert(bname.clone(), s);
            }
            match prev_ty {
                Some(t) => {
                    ctx.var_types.insert(bname, t);
                }
                None => {
                    ctx.var_types.remove(&bname);
                }
            }
        }
    }

    fn emit_match_pattern_tag(
        &mut self,
        pat: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if let ExprKind::EnumVariant {
            enum_name, variant, ..
        } = &pat.kind
        {
            let tag = self
                .enums
                .get(enum_name)
                .and_then(|m| m.get(variant))
                .copied()
                .ok_or_else(|| format!("wasm: unknown variant {}::{}", enum_name, variant))?;
            out.push(0x42);
            write_sleb(out, tag);
            return Ok(());
        }
        self.emit_expr(pat, ctx, out)
    }

    fn emit_match_arms(
        &mut self,
        scr_local: u32,
        is_payload_scrutinee: bool,
        arms: &[MatchArm],
        target: Option<(&str, &Type)>,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if arms.is_empty() {
            return Ok(());
        }
        let first = &arms[0];
        if let Some(ref pat) = first.pattern {
            out.push(0x20);
            write_uleb(out, scr_local);
            if is_payload_scrutinee {
                out.push(0xa7); // i32.wrap_i64
                out.extend_from_slice(&[0x29, 0x03, 0x00]); // i64.load offset=0 (tag)
            }
            self.emit_match_pattern_tag(pat, ctx, out)?;
            out.push(0x51); // i64.eq -> i32
            out.push(0x04); // if
            out.push(0x40);
            for d in ctx.loop_break_depth.iter_mut() {
                *d += 1;
            }
            let saved_bind = if is_payload_scrutinee {
                self.emit_bind_wasm_arm_payload(scr_local, first, ctx, out)?
            } else {
                None
            };
            self.emit_match_arm_body(&first.body, target, ctx, out)?;
            Self::restore_wasm_arm_binding(ctx, saved_bind);
            if arms.len() > 1 {
                out.push(0x05); // else
                self.emit_match_arms(scr_local, is_payload_scrutinee, &arms[1..], target, ctx, out)?;
            }
            for d in ctx.loop_break_depth.iter_mut() {
                *d -= 1;
            }
            out.push(0x0b);
        } else {
            self.emit_match_arm_body(&first.body, target, ctx, out)?;
        }
        Ok(())
    }

    fn emit_expr(
        &mut self,
        expr: &Expr,
        ctx: &mut WasmFnCtx,
        out: &mut Vec<u8>,
    ) -> Result<(), String> {
        if let Some(cv) = self.try_eval_const(expr, ctx) {
            out.push(0x42); // i64.const
            write_sleb(out, cv);
            return Ok(());
        }
        match &expr.kind {
            ExprKind::Int(n) => {
                out.push(0x42);
                write_sleb(out, *n);
            }
            ExprKind::Bool(b) => {
                out.push(0x42);
                write_sleb(out, if *b { 1 } else { 0 });
            }
            ExprKind::Str(s) => {
                let addr = self.intern_string(s);
                out.push(0x42);
                write_sleb(out, addr as i64);
            }
            ExprKind::ArrayRepeatConst(_, name) => {
                return Err(format!(
                    "wasm: unresolved ArrayRepeatConst length constant '{}'",
                    name
                ));
            }
            ExprKind::Unit
            | ExprKind::NewResource { .. }
            | ExprKind::ArrayLit(_)
            | ExprKind::ArrayRepeat(_, _) => {
                out.push(0x42);
                write_sleb(out, 0);
            }
            ExprKind::StructLit { name, .. } => {
                let ty = Type::Struct(name.clone());
                let sz = self.layouts.type_size(&ty)?;
                let rel = ctx.alloc_frame_slot(sz)?;
                let tmp = ctx.alloc_temp();
                let fp = ctx
                    .fp_local
                    .ok_or("wasm: missing frame pointer for struct rvalue")?;
                out.push(0x20);
                write_uleb(out, fp);
                if rel != 0 {
                    out.push(0x42);
                    write_sleb(out, rel as i64);
                    out.push(0x7c);
                }
                out.push(0x21);
                write_uleb(out, tmp);
                self.emit_init_at_addr(tmp, 0, &ty, expr, ctx, out)?;
                out.push(0x20);
                write_uleb(out, tmp);
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                ..
            } => {
                if self.layouts.is_payload_enum(enum_name) {
                    let ty = Type::Enum(enum_name.clone());
                    let sz = self.layouts.type_size(&ty)?;
                    let rel = ctx.alloc_frame_slot(sz)?;
                    let tmp = ctx.alloc_temp();
                    let fp = ctx
                        .fp_local
                        .ok_or("wasm: missing frame pointer for payload enum rvalue")?;
                    out.push(0x20);
                    write_uleb(out, fp);
                    if rel != 0 {
                        out.push(0x42);
                        write_sleb(out, rel as i64);
                        out.push(0x7c);
                    }
                    out.push(0x21);
                    write_uleb(out, tmp);
                    self.emit_init_at_addr(tmp, 0, &ty, expr, ctx, out)?;
                    out.push(0x20);
                    write_uleb(out, tmp);
                } else {
                    let tag = self
                        .enums
                        .get(enum_name)
                        .and_then(|m| m.get(variant))
                        .copied()
                        .ok_or_else(|| format!("wasm: unknown variant {}::{}", enum_name, variant))?;
                    out.push(0x42);
                    write_sleb(out, tag);
                }
            }
            ExprKind::Var(name) => {
                if let Some(&loc) = ctx.locals.get(name) {
                    out.push(0x20); // local.get
                    write_uleb(out, loc);
                } else if let Some(&(p_loc, _)) = ctx.slice_locals.get(name) {
                    out.push(0x20);
                    write_uleb(out, p_loc);
                } else if let Some(cv) = self.consts.get_i64(name) {
                    out.push(0x42);
                    write_sleb(out, cv);
                } else if let Some(s) = self.consts.get_str(name).map(|s| s.to_string()) {
                    let addr = self.intern_string(&s);
                    out.push(0x42);
                    write_sleb(out, addr as i64);
                } else {
                    return Err(format!("wasm: unknown var '{}'", name));
                }
            }
            ExprKind::FieldAccess(_, _) => {
                let (root, fields) = flatten_field_access(expr);
                let root_ty = self
                    .infer_expr_type(root, ctx)
                    .ok_or_else(|| "wasm: cannot infer type of field access base".to_string())?;

                // Fast path: `s.len` or `s.ptr` on any Slice expression!
                if matches!(root_ty, Type::Slice(_)) && fields.len() == 1 {
                    match fields[0].as_str() {
                        "len" => {
                            if let ExprKind::Var(vname) = &root.kind {
                                if let Some(&(_, l_loc)) = ctx.slice_locals.get(vname) {
                                    out.push(0x20);
                                    write_uleb(out, l_loc);
                                    return Ok(());
                                }
                            }
                            let tmp_len = ctx.alloc_temp();
                            self.emit_slice_expr(root, ctx, out)?;
                            out.push(0x21);
                            write_uleb(out, tmp_len);
                            out.push(0x1a); // drop ptr
                            out.push(0x20);
                            write_uleb(out, tmp_len);
                            return Ok(());
                        }
                        "ptr" => {
                            if let ExprKind::Var(vname) = &root.kind {
                                if let Some(&(p_loc, _)) = ctx.slice_locals.get(vname) {
                                    out.push(0x20);
                                    write_uleb(out, p_loc);
                                    return Ok(());
                                }
                            }
                            self.emit_slice_expr(root, ctx, out)?;
                            out.push(0x1a); // drop len
                            return Ok(());
                        }
                        other => return Err(format!("wasm: Slice has no field '{}'", other)),
                    }
                }

                let (total_off, final_ty) = self.layouts.resolve_field_chain(&root_ty, &fields)?;
                self.emit_expr(root, ctx, out)?;
                if final_ty == Type::U8 {
                    out.push(0xa7); // i32.wrap_i64
                    out.push(0x31); // i64.load8_u
                    out.push(0x00); // align=1
                    write_uleb(out, total_off as u32);
                } else if self.layouts.is_aggregate_type(&final_ty) {
                    if total_off != 0 {
                        out.push(0x42);
                        write_sleb(out, total_off as i64);
                        out.push(0x7c); // i64.add (address of nested aggregate)
                    }
                } else {
                    out.push(0xa7); // i32.wrap_i64
                    out.push(0x29); // i64.load
                    out.push(0x03); // align=8
                    write_uleb(out, total_off as u32);
                }
            }
            ExprKind::Index(arr, idx) => {
                let arr_ty = self.infer_expr_type(arr, ctx);
                let elem_ty = match &arr_ty {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => (**e).clone(),
                    _ => Type::I64,
                };
                let base_ty = arr_ty.unwrap_or_else(|| Type::Array(Box::new(elem_ty.clone()), 0));
                self.emit_base_ptr_of_indexable(arr, &base_ty, ctx, out)?;
                self.emit_expr(idx, ctx, out)?;
                if elem_ty == Type::U8 {
                    out.push(0x7c); // i64.add (stride 1)
                    out.push(0xa7); // i32.wrap_i64
                    out.extend_from_slice(&[0x31, 0x00, 0x00]); // i64.load8_u (ZERO bounds checks!)
                } else if self.layouts.is_scalar8_type(&elem_ty) {
                    out.push(0x42);
                    write_sleb(out, 3);
                    out.push(0x86); // i64.shl
                    out.push(0x7c); // i64.add
                    out.push(0xa7); // i32.wrap_i64
                    out.extend_from_slice(&[0x29, 0x03, 0x00]); // i64.load (ZERO bounds checks!)
                } else {
                    // Aggregate element (Struct/Array/PayloadEnum): return element address
                    let esize = self.layouts.type_size(&elem_ty)?;
                    self.emit_scale_top(esize, out);
                    out.push(0x7c); // i64.add
                }
            }
            ExprKind::UnOp(UnOp::Neg, x) => {
                out.push(0x42);
                write_sleb(out, 0);
                self.emit_expr(x, ctx, out)?;
                out.push(0x7d); // i64.sub
            }
            ExprKind::UnOp(UnOp::Not, x) => {
                self.emit_expr(x, ctx, out)?;
                out.push(0x50); // i64.eqz -> i32
                out.push(0xad); // i64.extend_i32_u
            }
            ExprKind::BinOp(BinOp::And, l, r) => {
                self.emit_expr(l, ctx, out)?;
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x52); // i64.ne -> i32
                out.push(0x04); // if (result i64)
                out.push(0x7e); // i64
                for d in ctx.loop_break_depth.iter_mut() {
                    *d += 1;
                }
                self.emit_expr(r, ctx, out)?;
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x52);
                out.push(0xad);
                out.push(0x05); // else
                out.push(0x42);
                write_sleb(out, 0);
                for d in ctx.loop_break_depth.iter_mut() {
                    *d -= 1;
                }
                out.push(0x0b); // end
            }
            ExprKind::BinOp(BinOp::Or, l, r) => {
                self.emit_expr(l, ctx, out)?;
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x52);
                out.push(0x04); // if (result i64)
                out.push(0x7e);
                for d in ctx.loop_break_depth.iter_mut() {
                    *d += 1;
                }
                out.push(0x42);
                write_sleb(out, 1);
                out.push(0x05); // else
                self.emit_expr(r, ctx, out)?;
                out.push(0x42);
                write_sleb(out, 0);
                out.push(0x52);
                out.push(0xad);
                for d in ctx.loop_break_depth.iter_mut() {
                    *d -= 1;
                }
                out.push(0x0b); // end
            }
            ExprKind::BinOp(op, l, r) => {
                self.emit_expr(l, ctx, out)?;
                self.emit_expr(r, ctx, out)?;
                match op {
                    BinOp::Add => out.push(0x7c),
                    BinOp::Sub => out.push(0x7d),
                    BinOp::Mul => out.push(0x7e),
                    BinOp::Div => out.push(0x7f), // i64.div_s
                    BinOp::Mod => out.push(0x81), // i64.rem_s
                    BinOp::BitAnd => out.push(0x83),
                    BinOp::BitOr => out.push(0x84),
                    BinOp::BitXor => out.push(0x85),
                    BinOp::Shl => out.push(0x86),
                    BinOp::Shr => out.push(0x88), // i64.shr_u
                    BinOp::Eq => {
                        out.push(0x51);
                        out.push(0xad);
                    }
                    BinOp::Ne => {
                        out.push(0x52);
                        out.push(0xad);
                    }
                    BinOp::Lt => {
                        out.push(0x53);
                        out.push(0xad);
                    }
                    BinOp::Gt => {
                        out.push(0x55);
                        out.push(0xad);
                    }
                    BinOp::Le => {
                        out.push(0x57);
                        out.push(0xad);
                    }
                    BinOp::Ge => {
                        out.push(0x59);
                        out.push(0xad);
                    }
                    BinOp::And | BinOp::Or => unreachable!(),
                }
            }
            ExprKind::Call { callee, args } => {
                // Slice builtins
                if callee == "slice.len" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                        out.push(0x42);
                        write_sleb(out, s.len() as i64);
                        return Ok(());
                    }
                    if let ExprKind::Var(vname) = &args[0].kind {
                        if let Some(&(_, l_loc)) = ctx.slice_locals.get(vname) {
                            out.push(0x20);
                            write_uleb(out, l_loc);
                            return Ok(());
                        }
                    }
                    let tmp_len = ctx.alloc_temp();
                    self.emit_slice_expr(&args[0], ctx, out)?;
                    out.push(0x21);
                    write_uleb(out, tmp_len);
                    out.push(0x1a); // drop ptr
                    out.push(0x20);
                    write_uleb(out, tmp_len);
                    return Ok(());
                }
                if callee == "slice.ptr" && args.len() == 1 {
                    if let ExprKind::Var(vname) = &args[0].kind {
                        if let Some(&(p_loc, _)) = ctx.slice_locals.get(vname) {
                            out.push(0x20);
                            write_uleb(out, p_loc);
                            return Ok(());
                        }
                    }
                    self.emit_slice_expr(&args[0], ctx, out)?;
                    out.push(0x1a); // drop len
                    return Ok(());
                }
                if callee == "slice.load_u8" && args.len() == 2 {
                    self.emit_base_ptr_of_indexable(
                        &args[0],
                        &Type::Slice(Box::new(Type::U8)),
                        ctx,
                        out,
                    )?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c); // i64.add
                    out.push(0xa7); // i32.wrap_i64
                    out.extend_from_slice(&[0x31, 0x00, 0x00]); // i64.load8_u
                    return Ok(());
                }
                if callee == "slice.store_u8" && args.len() == 3 {
                    self.emit_base_ptr_of_indexable(
                        &args[0],
                        &Type::Slice(Box::new(Type::U8)),
                        ctx,
                        out,
                    )?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c);
                    out.push(0xa7);
                    self.emit_expr(&args[2], ctx, out)?;
                    out.extend_from_slice(&[0x3c, 0x00, 0x00]); // i64.store8
                    out.push(0x42);
                    write_sleb(out, 0);
                    return Ok(());
                }
                if callee == "slice.load_i64" && args.len() == 2 {
                    self.emit_base_ptr_of_indexable(
                        &args[0],
                        &Type::Slice(Box::new(Type::I64)),
                        ctx,
                        out,
                    )?;
                    self.emit_expr(&args[1], ctx, out)?;
                    self.emit_scale_top(8, out);
                    out.push(0x7c);
                    out.push(0xa7);
                    out.extend_from_slice(&[0x29, 0x03, 0x00]); // i64.load
                    return Ok(());
                }
                if callee == "slice.store_i64" && args.len() == 3 {
                    self.emit_base_ptr_of_indexable(
                        &args[0],
                        &Type::Slice(Box::new(Type::I64)),
                        ctx,
                        out,
                    )?;
                    self.emit_expr(&args[1], ctx, out)?;
                    self.emit_scale_top(8, out);
                    out.push(0x7c);
                    out.push(0xa7);
                    self.emit_expr(&args[2], ctx, out)?;
                    out.extend_from_slice(&[0x37, 0x03, 0x00]); // i64.store
                    out.push(0x42);
                    write_sleb(out, 0);
                    return Ok(());
                }
                // Pure linear memory intrinsics
                if callee == "mem.load_u8" && args.len() == 2 {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c);
                    out.push(0xa7);
                    out.extend_from_slice(&[0x31, 0x00, 0x00]);
                    return Ok(());
                }
                if callee == "mem.store_u8" && args.len() == 3 {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c);
                    out.push(0xa7);
                    self.emit_expr(&args[2], ctx, out)?;
                    out.extend_from_slice(&[0x3c, 0x00, 0x00]);
                    out.push(0x42);
                    write_sleb(out, 0);
                    return Ok(());
                }
                if (callee == "mem.load_i64" || callee == "mem.load_u64") && args.len() == 2 {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c);
                    out.push(0xa7);
                    out.extend_from_slice(&[0x29, 0x03, 0x00]);
                    return Ok(());
                }
                if (callee == "mem.store_i64" || callee == "mem.store_u64") && args.len() == 3 {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x7c);
                    out.push(0xa7);
                    self.emit_expr(&args[2], ctx, out)?;
                    out.extend_from_slice(&[0x37, 0x03, 0x00]);
                    out.push(0x42);
                    write_sleb(out, 0);
                    return Ok(());
                }

                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) && args.len() == 2
                {
                    self.emit_expr(&args[0], ctx, out)?;
                    self.emit_expr(&args[1], ctx, out)?;
                    match callee.as_str() {
                        "wrapping_add" => out.push(0x7c),
                        "wrapping_sub" => out.push(0x7d),
                        _ => out.push(0x7e),
                    }
                    return Ok(());
                }
                if callee == "str.ptr" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx).map(|s| s.to_string())
                    {
                        let addr = self.intern_string(&s);
                        out.push(0x42);
                        write_sleb(out, addr as i64);
                        return Ok(());
                    }
                }
                if callee == "str.len" && args.len() == 1 {
                    if let Some(s) = self.resolve_str_literal(&args[0], ctx) {
                        out.push(0x42);
                        write_sleb(out, s.len() as i64);
                        return Ok(());
                    }
                }
                if (callee == "min" || callee == "max" || callee == "sat_sub") && args.len() == 2 {
                    let ta = ctx.alloc_temp();
                    let tb = ctx.alloc_temp();
                    self.emit_expr(&args[0], ctx, out)?;
                    out.push(0x21);
                    write_uleb(out, ta);
                    self.emit_expr(&args[1], ctx, out)?;
                    out.push(0x21);
                    write_uleb(out, tb);
                    if callee == "min" {
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x53); // i64.lt_s
                        out.push(0x1b); // select
                    } else if callee == "max" {
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x55); // i64.gt_s
                        out.push(0x1b); // select
                    } else {
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x7d); // a - b
                        out.push(0x42);
                        write_sleb(out, 0);
                        out.push(0x20);
                        write_uleb(out, ta);
                        out.push(0x20);
                        write_uleb(out, tb);
                        out.push(0x55); // a > b
                        out.push(0x1b); // select
                    }
                    return Ok(());
                }
                if let Some(target_fn) = self.fn_map.get(callee).cloned() {
                    if self.layouts.is_aggregate_type(&target_fn.ret_ty) {
                        let sz = self.layouts.type_size(&target_fn.ret_ty)?;
                        let rel = ctx.alloc_frame_slot(sz)?;
                        let tmp = ctx.alloc_temp();
                        let fp = ctx
                            .fp_local
                            .ok_or("wasm: missing frame pointer for sret call rvalue")?;
                        out.push(0x20);
                        write_uleb(out, fp);
                        if rel != 0 {
                            out.push(0x42);
                            write_sleb(out, rel as i64);
                            out.push(0x7c);
                        }
                        out.push(0x21);
                        write_uleb(out, tmp);
                        self.emit_user_call_with_sret(callee, args, Some((tmp, 0)), ctx, out)?;
                        return Ok(());
                    }
                }
                self.emit_user_call(callee, args, ctx, out)?;
            }
        }
        Ok(())
    }
}

fn collect_reachable_fns<'a>(program: &'a Program, layouts: &TypeLayouts) -> Vec<&'a FnDecl> {
    if !program.functions.iter().any(|f| f.name == "main") {
        return program.functions.iter().collect();
    }
    let fn_map: BTreeMap<&str, &FnDecl> = program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut worklist = vec!["main".to_string()];
    while let Some(name) = worklist.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(f) = fn_map.get(name.as_str()) {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees, layouts);
            for c in callees {
                if fn_map.contains_key(c.as_str()) && !visited.contains(&c) {
                    worklist.push(c);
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
    for s in stmts {
        match &s.kind {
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
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                collect_expr_callees(scrutinee, out, layouts);
                for a in arms {
                    if let Some(ref p) = a.pattern {
                        collect_expr_callees(p, out, layouts);
                    }
                    collect_stmt_callees(&a.body, out, layouts);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_callees(cond, out, layouts);
                collect_stmt_callees(body, out, layouts);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => collect_expr_callees(e, out, layouts),
            _ => {}
        }
    }
}

fn collect_expr_callees(e: &Expr, out: &mut BTreeSet<String>, layouts: &TypeLayouts) {
    match &e.kind {
        ExprKind::BinOp(_, l, r) => {
            collect_expr_callees(l, out, layouts);
            collect_expr_callees(r, out, layouts);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => collect_expr_callees(x, out, layouts),
        ExprKind::Index(a, i) => {
            collect_expr_callees(a, out, layouts);
            collect_expr_callees(i, out, layouts);
        }
        ExprKind::ArrayLit(es) => {
            for el in es {
                collect_expr_callees(el, out, layouts);
            }
        }
        ExprKind::StructLit { name, fields } => {
            for (_, fe) in fields {
                collect_expr_callees(fe, out, layouts);
            }
            if let Some(decl) = layouts.struct_decls.get(name) {
                for d in decl.defaults.iter().flatten() {
                    collect_expr_callees(d, out, layouts);
                }
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            collect_expr_callees(p, out, layouts);
        }
        ExprKind::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_expr_callees(a, out, layouts);
            }
        }
        _ => {}
    }
}

fn emit_section(out: &mut Vec<u8>, id: u8, data: &[u8]) {
    out.push(id);
    write_uleb(out, data.len() as u32);
    out.extend_from_slice(data);
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    write_uleb(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn write_uleb(out: &mut Vec<u8>, mut val: u32) {
    loop {
        let mut byte = (val & 0x7f) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn write_sleb(out: &mut Vec<u8>, mut val: i64) {
    loop {
        let mut byte = (val & 0x7f) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}
