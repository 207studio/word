mod abi;
mod num;
mod plan;
mod runtime;

use plan::{Body, Needs, Recorder, Reference};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use word_ast::ast::Program;
use word_c_abi::pal::PalSchemaV1;
use word_ir::{
    align_up_i32, BasicBlock, Inst, IntrinsicKind, IrExtern, IrFunc, IrModule, IrParam, IrRetTy,
    IrType, MemWidth, Terminator, ValueId,
};
use word_ir_lower::{compile_to_ir, LowerOptions};

const WORD_WRITE: &str = "word_write";
const WASM_STACK_TOP: i32 = 65536;
pub const WASM_RODATA_BASE: i32 = WASM_STACK_TOP;

pub struct CodegenWasm;

fn is_forbidden_wasm_intrinsic(kind: IntrinsicKind) -> bool {
    !matches!(kind, IntrinsicKind::Trap | IntrinsicKind::IoWriteFloat)
        && runtime::param_count(kind).is_none()
}

fn unsupported(what: &str) -> String {
    format!(
        "wasm: E_TARGET_UNSUPPORTED: {} is not supported on wasm32 target",
        what
    )
}

struct ModuleEnv {
    str_addrs: Vec<i32>,
    sp_global: Option<u32>,
    ret1_global: Option<u32>,
    imports: BTreeMap<String, (u32, IrExtern)>,
    func_count: u32,
    helpers: BTreeMap<IntrinsicKind, u32>,
}

impl ModuleEnv {
    fn func_index(&self, id: u32) -> Result<u32, String> {
        if id >= self.func_count {
            return Err(format!("wasm: unknown FuncId({})", id));
        }
        Ok(self.imports.len() as u32 + id)
    }
}

struct FnLayout {
    val_locals: Vec<Option<u32>>,
    sret_local: Option<u32>,
    fp_local: Option<u32>,
    pc_local: Option<u32>,
    mem_dst_local: Option<u32>,
    mem_src_local: Option<u32>,
    mem_idx_local: Option<u32>,
    extra_i64_count: u32,
    extra_i32_count: u32,
    slot_offsets: Vec<i32>,
    frame_bytes: i32,
    is_single_block: bool,
}

impl FnLayout {
    fn build(func: &IrFunc) -> Result<Self, String> {
        let mut val_locals: Vec<Option<u32>> = vec![None; func.value_types.len()];
        let mut next_local: u32 = 0;

        let sret_local = if matches!(func.ret_ty, IrRetTy::SRet(_)) {
            let idx = next_local;
            next_local += 1;
            Some(idx)
        } else {
            None
        };

        for p in &func.params {
            match *p {
                IrParam::Scalar { val, .. } | IrParam::AggPtr { ptr: val, .. } => {
                    val_locals[val.0 as usize] = Some(next_local);
                    next_local += 1;
                }
                IrParam::Slice { ptr, len, .. } => {
                    val_locals[ptr.0 as usize] = Some(next_local);
                    val_locals[len.0 as usize] = Some(next_local + 1);
                    next_local += 2;
                }
            }
        }

        let param_end = next_local;

        let mut needed_vals = vec![false; func.value_types.len()];
        let mut used_slots = vec![false; func.slots.len()];
        let mut has_memcopy = false;
        let mut has_memzero = false;
        for bb in &func.blocks {
            for &(v, _) in &bb.params {
                needed_vals[v.0 as usize] = true;
            }
            for inst in &bb.insts {
                match inst {
                    Inst::SlotAddr { slot, .. } => {
                        if let Some(flag) = used_slots.get_mut(slot.0 as usize) {
                            *flag = true;
                        }
                    }
                    Inst::MemCopy { size, .. } if *size > 0 => has_memcopy = true,
                    Inst::MemZero { size, .. } if *size > 0 => has_memzero = true,
                    _ => {}
                }
                for v in inst.defs() {
                    needed_vals[v.0 as usize] = true;
                }
                for v in inst.uses() {
                    needed_vals[v.0 as usize] = true;
                }
            }
            for v in bb.term.uses() {
                needed_vals[v.0 as usize] = true;
            }
        }

        for (i, &needed) in needed_vals.iter().enumerate() {
            if needed && val_locals[i].is_none() {
                val_locals[i] = Some(next_local);
                next_local += 1;
            }
        }

        let mut slot_offsets = vec![0i32; func.slots.len()];
        let mut cur_off = 0i32;
        let mut any_used_slot = false;
        for (i, slot) in func.slots.iter().enumerate() {
            if !used_slots[i] {
                continue;
            }
            any_used_slot = true;
            let align = slot.align.max(1);
            cur_off = align_up_i32(cur_off, align)?;
            slot_offsets[i] = cur_off;
            let sz = slot.size.max(0);
            cur_off = cur_off
                .checked_add(sz)
                .ok_or_else(|| "wasm: stack frame size overflow".to_string())?;
        }
        let frame_bytes = if !any_used_slot {
            0
        } else {
            align_up_i32(cur_off.max(1), 16)?
        };

        let fp_local = if frame_bytes > 0 {
            let idx = next_local;
            next_local += 1;
            Some(idx)
        } else {
            None
        };

        let extra_i64_count = next_local - param_end;

        let is_single_block = func.blocks.len() == 1
            && matches!(
                func.blocks[0].term,
                Terminator::Return { .. } | Terminator::Unreachable
            );

        let i32_start = next_local;
        let pc_local = if !is_single_block {
            let idx = next_local;
            next_local += 1;
            Some(idx)
        } else {
            None
        };

        let (mem_dst_local, mem_src_local, mem_idx_local) = if has_memcopy {
            let d = next_local;
            let s = next_local + 1;
            let i = next_local + 2;
            next_local += 3;
            (Some(d), Some(s), Some(i))
        } else if has_memzero {
            let d = next_local;
            let i = next_local + 1;
            next_local += 2;
            (Some(d), None, Some(i))
        } else {
            (None, None, None)
        };

        let extra_i32_count = next_local - i32_start;

        Ok(Self {
            val_locals,
            sret_local,
            fp_local,
            pc_local,
            mem_dst_local,
            mem_src_local,
            mem_idx_local,
            extra_i64_count,
            extra_i32_count,
            slot_offsets,
            frame_bytes,
            is_single_block,
        })
    }

    fn local(&self, v: ValueId) -> Result<u32, String> {
        self.val_locals
            .get(v.0 as usize)
            .and_then(|o| *o)
            .ok_or_else(|| format!("wasm: missing local for v{}", v.0))
    }
}

impl CodegenWasm {
    pub fn compile_to_wasm_bytes(program: &Program) -> Result<Vec<u8>, String> {
        abi::validate_pal_source(program)?;
        let module = compile_to_ir(
            program,
            LowerOptions {
                keep_pub_exports: true,
            },
        )?;
        compile_ir_module(&module)
    }

    pub fn compile_ir_to_wasm_bytes(module: &IrModule) -> Result<Vec<u8>, String> {
        compile_ir_module(module)
    }

    pub fn compile_to_wasm(program: &Program, out_path: &str) -> Result<usize, String> {
        let wasm = Self::compile_to_wasm_bytes(program)?;
        fs::write(out_path, &wasm).map_err(|e| format!("failed to write {}: {}", out_path, e))?;
        Ok(wasm.len())
    }
}

fn compile_ir_module(module: &IrModule) -> Result<Vec<u8>, String> {
    for &kind in &module.used_intrinsics {
        if is_forbidden_wasm_intrinsic(kind) {
            return Err(unsupported(&format!(
                "POSIX/OS/thread/hardware intrinsic '{:?}'",
                kind
            )));
        }
    }

    let needs = Needs::scan(module);
    let mut data_buf = Vec::new();
    let mut str_addrs = vec![0; module.strings.len()];
    for &id in &needs.strings {
        let s = module
            .strings
            .get(id as usize)
            .ok_or_else(|| format!("wasm: invalid StrId({id})"))?;
        let len_i32 = i32::try_from(data_buf.len())
            .map_err(|_| "wasm: .rodata section size overflow".to_string())?;
        let addr = WASM_RODATA_BASE
            .checked_add(len_i32)
            .ok_or_else(|| "wasm: .rodata address overflow".to_string())?;
        str_addrs[id as usize] = addr;
        data_buf.extend_from_slice(s.as_bytes());
        data_buf.push(0);
    }

    let mut externs: Vec<_> = module
        .externs
        .iter()
        .filter(|ext| {
            needs.imports.contains(ext.name.as_str()) || (needs.writer && ext.name == WORD_WRITE)
        })
        .cloned()
        .collect();
    if needs.writer {
        let writer = IrExtern {
            name: WORD_WRITE.into(),
            arg_tys: vec![IrType::Ptr, IrType::I32],
            ret_ty: IrType::I32,
        };
        if !externs.contains(&writer) {
            externs.push(writer);
        }
    }
    let mut imports = BTreeMap::new();
    for (i, ext) in externs.iter().enumerate() {
        if imports
            .insert(ext.name.clone(), (i as u32, ext.clone()))
            .is_some()
        {
            return Err(format!("wasm: duplicate extern symbol '{}'", ext.name));
        }
    }
    let defined: Vec<&str> = module
        .functions
        .iter()
        .filter_map(|f| f.export_name.as_deref())
        .filter(|name| imports.contains_key(*name))
        .collect();
    if !defined.is_empty() {
        return Err(format!(
            "wasm: extern symbols both imported and defined in this module: {}",
            defined.join(", ")
        ));
    }
    for (i, func) in module.functions.iter().enumerate() {
        if func.id.0 as usize != i {
            return Err(format!(
                "wasm: function '{}' has a non-dense FuncId",
                func.name
            ));
        }
    }

    let used_helpers = needs.helpers;
    let needs_memory = needs.memory;
    let sp_global = needs.stack.then_some(0);
    let ret1_global = needs.ret1.then_some(u32::from(needs.stack));

    let data_end = i32::try_from(data_buf.len())
        .ok()
        .and_then(|len| WASM_RODATA_BASE.checked_add(len))
        .ok_or_else(|| "wasm: .rodata address overflow".to_string())?;
    let (pal_base, static_end) = abi::reserve_pal(&module.functions, data_end)?;
    if pal_base.is_some() && !imports.is_empty() {
        return Err("wasm: E_PAL_BOUNDARY: PAL modules cannot import host functions".into());
    }
    let top_global = u32::from(sp_global.is_some()) + u32::from(ret1_global.is_some());
    let heap = if used_helpers.contains_key(&IntrinsicKind::MemAlloc)
        || used_helpers.contains_key(&IntrinsicKind::MemTryAlloc)
        || used_helpers.contains_key(&IntrinsicKind::MemRealloc)
        || used_helpers.contains_key(&IntrinsicKind::MemFree)
    {
        Some(runtime::Heap::place(static_end, top_global)?)
    } else {
        None
    };
    let helper_base = imports.len() + module.functions.len();
    let helpers = used_helpers
        .keys()
        .enumerate()
        .map(|(i, &kind)| (kind, (helper_base + i) as u32))
        .collect();

    let env = ModuleEnv {
        str_addrs,
        sp_global,
        ret1_global,
        imports,
        func_count: module.functions.len() as u32,
        helpers,
    };

    let mut recorder = Recorder::new(module, &externs, &env.helpers);
    let mut compiled_bodies = Vec::with_capacity(module.functions.len());
    for func in &module.functions {
        compiled_bodies.push(compile_func(func, &env)?);
    }

    let mut types = TypeTable::default();
    let mut import_type_indices = Vec::with_capacity(externs.len());
    for ext in &externs {
        import_type_indices.push(types.intern(abi::c_sig(&ext.arg_tys, ext.ret_ty)?));
    }
    let mut fn_type_indices: Vec<u32> = Vec::with_capacity(module.functions.len());
    for func in &module.functions {
        fn_type_indices.push(types.intern(abi::Sig {
            params: vec![abi::VAL_I64; func.abi_param_count()],
            results: vec![abi::VAL_I64],
        }));
    }

    for (&kind, &params) in &used_helpers {
        fn_type_indices.push(types.intern(abi::Sig {
            params: vec![abi::VAL_I64; params],
            results: vec![abi::VAL_I64],
        }));
        compiled_bodies.push(runtime::helper_body(kind, heap.as_ref())?);
    }

    let mut exports: Vec<(&str, u8, u32)> = Vec::new();
    if needs_memory {
        exports.push(("memory", 0x02, 0));
    }
    let pal_global = top_global + u32::from(heap.is_some());
    if pal_base.is_some() {
        exports.push((PalSchemaV1::PAGE_GLOBAL, 0x03, pal_global));
    }
    for (i, func) in module.functions.iter().enumerate() {
        let index = env.func_index(i as u32)?;
        if func.is_extern_c {
            let name = func.export_name.as_deref().ok_or_else(|| {
                format!(
                    "wasm: extern \"C\" function '{}' has no export name",
                    func.name
                )
            })?;
            let (sig, body) = abi::export_wrapper(func, index)?;
            let wrapper = env.imports.len() + fn_type_indices.len();
            fn_type_indices.push(types.intern(sig));
            recorder.wrapper(name);
            compiled_bodies.push(body);
            exports.push((name, 0x00, wrapper as u32));
        } else if func.name == "main" || func.is_pub {
            exports.push((&func.name, 0x00, index));
        }
    }
    let mut seen = BTreeSet::new();
    if let Some((name, _, _)) = exports.iter().find(|(name, _, _)| !seen.insert(*name)) {
        return Err(format!("wasm: duplicate export name '{}'", name));
    }

    let mut wasm = Vec::with_capacity(1024);
    wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);

    let mut type_sec = Vec::new();
    write_uleb(&mut type_sec, types.sigs.len() as u32);
    for sig in &types.sigs {
        type_sec.push(0x60);
        write_uleb(&mut type_sec, sig.params.len() as u32);
        type_sec.extend_from_slice(&sig.params);
        write_uleb(&mut type_sec, sig.results.len() as u32);
        type_sec.extend_from_slice(&sig.results);
    }
    recorder.section(&mut wasm, 1, &type_sec);

    if !externs.is_empty() {
        let mut imp_sec = Vec::new();
        write_uleb(&mut imp_sec, externs.len() as u32);
        for (ext, tidx) in externs.iter().zip(&import_type_indices) {
            let start = imp_sec.len();
            write_str(&mut imp_sec, "env");
            write_str(&mut imp_sec, &ext.name);
            imp_sec.push(0x00);
            write_uleb(&mut imp_sec, *tidx);
            recorder.import(start, imp_sec.len(), &ext.name);
        }
        recorder.section(&mut wasm, 2, &imp_sec);
    }

    let mut func_sec = Vec::new();
    write_uleb(&mut func_sec, fn_type_indices.len() as u32);
    for tidx in &fn_type_indices {
        write_uleb(&mut func_sec, *tidx);
    }
    recorder.section(&mut wasm, 3, &func_sec);

    if needs_memory {
        let total_bytes = match &heap {
            Some(h) => h.start as usize,
            None => static_end as usize,
        };
        let min_pages = total_bytes.div_ceil(65536).max(2) as u32;
        let mut mem_sec = Vec::new();
        write_uleb(&mut mem_sec, 1);
        let start = mem_sec.len();
        mem_sec.push(0x00);
        write_uleb(&mut mem_sec, min_pages);
        recorder.memory(start, mem_sec.len());
        recorder.section(&mut wasm, 5, &mem_sec);
    }

    let global_count = pal_global + u32::from(pal_base.is_some());
    if global_count > 0 {
        let mut glob_sec = Vec::new();
        write_uleb(&mut glob_sec, global_count);
        if sp_global.is_some() {
            let start = glob_sec.len();
            glob_sec.push(0x7f);
            glob_sec.push(0x01);
            glob_sec.push(0x41);
            write_sleb(&mut glob_sec, WASM_STACK_TOP as i64);
            glob_sec.push(0x0b);
            recorder.global(start, glob_sec.len(), "$sp");
        }
        if ret1_global.is_some() {
            let start = glob_sec.len();
            glob_sec.push(0x7e);
            glob_sec.push(0x01);
            glob_sec.push(0x42);
            write_sleb(&mut glob_sec, 0);
            glob_sec.push(0x0b);
            recorder.global(start, glob_sec.len(), "$ret1");
        }
        if let Some(h) = &heap {
            let start = glob_sec.len();
            glob_sec.extend_from_slice(&[0x7f, 0x01, 0x41]);
            write_sleb(&mut glob_sec, i64::from(h.start));
            glob_sec.push(0x0b);
            recorder.global(start, glob_sec.len(), "$heap_top");
        }
        if let Some(base) = pal_base {
            let start = glob_sec.len();
            glob_sec.extend_from_slice(&[abi::VAL_I32, 0x00, 0x41]);
            write_sleb(&mut glob_sec, i64::from(base));
            glob_sec.push(0x0b);
            recorder.global(start, glob_sec.len(), PalSchemaV1::PAGE_GLOBAL);
        }
        recorder.section(&mut wasm, 6, &glob_sec);
    }

    if !exports.is_empty() {
        let mut exp_sec = Vec::new();
        write_uleb(&mut exp_sec, exports.len() as u32);
        for (name, kind, idx) in exports {
            recorder.export(name, kind, idx);
            write_str(&mut exp_sec, name);
            exp_sec.push(kind);
            write_uleb(&mut exp_sec, idx);
        }
        recorder.section(&mut wasm, 7, &exp_sec);
    }

    let mut code_sec = Vec::new();
    write_uleb(&mut code_sec, compiled_bodies.len() as u32);
    for (i, body_bytes) in compiled_bodies.iter().enumerate() {
        write_uleb(&mut code_sec, body_bytes.len() as u32);
        recorder.body(env.imports.len() + i, code_sec.len(), body_bytes);
        code_sec.extend_from_slice(body_bytes);
    }
    recorder.section(&mut wasm, 10, &code_sec);

    if !data_buf.is_empty() {
        let mut data_sec = Vec::new();
        write_uleb(&mut data_sec, 1);
        data_sec.push(0x00);
        data_sec.push(0x41);
        write_sleb(&mut data_sec, WASM_RODATA_BASE as i64);
        data_sec.push(0x0b);
        write_uleb(&mut data_sec, data_buf.len() as u32);
        recorder.strings(
            data_sec.len(),
            &needs.strings,
            &env.str_addrs,
            &module.strings,
        );
        data_sec.extend_from_slice(&data_buf);
        recorder.section(&mut wasm, 11, &data_sec);
    }

    recorder.publish();
    Ok(wasm)
}

#[derive(Default)]
struct TypeTable {
    sigs: Vec<abi::Sig>,
    index: BTreeMap<abi::Sig, u32>,
}

impl TypeTable {
    fn intern(&mut self, sig: abi::Sig) -> u32 {
        if let Some(&i) = self.index.get(&sig) {
            return i;
        }
        let i = self.sigs.len() as u32;
        self.sigs.push(sig.clone());
        self.index.insert(sig, i);
        i
    }
}

fn compile_func(func: &IrFunc, env: &ModuleEnv) -> Result<Body, String> {
    if let Some(c) = func.leaf_const_ret {
        let mut out = Body::default();
        write_uleb(&mut out, 0);
        out.push(0x42);
        write_sleb(&mut out, c);
        out.push(0x0b);
        return Ok(out);
    }

    let layout = FnLayout::build(func)?;
    let mut body = Body::default();
    let group_count = u32::from(layout.extra_i64_count > 0) + u32::from(layout.extra_i32_count > 0);
    write_uleb(&mut body, group_count);
    if layout.extra_i64_count > 0 {
        write_uleb(&mut body, layout.extra_i64_count);
        body.push(0x7e);
    }
    if layout.extra_i32_count > 0 {
        write_uleb(&mut body, layout.extra_i32_count);
        body.push(0x7f);
    }

    if let Some(fp) = layout.fp_local {
        let sp = env
            .sp_global
            .ok_or_else(|| "wasm: missing $sp global for stack frame".to_string())?;
        emit_global_get(&mut body, sp);
        emit_i32_const(&mut body, layout.frame_bytes);
        body.push(0x6b);
        emit_global_set(&mut body, sp);
        emit_global_get(&mut body, sp);
        body.push(0xad);
        emit_local_set(&mut body, fp);
    }

    if layout.is_single_block {
        let bb = &func.blocks[0];
        for inst in &bb.insts {
            emit_inst(func, inst, &layout, env, &mut body)?;
        }
        match &bb.term {
            Terminator::Return { val, len } => {
                emit_return(func, *val, *len, &layout, env, false, &mut body)?;
            }
            Terminator::Unreachable => body.push(0x00),
            _ => unreachable!(),
        }
        body.push(0x0b);
    } else {
        let pc = layout
            .pc_local
            .ok_or_else(|| "wasm: missing $pc local for CFG dispatcher".to_string())?;
        let n = func.blocks.len();

        body.push(0x03);
        body.push(0x40);
        for _ in 0..n {
            body.push(0x02);
            body.push(0x40);
        }

        emit_local_get(&mut body, pc);
        body.push(0x0e);
        write_uleb(&mut body, (n - 1) as u32);
        for i in 0..(n - 1) {
            write_uleb(&mut body, i as u32);
        }
        write_uleb(&mut body, (n - 1) as u32);

        for (bb_idx, bb) in func.blocks.iter().enumerate() {
            body.push(0x0b);
            for inst in &bb.insts {
                emit_inst(func, inst, &layout, env, &mut body)?;
            }
            let dispatch_depth = ((n - 1) - bb_idx) as u32;
            emit_terminator(func, bb, dispatch_depth, pc, &layout, env, &mut body)?;
        }

        body.push(0x0b);
        body.push(0x00);
        body.push(0x0b);
    }

    Ok(body)
}

fn emit_terminator(
    func: &IrFunc,
    bb: &BasicBlock,
    dispatch_depth: u32,
    pc: u32,
    layout: &FnLayout,
    env: &ModuleEnv,
    out: &mut Body,
) -> Result<(), String> {
    match &bb.term {
        Terminator::Jump { target, args } => {
            emit_edge_copy(func, *target, args, layout, out)?;
            emit_i32_const(out, target.0 as i32);
            emit_local_set(out, pc);
            emit_br(out, dispatch_depth);
        }
        Terminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            emit_local_get(out, layout.local(*cond)?);
            emit_i64_const(out, 0);
            out.push(0x52);
            out.push(0x04);
            out.push(0x40);
            emit_edge_copy(func, *then_bb, then_args, layout, out)?;
            emit_i32_const(out, then_bb.0 as i32);
            emit_local_set(out, pc);
            out.push(0x05);
            emit_edge_copy(func, *else_bb, else_args, layout, out)?;
            emit_i32_const(out, else_bb.0 as i32);
            emit_local_set(out, pc);
            out.push(0x0b);
            emit_br(out, dispatch_depth);
        }
        Terminator::Return { val, len } => {
            emit_return(func, *val, *len, layout, env, true, out)?;
        }
        Terminator::Unreachable => out.push(0x00),
    }
    Ok(())
}

fn emit_edge_copy(
    func: &IrFunc,
    target: word_ir::BlockId,
    args: &[ValueId],
    layout: &FnLayout,
    out: &mut Vec<u8>,
) -> Result<(), String> {
    let target_bb = func
        .blocks
        .get(target.0 as usize)
        .ok_or_else(|| format!("wasm: unknown target bb{}", target.0))?;
    if args.is_empty() {
        return Ok(());
    }
    if args.len() == 1 {
        let src = layout.local(args[0])?;
        let dst = layout.local(target_bb.params[0].0)?;
        if src != dst {
            emit_local_get(out, src);
            emit_local_set(out, dst);
        }
        return Ok(());
    }
    for &arg in args {
        emit_local_get(out, layout.local(arg)?);
    }
    for &(param_v, _) in target_bb.params.iter().rev() {
        emit_local_set(out, layout.local(param_v)?);
    }
    Ok(())
}

fn emit_return(
    func: &IrFunc,
    val: Option<ValueId>,
    len: Option<ValueId>,
    layout: &FnLayout,
    env: &ModuleEnv,
    explicit_ret: bool,
    out: &mut Body,
) -> Result<(), String> {
    if matches!(func.ret_ty, IrRetTy::Slice) {
        let ret1 = env
            .ret1_global
            .ok_or_else(|| "wasm: missing $ret1 global for Slice return".to_string())?;
        let len_v = len.ok_or_else(|| "wasm: Slice return missing len".to_string())?;
        emit_local_get(out, layout.local(len_v)?);
        emit_global_set(out, ret1);
    }

    if let Some(fp) = layout.fp_local {
        let sp = env
            .sp_global
            .ok_or_else(|| "wasm: missing $sp global for stack restore".to_string())?;
        emit_local_get(out, fp);
        out.push(0xa7);
        emit_i32_const(out, layout.frame_bytes);
        out.push(0x6a);
        emit_global_set(out, sp);
    }

    match func.ret_ty {
        IrRetTy::SRet(_) => {
            let sret = layout
                .sret_local
                .ok_or_else(|| "wasm: missing sret parameter".to_string())?;
            emit_local_get(out, sret);
        }
        IrRetTy::Slice | IrRetTy::Scalar(_) => match val {
            Some(v) => emit_local_get(out, layout.local(v)?),
            None => emit_i64_const(out, 0),
        },
        IrRetTy::Unit => emit_i64_const(out, 0),
    }

    if explicit_ret {
        out.push(0x0f);
    }
    Ok(())
}

fn value_type(func: &IrFunc, v: ValueId) -> Result<IrType, String> {
    func.value_types
        .get(v.0 as usize)
        .copied()
        .ok_or_else(|| format!("wasm: missing type for v{}", v.0))
}

fn emit_import(
    out: &mut Body,
    layout: &FnLayout,
    index: u32,
    sig: &IrExtern,
    args: &[ValueId],
    dst: Option<ValueId>,
) -> Result<(), String> {
    if args.len() != sig.arg_tys.len() || (dst.is_some() && sig.ret_ty == IrType::Unit) {
        return Err(format!(
            "wasm: signature mismatch calling extern '{}'",
            sig.name
        ));
    }
    for (&arg, &ty) in args.iter().zip(&sig.arg_tys) {
        abi::push_c_value(out, layout.local(arg)?, ty)?;
    }
    out.call(index);
    if sig.ret_ty != IrType::Unit {
        abi::emit_from_c(out, sig.ret_ty)?;
        match dst {
            Some(d) => emit_local_set(out, layout.local(d)?),
            None => out.push(0x1a),
        }
    }
    Ok(())
}

fn emit_inst(
    func: &IrFunc,
    inst: &Inst,
    layout: &FnLayout,
    env: &ModuleEnv,
    out: &mut Body,
) -> Result<(), String> {
    match inst {
        Inst::Debug(_) | Inst::SourceLine(_) => {}
        Inst::ConstInt { dst, val, .. } => {
            emit_i64_const(out, *val);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::StrPtr { dst, str_id } => {
            let addr = *env
                .str_addrs
                .get(str_id.0 as usize)
                .ok_or_else(|| format!("wasm: invalid StrId({})", str_id.0))?;
            out.reference(Reference::String(str_id.0));
            emit_i64_const(out, addr as i64);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::ConstFloat { dst, bits, ty } => {
            let bits = match ty {
                IrType::F32 => bits & 0xffff_ffff,
                IrType::F64 => *bits,
                _ => return Err(format!("wasm: float constant of type {:?}", ty)),
            };
            emit_i64_const(out, bits as i64);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::Cast { dst, val, from, to } => {
            num::emit_cast(out, layout.local(*val)?, *from, *to);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::ExternCall {
            dst,
            name,
            args,
            arg_tys,
            ret_ty,
        } => {
            let (index, sig) = env
                .imports
                .get(name)
                .ok_or_else(|| format!("wasm: unresolved extern symbol '{}'", name))?;
            if sig.arg_tys != *arg_tys || sig.ret_ty != *ret_ty {
                return Err(format!(
                    "wasm: signature mismatch calling extern '{}'",
                    name
                ));
            }
            emit_import(out, layout, *index, sig, args, *dst)?;
        }
        Inst::BinOp { dst, op, lhs, rhs } => {
            num::emit_binop(
                out,
                *op,
                value_type(func, *lhs)?,
                layout.local(*lhs)?,
                layout.local(*rhs)?,
            )?;
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::UnOp { dst, op, val } => {
            num::emit_unop(out, *op, value_type(func, *val)?, layout.local(*val)?)?;
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::MaskU8 { dst, val } => {
            emit_local_get(out, layout.local(*val)?);
            emit_i64_const(out, 255);
            out.push(0x83);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::SlotAddr { dst, slot } => {
            let fp = layout
                .fp_local
                .ok_or_else(|| "wasm: missing frame pointer for SlotAddr".to_string())?;
            let off = *layout
                .slot_offsets
                .get(slot.0 as usize)
                .ok_or_else(|| format!("wasm: invalid SlotId({})", slot.0))?;
            emit_local_get(out, fp);
            if off != 0 {
                emit_i64_const(out, off as i64);
                out.push(0x7c);
            }
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::SRetAddr { dst } => {
            let sret = layout
                .sret_local
                .ok_or_else(|| "wasm: SRetAddr without sret param".to_string())?;
            emit_local_get(out, sret);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::Load {
            dst,
            addr,
            offset,
            width,
        } => {
            emit_local_get(out, layout.local(*addr)?);
            out.push(0xa7);
            let mem_off = if *offset >= 0 {
                *offset as u32
            } else {
                emit_i32_const(out, *offset);
                out.push(0x6a);
                0
            };
            let (opcode, align) = match width {
                MemWidth::I8 => (0x30, 0),
                MemWidth::U8 => (0x31, 0),
                MemWidth::I16 => (0x32, 1),
                MemWidth::U16 => (0x33, 1),
                MemWidth::I32 => (0x34, 2),
                MemWidth::U32 | MemWidth::F32 => (0x35, 2),
                MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (0x29, 3),
            };
            out.memory(&[opcode, align]);
            write_uleb(out, mem_off);
            emit_local_set(out, layout.local(*dst)?);
        }
        Inst::Store {
            addr,
            offset,
            val,
            width,
        } => {
            emit_local_get(out, layout.local(*addr)?);
            out.push(0xa7);
            let mem_off = if *offset >= 0 {
                *offset as u32
            } else {
                emit_i32_const(out, *offset);
                out.push(0x6a);
                0
            };
            emit_local_get(out, layout.local(*val)?);
            let (opcode, align) = match width {
                MemWidth::I8 | MemWidth::U8 => (0x3c, 0),
                MemWidth::I16 | MemWidth::U16 => (0x3d, 1),
                MemWidth::I32 | MemWidth::U32 | MemWidth::F32 => (0x3e, 2),
                MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => (0x37, 3),
            };
            out.memory(&[opcode, align]);
            write_uleb(out, mem_off);
        }
        Inst::MemCopy { dst, src, size } => {
            if *size <= 0 {
                return Ok(());
            }
            let d = layout.mem_dst_local.ok_or("wasm: missing mem_dst local")?;
            let s = layout.mem_src_local.ok_or("wasm: missing mem_src local")?;
            let i = layout.mem_idx_local.ok_or("wasm: missing mem_idx local")?;

            emit_local_get(out, layout.local(*dst)?);
            out.push(0xa7);
            emit_local_set(out, d);
            emit_local_get(out, layout.local(*src)?);
            out.push(0xa7);
            emit_local_set(out, s);

            emit_local_get(out, d);
            emit_local_get(out, s);
            out.push(0x4d);
            out.push(0x04);
            out.push(0x40);

            emit_i32_const(out, 0);
            emit_local_set(out, i);
            out.push(0x03);
            out.push(0x40);
            emit_local_get(out, d);
            emit_local_get(out, i);
            out.push(0x6a);
            emit_local_get(out, s);
            emit_local_get(out, i);
            out.push(0x6a);
            out.memory(&[0x31, 0x00, 0x00]);
            out.memory(&[0x3c, 0x00, 0x00]);
            emit_local_get(out, i);
            emit_i32_const(out, 1);
            out.push(0x6a);
            emit_local_tee(out, i);
            emit_i32_const(out, *size);
            out.push(0x49);
            emit_br_if(out, 0);
            out.push(0x0b);

            out.push(0x05);

            emit_i32_const(out, *size);
            emit_local_set(out, i);
            out.push(0x03);
            out.push(0x40);
            emit_local_get(out, i);
            emit_i32_const(out, 1);
            out.push(0x6b);
            emit_local_tee(out, i);
            emit_local_get(out, d);
            out.push(0x6a);
            emit_local_get(out, s);
            emit_local_get(out, i);
            out.push(0x6a);
            out.memory(&[0x31, 0x00, 0x00]);
            out.memory(&[0x3c, 0x00, 0x00]);
            emit_local_get(out, i);
            emit_br_if(out, 0);
            out.push(0x0b);

            out.push(0x0b);
        }
        Inst::MemZero { dst, size } => {
            if *size <= 0 {
                return Ok(());
            }
            let d = layout.mem_dst_local.ok_or("wasm: missing mem_dst local")?;
            let i = layout.mem_idx_local.ok_or("wasm: missing mem_idx local")?;

            emit_local_get(out, layout.local(*dst)?);
            out.push(0xa7);
            emit_local_set(out, d);
            emit_i32_const(out, 0);
            emit_local_set(out, i);

            out.push(0x03);
            out.push(0x40);
            emit_local_get(out, d);
            emit_local_get(out, i);
            out.push(0x6a);
            emit_i64_const(out, 0);
            out.memory(&[0x3c, 0x00, 0x00]);
            emit_local_get(out, i);
            emit_i32_const(out, 1);
            out.push(0x6a);
            emit_local_tee(out, i);
            emit_i32_const(out, *size);
            out.push(0x49);
            emit_br_if(out, 0);
            out.push(0x0b);
        }
        Inst::Call {
            dst,
            dst_len,
            callee,
            args,
            sret,
        } => {
            if let Some(sv) = sret {
                emit_local_get(out, layout.local(*sv)?);
            }
            for &arg in args {
                emit_local_get(out, layout.local(arg)?);
            }
            out.call(env.func_index(callee.0)?);
            if let Some(d) = dst {
                emit_local_set(out, layout.local(*d)?);
            } else {
                out.push(0x1a);
            }
            if let Some(dl) = dst_len {
                let ret1 = env
                    .ret1_global
                    .ok_or_else(|| "wasm: missing $ret1 global for Slice call".to_string())?;
                emit_global_get(out, ret1);
                emit_local_set(out, layout.local(*dl)?);
            }
        }
        Inst::Intrinsic {
            kind: IntrinsicKind::IoWriteFloat,
            args,
            dst,
            dst_len,
        } => {
            let (index, sig) = env
                .imports
                .get(WORD_WRITE)
                .ok_or_else(|| "wasm: missing word_write import".to_string())?;
            if dst_len.is_some()
                || sig.arg_tys != [IrType::Ptr, IrType::I32]
                || sig.ret_ty != IrType::I32
            {
                return Err("wasm: malformed IoWriteFloat".into());
            }
            emit_import(out, layout, *index, sig, args, *dst)?;
        }
        Inst::Intrinsic {
            kind: IntrinsicKind::Trap,
            ..
        } => out.push(0x00),
        Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        } => {
            let index = *env.helpers.get(kind).ok_or_else(|| {
                unsupported(&format!("POSIX/OS/thread/hardware intrinsic '{:?}'", kind))
            })?;
            if runtime::param_count(*kind) != Some(args.len()) || dst_len.is_some() {
                return Err(format!("wasm: malformed intrinsic '{:?}'", kind));
            }
            for &arg in args {
                emit_local_get(out, layout.local(arg)?);
            }
            out.call(index);
            match dst {
                Some(d) => emit_local_set(out, layout.local(*d)?),
                None => out.push(0x1a),
            }
        }
        Inst::FuncAddr { .. } => return Err(unsupported("taking a function address")),
    }
    Ok(())
}

fn emit_local_get(out: &mut Vec<u8>, idx: u32) {
    out.push(0x20);
    write_uleb(out, idx);
}

fn emit_local_set(out: &mut Vec<u8>, idx: u32) {
    out.push(0x21);
    write_uleb(out, idx);
}

fn emit_local_tee(out: &mut Vec<u8>, idx: u32) {
    out.push(0x22);
    write_uleb(out, idx);
}

fn emit_global_get(out: &mut Body, idx: u32) {
    out.reference(Reference::Global(idx));
    out.push(0x23);
    write_uleb(out, idx);
}

fn emit_global_set(out: &mut Body, idx: u32) {
    out.reference(Reference::Global(idx));
    out.push(0x24);
    write_uleb(out, idx);
}

fn emit_i32_const(out: &mut Vec<u8>, val: i32) {
    out.push(0x41);
    write_sleb(out, val as i64);
}

fn emit_i64_const(out: &mut Vec<u8>, val: i64) {
    out.push(0x42);
    write_sleb(out, val);
}

fn emit_br(out: &mut Vec<u8>, depth: u32) {
    out.push(0x0c);
    write_uleb(out, depth);
}

fn emit_br_if(out: &mut Vec<u8>, depth: u32) {
    out.push(0x0d);
    write_uleb(out, depth);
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

#[cfg(test)]
mod matrix_tests;

#[cfg(test)]
mod runtime_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use word_ir::IrBinOp;
    use word_ir_interp::{interpret_entry, InterpVal};

    static WASM_TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn parse(src: &str) -> Program {
        let tokens = word_parse::lexer::tokenize(src).expect("tokenize");
        let mut parser = word_parse::parser::Parser::new(tokens);
        parser.parse_program().expect("parse")
    }

    fn run_wasm_expr(wasm_bytes: &[u8], js_expr: &str) -> String {
        let id = WASM_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = format!("/tmp/word_wasm_ir_test_{}_{}.wasm", std::process::id(), id);
        fs::write(&path, wasm_bytes).expect("write temp wasm");
        let script = format!(
            "const fs = require('fs'); const buf = fs.readFileSync({:?}); \
             WebAssembly.instantiate(buf).then(r => {{ const e = r.instance.exports; console.log(String({})); }});",
            path, js_expr
        );
        let output = Command::new("node")
            .arg("-e")
            .arg(&script)
            .output()
            .expect("node must be available");
        let _ = fs::remove_file(&path);
        assert!(
            output.status.success(),
            "wasm execution failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8_lossy(&output.stdout).trim().to_string()
    }

    fn assert_wasm_matches_ir(src: &str) -> i64 {
        let prog = parse(src);
        let ir = compile_to_ir(
            &prog,
            LowerOptions {
                keep_pub_exports: true,
            },
        )
        .expect("compile_to_ir");
        let expected = match interpret_entry(&ir).expect("interpret_entry").ret {
            InterpVal::Scalar(v) => v,
            other => panic!("expected scalar return, got {:?}", other),
        };
        let wasm = CodegenWasm::compile_to_wasm_bytes(&prog).expect("compile_to_wasm_bytes");
        let actual: i64 = run_wasm_expr(&wasm, "e.main()").parse().expect("parse i64");
        assert_eq!(actual, expected, "WASM32 mismatch vs word-ir interpreter");
        actual
    }

    #[test]
    fn test_wasm_minimal_ret42_size_and_exports() {
        let prog = parse("fn main() -> i64 { ret 42; }");
        let b1 = CodegenWasm::compile_to_wasm_bytes(&prog).expect("compile");
        let b2 = CodegenWasm::compile_to_wasm_bytes(&prog).expect("compile");
        assert_eq!(b1, b2, "WASM output must be deterministic");
        assert!(
            b1.len() <= 61,
            "minimal ret 42 must be <= 61 B, got {} B",
            b1.len()
        );
        assert_eq!(run_wasm_expr(&b1, "e.main()"), "42");
        assert_eq!(run_wasm_expr(&b1, "Object.keys(e).join(',')"), "main");
    }

    #[test]
    fn test_wasm_all_ops_cfg_recursion_and_short_circuit() {
        let src = r#"
            fn fib(n: i64) -> i64 {
                let a: i64 = 0;
                let b: i64 = 1;
                let i: i64 = 0;
                while i < n {
                    let next: i64 = a + b;
                    a = b;
                    b = next;
                    i = i + 1;
                }
                ret a;
            }

            fn fact(n: i64) -> i64 {
                if n <= 1 { ret 1; }
                ret n * fact(n - 1);
            }

            pub fn add_pub(x: i64, y: i64) -> i64 {
                ret x + y;
            }

            fn main() -> i64 {
                let neg_shift: i64 = (-16) >> 2;
                let sh_ok: i64 = 0;
                if neg_shift > 0 { sh_ok = 1; }
                let arith: i64 = (100 / 7) + (100 % 7) + ((15 & 6) | (1 << 3)) + (9 ^ 3);
                let mm: i64 = min(12, 5) + max(12, 5) + sat_sub(10, 3) + sat_sub(3, 10);
                let wr: i64 = wrapping_add(10, 5) + wrapping_sub(20, 7) + wrapping_mul(3, 4);
                let sc: bool = (1 == 1 || (1 / 0) == 0) && !(0 == 1 && (1 / 0) == 0);
                let sc_v: i64 = 0;
                if sc { sc_v = 1; }
                let b: u8 = 300;
                let ng: i64 = -(-7);
                ret fib(10) + fact(5) + arith + mm + wr + sc_v + sh_ok + b + ng + add_pub(2, 3);
            }
        "#;
        assert_wasm_matches_ir(src);

        let prog = parse(src);
        let wasm = CodegenWasm::compile_to_wasm_bytes(&prog).expect("compile");
        assert_eq!(run_wasm_expr(&wasm, "e.add_pub(19n, 23n)"), "42");
        let keys = run_wasm_expr(&wasm, "Object.keys(e).join(',')");
        assert!(keys.contains("add_pub") && keys.contains("main"));
        assert!(!keys.contains("fib") && !keys.contains("fact"));

        let pure_prog = parse(
            "fn helper(x: i64) -> i64 { ret x * 2; } \
             pub fn add_pub(a: i64, b: i64) -> i64 { ret a + b; } \
             fn main() -> i64 { ret helper(5) + add_pub(2, 3); }",
        );
        let pure_wasm = CodegenWasm::compile_to_wasm_bytes(&pure_prog).expect("compile pure");
        assert_eq!(run_wasm_expr(&pure_wasm, "e.main()"), "15");
        assert_eq!(
            run_wasm_expr(&pure_wasm, "Object.keys(e).join(',')"),
            "add_pub,main"
        );
    }

    #[test]
    fn test_wasm_let_match_shadowing_aliasing_and_file_write() {
        let src = r#"
            struct Pt { x: i64, y: i64 }
            struct Wrap { pt: Pt }
            enum Ev { Pair(Pt), Bytes(Slice<u8>), Done }

            fn swap(view p: Pt) -> Pt {
                ret Pt { x: p.y, y: p.x };
            }

            fn flip_ev(view e: Ev) -> Ev {
                match e {
                    Ev::Pair(p) => { ret Ev::Pair(Pt { x: p.y, y: p.x }); },
                    Ev::Bytes(s) => { ret Ev::Bytes(slice.sub(s, 1, s.len)); },
                    Ev::Done => { ret Ev::Done; },
                }
                ret Ev::Done;
            }

            fn main() -> i64 {
                let p = Pt { x: 3, y: 7 };
                p = swap(p);
                p = Pt { x: p.y, y: p.x };
                let w = Wrap { pt: Pt { x: 11, y: 29 } };
                w.pt = swap(w.pt);
                let ev = Ev::Pair(Pt { x: 5, y: 9 });
                ev = flip_ev(ev);
                let ev: i64 = match ev {
                    Ev::Pair(q) => q.x * 10 + q.y,
                    Ev::Bytes(s) => s.len,
                    Ev::Done => 0,
                };
                let b_ev = flip_ev(Ev::Bytes(slice.from_str("hello")));
                let blen: i64 = match b_ev {
                    Ev::Bytes(s) => s.len + s[0],
                    _ => 0,
                };
                ret p.x + p.y + w.pt.x + w.pt.y + ev + blen;
            }
        "#;
        let val = assert_wasm_matches_ir(src);
        let prog = parse(src);
        let id = WASM_TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let out_path = format!(
            "/tmp/word_wasm_file_test_{}_{}.wasm",
            std::process::id(),
            id
        );
        let written = CodegenWasm::compile_to_wasm(&prog, &out_path).expect("compile_to_wasm");
        let bytes = fs::read(&out_path).expect("read written wasm");
        let _ = fs::remove_file(&out_path);
        assert_eq!(written, bytes.len());
        assert_eq!(run_wasm_expr(&bytes, "e.main()"), val.to_string());
    }

    #[test]
    fn test_wasm_structs_slices_sret_enums_and_sp_recursion() {
        let src = r#"
            struct Pair { a: i64 = 10, b: i64 = 32 }
            enum Msg {
                Data(Slice<u8>) = 1,
                Num(i64) = 2,
                Empty = 3
            }

            fn swap_pair(view p: Pair) -> Pair {
                ret Pair { a: p.b, b: p.a };
            }

            fn rec_stack(n: i64) -> i64 {
                let p = Pair { a: n, b: n * 2 };
                if n <= 0 { ret 0; }
                let sub: i64 = rec_stack(n - 1);
                ret p.a + p.b + sub;
            }

            fn tail_slice(s: Slice<u8>) -> Slice<u8> {
                ret slice.sub(s, 1, s.len);
            }

            fn make_msg(k: i64) -> Msg {
                if k == 1 { ret Msg::Data("WORD"); }
                if k == 2 { ret Msg::Num(100); }
                ret Msg::Empty;
            }

            fn main() -> i64 {
                let p = Pair {};
                p = swap_pair(p);
                let arr: [u8; 6] = [1, 2, 3, 4, 5, 6];
                let sl: Slice<u8> = slice.from_array(arr, 1, 5);
                let sub: Slice<u8> = tail_slice(sl);
                let m1 = make_msg(1);
                let m2 = make_msg(2);
                let mv1: i64 = match m1 {
                    Msg::Data(d) => d.len + d[0],
                    Msg::Num(v) => v,
                    Msg::Empty => 0
                };
                let mv2: i64 = match m2 {
                    Msg::Data(d) => d.len,
                    Msg::Num(v) => v,
                    Msg::Empty => 0
                };
                ret p.a + p.b + sub.len + sub[0] + mv1 + mv2 + rec_stack(5);
            }
        "#;
        assert_wasm_matches_ir(src);
    }

    #[test]
    fn test_wasm_slice_return_without_memory_global0_ret1() {
        let src = r#"
            pub fn id_slice(s: Slice<u8>) -> Slice<u8> {
                ret s;
            }
            pub fn main() -> i64 {
                let s = slice.from_buf(100, 5, 10);
                let r = id_slice(s);
                ret r.ptr + r.len;
            }
        "#;
        let v = assert_wasm_matches_ir(src);
        assert_eq!(v, 115);
    }

    #[test]
    fn test_wasm_rejects_all_forbidden_intrinsics() {
        for src in [
            "fn main() -> i64 { io.write_str(\"hi\"); ret 0; }",
            "fn main() -> i64 { io.print_i64(1); ret 0; }",
            "fn main() -> i64 { let t = clock.now_ns(); ret t; }",
            "fn main() -> i64 { let c = os.argc(); ret c; }",
            "fn main() -> i64 { let r = os.exec_sh(\"true\"); ret r; }",
            "fn main() -> i64 eff { fs } { match fs.open(\"/tmp/x\", 0, 0) { FileResult::Ok(f) => { let _ = fs.close(f); }, FileResult::Err(_) => {} } ret 0; }",
            "fn main() -> i64 eff { net } { match net.tcp_listen(8080) { TcpListenerResult::Ok(l) => { let _ = net.close(l); }, TcpListenerResult::Err(_) => {} } ret 0; }",
            "fn main() -> i64 { hw.out(1, 2); ret 0; }",
            "fn main() -> i64 { ret hw.rdtsc(); }",
        ] {
            let prog = parse(src);
            let err = CodegenWasm::compile_to_wasm_bytes(&prog).expect_err(src);
            assert!(err.contains("E_TARGET_UNSUPPORTED"), "{}: {}", src, err);
        }
        assert!(is_forbidden_wasm_intrinsic(IntrinsicKind::HwIn));
    }

    #[test]
    fn test_wasm_overlap_memcopy_forward_backward_and_memzero() {
        use std::collections::BTreeSet;
        use word_ir::{BlockId, FuncId, IrType, SlotId, StackSlot};

        let mut module = IrModule {
            functions: vec![IrFunc {
                id: FuncId(0),
                name: "main".to_string(),
                is_pub: true,
                crate_name: "main".to_string(),
                params: Vec::new(),
                ret_ty: IrRetTy::Scalar(IrType::I64),
                slots: vec![StackSlot {
                    id: SlotId(0),
                    size: 16,
                    align: 8,
                }],
                blocks: vec![BasicBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    insts: vec![
                        Inst::SlotAddr {
                            dst: ValueId(0),
                            slot: SlotId(0),
                        },
                        Inst::MemZero {
                            dst: ValueId(0),
                            size: 16,
                        },
                        Inst::ConstInt {
                            dst: ValueId(1),
                            val: 1,
                            ty: IrType::U8,
                        },
                        Inst::ConstInt {
                            dst: ValueId(2),
                            val: 2,
                            ty: IrType::U8,
                        },
                        Inst::ConstInt {
                            dst: ValueId(3),
                            val: 3,
                            ty: IrType::U8,
                        },
                        Inst::ConstInt {
                            dst: ValueId(4),
                            val: 4,
                            ty: IrType::U8,
                        },
                        Inst::Store {
                            addr: ValueId(0),
                            offset: 0,
                            val: ValueId(1),
                            width: MemWidth::U8,
                        },
                        Inst::Store {
                            addr: ValueId(0),
                            offset: 1,
                            val: ValueId(2),
                            width: MemWidth::U8,
                        },
                        Inst::Store {
                            addr: ValueId(0),
                            offset: 2,
                            val: ValueId(3),
                            width: MemWidth::U8,
                        },
                        Inst::Store {
                            addr: ValueId(0),
                            offset: 3,
                            val: ValueId(4),
                            width: MemWidth::U8,
                        },
                        Inst::ConstInt {
                            dst: ValueId(5),
                            val: 2,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(6),
                            op: IrBinOp::Add,
                            lhs: ValueId(0),
                            rhs: ValueId(5),
                        },
                        Inst::MemCopy {
                            dst: ValueId(6),
                            src: ValueId(0),
                            size: 4,
                        },
                        Inst::ConstInt {
                            dst: ValueId(7),
                            val: 1,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(8),
                            op: IrBinOp::Add,
                            lhs: ValueId(0),
                            rhs: ValueId(7),
                        },
                        Inst::MemCopy {
                            dst: ValueId(8),
                            src: ValueId(6),
                            size: 4,
                        },
                        Inst::Load {
                            dst: ValueId(9),
                            addr: ValueId(0),
                            offset: 1,
                            width: MemWidth::U8,
                        },
                        Inst::Load {
                            dst: ValueId(10),
                            addr: ValueId(0),
                            offset: 2,
                            width: MemWidth::U8,
                        },
                        Inst::Load {
                            dst: ValueId(11),
                            addr: ValueId(0),
                            offset: 3,
                            width: MemWidth::U8,
                        },
                        Inst::Load {
                            dst: ValueId(12),
                            addr: ValueId(0),
                            offset: 4,
                            width: MemWidth::U8,
                        },
                        Inst::Load {
                            dst: ValueId(13),
                            addr: ValueId(0),
                            offset: 5,
                            width: MemWidth::U8,
                        },
                        Inst::ConstInt {
                            dst: ValueId(14),
                            val: 1000,
                            ty: IrType::I64,
                        },
                        Inst::ConstInt {
                            dst: ValueId(15),
                            val: 100,
                            ty: IrType::I64,
                        },
                        Inst::ConstInt {
                            dst: ValueId(16),
                            val: 10,
                            ty: IrType::I64,
                        },
                        Inst::BinOp {
                            dst: ValueId(17),
                            op: IrBinOp::Mul,
                            lhs: ValueId(9),
                            rhs: ValueId(14),
                        },
                        Inst::BinOp {
                            dst: ValueId(18),
                            op: IrBinOp::Mul,
                            lhs: ValueId(10),
                            rhs: ValueId(15),
                        },
                        Inst::BinOp {
                            dst: ValueId(19),
                            op: IrBinOp::Mul,
                            lhs: ValueId(11),
                            rhs: ValueId(16),
                        },
                        Inst::BinOp {
                            dst: ValueId(20),
                            op: IrBinOp::Add,
                            lhs: ValueId(17),
                            rhs: ValueId(18),
                        },
                        Inst::BinOp {
                            dst: ValueId(21),
                            op: IrBinOp::Add,
                            lhs: ValueId(20),
                            rhs: ValueId(19),
                        },
                        Inst::BinOp {
                            dst: ValueId(22),
                            op: IrBinOp::Add,
                            lhs: ValueId(21),
                            rhs: ValueId(12),
                        },
                        Inst::BinOp {
                            dst: ValueId(23),
                            op: IrBinOp::Add,
                            lhs: ValueId(22),
                            rhs: ValueId(13),
                        },
                    ],
                    term: Terminator::Return {
                        val: Some(ValueId(23)),
                        len: None,
                    },
                }],
                value_types: vec![
                    IrType::Ptr,
                    IrType::U8,
                    IrType::U8,
                    IrType::U8,
                    IrType::U8,
                    IrType::I64,
                    IrType::Ptr,
                    IrType::I64,
                    IrType::Ptr,
                    IrType::U8,
                    IrType::U8,
                    IrType::U8,
                    IrType::U8,
                    IrType::U8,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                    IrType::I64,
                ],
                leaf_const_ret: None,
                is_extern_c: false,
                export_name: None,
            }],
            fn_index: BTreeMap::from([("main".to_string(), FuncId(0))]),
            entry: Some(FuncId(0)),
            strings: Vec::new(),
            layouts: word_ir::TypeLayouts::default(),
            consts: word_ir::ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };
        word_ir::verify_module(&module).expect("verify synthetic overlap module");
        let expected = match interpret_entry(&module).expect("interp").ret {
            InterpVal::Scalar(v) => v,
            other => panic!("unexpected {:?}", other),
        };
        let wasm = compile_ir_module(&module).expect("compile_ir_module");
        let actual: i64 = run_wasm_expr(&wasm, "e.main()").parse().expect("parse i64");
        assert_eq!(actual, expected);
        assert_eq!(actual, 1238);
        let _ = &mut module;
    }
}
