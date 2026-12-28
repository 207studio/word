use std::fmt::Write;

use crate::ir::{
    FuncId, Inst, IntrinsicKind, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy, IrType, IrUnOp,
    MemWidth, Terminator, ValueId,
};

pub fn format_module(module: &IrModule) -> String {
    let mut out = String::new();

    if let Some(entry) = module.entry {
        let _ = writeln!(out, "entry {} (fn{})", fn_label(module, entry), entry.0);
    }

    if !module.strings.is_empty() {
        if !out.is_empty() {
            out.push('\n');
        }
        for e in &module.externs {
            let tys: Vec<&str> = e.arg_tys.iter().map(|&t| fmt_ty(t)).collect();
            let _ = writeln!(
                out,
                "extern \"C\" @{}({}) -> {}",
                e.name,
                tys.join(", "),
                fmt_ty(e.ret_ty)
            );
        }
        for (i, s) in module.strings.iter().enumerate() {
            let _ = write!(out, "str @s{} = \"", i);
            for chunk in s.as_bytes().utf8_chunks() {
                write_escaped(&mut out, chunk.valid());
                for byte in chunk.invalid() {
                    let _ = write!(out, "\\x{byte:02x}");
                }
            }
            out.push_str("\"\n");
        }
    }

    for func in &module.functions {
        if !out.is_empty() {
            out.push('\n');
        }
        fmt_func(&mut out, module, func);
    }

    out
}

fn fmt_func(out: &mut String, module: &IrModule, func: &IrFunc) {
    if func.is_pub {
        out.push_str("pub ");
    }
    if func.is_extern_c {
        out.push_str("extern \"C\" ");
    }
    let _ = write!(out, "fn @{}(", func.name);
    for (i, param) in func.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        match param {
            IrParam::Scalar { name, val, ty } => {
                let _ = write!(out, "{}: v{}: {}", name, val.0, fmt_ty(*ty));
            }
            IrParam::Slice { name, ptr, len } => {
                let _ = write!(out, "{}: slice(v{}: ptr, v{}: i64)", name, ptr.0, len.0);
            }
            IrParam::AggPtr { name, ptr, size } => {
                let _ = write!(out, "{}: agg(v{}: ptr, size={})", name, ptr.0, size);
            }
        }
    }
    let _ = write!(out, ") -> {}", fmt_ret_ty(func.ret_ty));
    if let Some(c) = func.leaf_const_ret {
        let _ = write!(out, " [leaf_const_ret={}]", c);
    }
    out.push_str(" {\n");

    for slot in &func.slots {
        let _ = writeln!(
            out,
            "  slot ss{}: size={}, align={}",
            slot.id.0, slot.size, slot.align
        );
    }

    for bb in &func.blocks {
        let _ = write!(out, "  bb{}", bb.id.0);
        if !bb.params.is_empty() {
            out.push('(');
            for (i, &(val, ty)) in bb.params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "v{}: {}", val.0, fmt_ty(ty));
            }
            out.push(')');
        }
        out.push_str(":\n");

        for inst in &bb.insts {
            out.push_str("    ");
            fmt_inst(out, module, func, inst);
            out.push('\n');
        }

        out.push_str("    ");
        fmt_term(out, &bb.term);
        out.push('\n');
    }

    out.push_str("}\n");
}

fn fmt_inst(out: &mut String, module: &IrModule, func: &IrFunc, inst: &Inst) {
    match inst {
        Inst::Debug(event) => {
            let _ = write!(out, "debug {event:?}");
        }
        Inst::SourceLine(source) => {
            let _ = write!(out, "line {}:{}", source.file_id, source.line);
        }
        Inst::ConstInt { dst, val, ty } => {
            let _ = write!(
                out,
                "v{}: {} = const.{} {}",
                dst.0,
                val_ty(func, *dst),
                fmt_ty(*ty),
                val
            );
        }
        Inst::StrPtr { dst, str_id } => {
            let _ = write!(
                out,
                "v{}: {} = str_ptr @s{}",
                dst.0,
                val_ty(func, *dst),
                str_id.0
            );
        }
        Inst::BinOp { dst, op, lhs, rhs } => {
            let _ = write!(
                out,
                "v{}: {} = {} v{}, v{}",
                dst.0,
                val_ty(func, *dst),
                fmt_binop(*op),
                lhs.0,
                rhs.0
            );
        }
        Inst::UnOp { dst, op, val } => {
            let _ = write!(
                out,
                "v{}: {} = {} v{}",
                dst.0,
                val_ty(func, *dst),
                fmt_unop(*op),
                val.0
            );
        }
        Inst::MaskU8 { dst, val } => {
            let _ = write!(
                out,
                "v{}: {} = mask_u8 v{}",
                dst.0,
                val_ty(func, *dst),
                val.0
            );
        }
        Inst::SlotAddr { dst, slot } => {
            let _ = write!(
                out,
                "v{}: {} = slot_addr ss{}",
                dst.0,
                val_ty(func, *dst),
                slot.0
            );
        }
        Inst::SRetAddr { dst } => {
            let _ = write!(out, "v{}: {} = sret_addr", dst.0, val_ty(func, *dst));
        }
        Inst::ConstFloat { dst, bits, ty } => {
            let _ = write!(
                out,
                "v{}: {} = const.{} ",
                dst.0,
                val_ty(func, *dst),
                fmt_ty(*ty)
            );
            let _ = match ty {
                IrType::F32 => write!(out, "{:?} (0x{:08x})", f32::from_bits(*bits as u32), bits),
                _ => write!(out, "{:?} (0x{:016x})", f64::from_bits(*bits), bits),
            };
        }
        Inst::Cast { dst, val, from, to } => {
            let _ = write!(
                out,
                "v{}: {} = cast.{}.{} v{}",
                dst.0,
                val_ty(func, *dst),
                fmt_ty(*from),
                fmt_ty(*to),
                val.0
            );
        }
        Inst::ExternCall {
            dst,
            name,
            args,
            arg_tys,
            ret_ty,
        } => {
            fmt_call_lhs(out, func, *dst, None);
            let _ = write!(out, "extern_call @{}(", name);
            fmt_val_list(out, args);
            let tys: Vec<&str> = arg_tys.iter().map(|&t| fmt_ty(t)).collect();
            let _ = write!(out, ") : ({}) -> {}", tys.join(", "), fmt_ty(*ret_ty));
        }
        Inst::Load {
            dst,
            addr,
            offset,
            width,
        } => {
            let _ = write!(
                out,
                "v{}: {} = load.{} ",
                dst.0,
                val_ty(func, *dst),
                fmt_width(*width)
            );
            fmt_addr(out, *addr, *offset);
        }
        Inst::Store {
            addr,
            offset,
            val,
            width,
        } => {
            let _ = write!(out, "store.{} ", fmt_width(*width));
            fmt_addr(out, *addr, *offset);
            let _ = write!(out, ", v{}", val.0);
        }
        Inst::MemCopy { dst, src, size } => {
            let _ = write!(out, "memcopy dst=v{}, src=v{}, size={}", dst.0, src.0, size);
        }
        Inst::MemZero { dst, size } => {
            let _ = write!(out, "memzero dst=v{}, size={}", dst.0, size);
        }
        Inst::Call {
            dst,
            dst_len,
            args,
            sret,
            ..
        }
        | Inst::CallTable {
            dst,
            dst_len,
            args,
            sret,
            ..
        } => {
            fmt_call_lhs(out, func, *dst, *dst_len);
            if let Inst::CallTable { index, callees, .. } = inst {
                let names = callees
                    .iter()
                    .map(|&id| fn_label(module, id))
                    .collect::<Vec<_>>();
                let _ = write!(out, "call_table v{} [{}](", index.0, names.join(", "));
            } else {
                let _ = write!(out, "call {}(", fn_label(module, inst.callees()[0]));
            }
            fmt_val_list(out, args);
            out.push(')');
            if let Some(s) = sret {
                let _ = write!(out, " sret=v{}", s.0);
            }
        }
        Inst::FuncAddr { dst, func: target } => {
            let _ = write!(
                out,
                "v{}: {} = func_addr {}",
                dst.0,
                val_ty(func, *dst),
                fn_label(module, *target)
            );
        }
        Inst::Intrinsic {
            dst,
            dst_len,
            kind,
            args,
        } => {
            fmt_call_lhs(out, func, *dst, *dst_len);
            let _ = write!(out, "intrinsic {}(", fmt_intrinsic(*kind));
            fmt_val_list(out, args);
            out.push(')');
        }
    }
}

fn fmt_term(out: &mut String, term: &Terminator) {
    match term {
        Terminator::Jump { target, args } => {
            let _ = write!(out, "jmp bb{}", target.0);
            fmt_edge_args(out, args);
        }
        Terminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            let _ = write!(out, "br v{}, bb{}", cond.0, then_bb.0);
            fmt_edge_args(out, then_args);
            let _ = write!(out, ", bb{}", else_bb.0);
            fmt_edge_args(out, else_args);
        }
        Terminator::Return { val, len } => match (val, len) {
            (None, None) => out.push_str("ret"),
            (Some(v), None) => {
                let _ = write!(out, "ret v{}", v.0);
            }
            (Some(v), Some(l)) => {
                let _ = write!(out, "ret (v{}, v{})", v.0, l.0);
            }
            (None, Some(l)) => {
                let _ = write!(out, "ret (_, v{})", l.0);
            }
        },
        Terminator::Unreachable => out.push_str("unreachable"),
    }
}

fn fmt_call_lhs(out: &mut String, func: &IrFunc, dst: Option<ValueId>, dst_len: Option<ValueId>) {
    match (dst, dst_len) {
        (None, None) => {}
        (Some(d), None) => {
            let _ = write!(out, "v{}: {} = ", d.0, val_ty(func, d));
        }
        (Some(d), Some(dl)) => {
            let _ = write!(
                out,
                "(v{}: {}, v{}: {}) = ",
                d.0,
                val_ty(func, d),
                dl.0,
                val_ty(func, dl)
            );
        }
        (None, Some(dl)) => {
            let _ = write!(out, "(_, v{}: {}) = ", dl.0, val_ty(func, dl));
        }
    }
}

fn fmt_addr(out: &mut String, addr: ValueId, offset: i32) {
    if offset == 0 {
        let _ = write!(out, "[v{}]", addr.0);
    } else if offset > 0 {
        let _ = write!(out, "[v{} + {}]", addr.0, offset);
    } else {
        let _ = write!(out, "[v{} - {}]", addr.0, (offset as i64).abs());
    }
}

fn fmt_edge_args(out: &mut String, args: &[ValueId]) {
    if !args.is_empty() {
        out.push('(');
        fmt_val_list(out, args);
        out.push(')');
    }
}

fn fmt_val_list(out: &mut String, vals: &[ValueId]) {
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "v{}", v.0);
    }
}

fn val_ty(func: &IrFunc, v: ValueId) -> &'static str {
    func.value_types
        .get(v.0 as usize)
        .map(|&ty| fmt_ty(ty))
        .unwrap_or("?")
}

fn fn_label(module: &IrModule, fid: FuncId) -> String {
    match module.functions.get(fid.0 as usize) {
        Some(f) => format!("@{}", f.name),
        None => format!("@fn{}", fid.0),
    }
}

fn fmt_ty(ty: IrType) -> &'static str {
    match ty {
        IrType::I8 => "i8",
        IrType::I16 => "i16",
        IrType::I32 => "i32",
        IrType::I64 => "i64",
        IrType::U8 => "u8",
        IrType::U16 => "u16",
        IrType::U32 => "u32",
        IrType::U64 => "u64",
        IrType::Usize => "usize",
        IrType::F32 => "f32",
        IrType::F64 => "f64",
        IrType::Bool => "bool",
        IrType::Ptr => "ptr",
        IrType::Unit => "unit",
    }
}

fn fmt_ret_ty(ty: IrRetTy) -> String {
    match ty {
        IrRetTy::Unit => "unit".to_string(),
        IrRetTy::Scalar(t) => fmt_ty(t).to_string(),
        IrRetTy::Slice => "slice(ptr, i64)".to_string(),
        IrRetTy::SRet(size) => format!("sret(size={})", size),
    }
}

fn fmt_width(w: MemWidth) -> &'static str {
    match w {
        MemWidth::I8 => "i8",
        MemWidth::U8 => "u8",
        MemWidth::I16 => "i16",
        MemWidth::U16 => "u16",
        MemWidth::I32 => "i32",
        MemWidth::U32 => "u32",
        MemWidth::I64 => "i64",
        MemWidth::U64 => "u64",
        MemWidth::F32 => "f32",
        MemWidth::F64 => "f64",
    }
}

fn fmt_binop(op: IrBinOp) -> &'static str {
    match op {
        IrBinOp::Add => "add",
        IrBinOp::Sub => "sub",
        IrBinOp::Mul => "mul",
        IrBinOp::Div => "div",
        IrBinOp::Mod => "mod",
        IrBinOp::BitAnd => "bitand",
        IrBinOp::BitOr => "bitor",
        IrBinOp::BitXor => "bitxor",
        IrBinOp::Shl => "shl",
        IrBinOp::Shr => "shr",
        IrBinOp::Eq => "eq",
        IrBinOp::Ne => "ne",
        IrBinOp::Lt => "lt",
        IrBinOp::Le => "le",
        IrBinOp::Gt => "gt",
        IrBinOp::Ge => "ge",
        IrBinOp::Min => "min",
        IrBinOp::Max => "max",
        IrBinOp::SatSub => "sat_sub",
        IrBinOp::WrappingAdd => "wrapping_add",
        IrBinOp::WrappingSub => "wrapping_sub",
        IrBinOp::WrappingMul => "wrapping_mul",
        IrBinOp::FAdd => "fadd",
        IrBinOp::FSub => "fsub",
        IrBinOp::FMul => "fmul",
        IrBinOp::FDiv => "fdiv",
        IrBinOp::FEq => "feq",
        IrBinOp::FNe => "fne",
        IrBinOp::FLt => "flt",
        IrBinOp::FLe => "fle",
        IrBinOp::FGt => "fgt",
        IrBinOp::FGe => "fge",
    }
}

fn fmt_unop(op: IrUnOp) -> &'static str {
    match op {
        IrUnOp::Neg => "neg",
        IrUnOp::Not => "not",
        IrUnOp::FNeg => "fneg",
        IrUnOp::SqrtF64 => "sqrt_f64",
        IrUnOp::Popcount => "popcount",
        IrUnOp::Clz => "clz",
        IrUnOp::Ctz => "ctz",
    }
}

fn fmt_intrinsic(kind: IntrinsicKind) -> &'static str {
    match kind {
        IntrinsicKind::IoWriteStr => "io_write_str",
        IntrinsicKind::IoWriteFloat => "io_write_float",
        IntrinsicKind::IoWrite => "io_write",
        IntrinsicKind::IoPrintI64 => "io_print_i64",
        IntrinsicKind::IoPrintln => "io_println",
        IntrinsicKind::ClockNowNs => "clock_now_ns",
        IntrinsicKind::MemAlloc => "mem_alloc",
        IntrinsicKind::MemRealloc => "mem_realloc",
        IntrinsicKind::MemFree => "mem_free",
        IntrinsicKind::OsArgc => "os_argc",
        IntrinsicKind::OsArgv => "os_argv",
        IntrinsicKind::OsExecSh => "os_exec_sh",
        IntrinsicKind::FsOpen => "fs_open",
        IntrinsicKind::FsRead => "fs_read",
        IntrinsicKind::FsWrite => "fs_write",
        IntrinsicKind::FsClose => "fs_close",
        IntrinsicKind::NetTcpListen => "net_tcp_listen",
        IntrinsicKind::NetTcpAccept => "net_tcp_accept",
        IntrinsicKind::NetTcpConnect => "net_tcp_connect",
        IntrinsicKind::NetSend => "net_send",
        IntrinsicKind::NetRecv => "net_recv",
        IntrinsicKind::NetClose => "net_close",
        IntrinsicKind::HwOut => "hw_out",
        IntrinsicKind::HwIn => "hw_in",
        IntrinsicKind::MemMove => "mem_move",
        IntrinsicKind::Trap => "trap",
        IntrinsicKind::AtomicLoad => "atomic_load",
        IntrinsicKind::AtomicStore => "atomic_store",
        IntrinsicKind::AtomicCas => "atomic_cas",
        IntrinsicKind::AtomicFetchAdd => "atomic_fetch_add",
        IntrinsicKind::SyncWait => "sync_wait",
        IntrinsicKind::SyncWakeOne => "sync_wake_one",
        IntrinsicKind::ThreadSpawn => "thread_spawn",
        IntrinsicKind::ThreadJoin => "thread_join",
        IntrinsicKind::OsExit => "os_exit",
        IntrinsicKind::OsEnvLen => "os_env_len",
        IntrinsicKind::OsEnv => "os_env",
        IntrinsicKind::OsSyscall6 => "os_syscall6",
        IntrinsicKind::TimeSleepMs => "time_sleep_ms",
        IntrinsicKind::OsCwd => "os_cwd",
        IntrinsicKind::FsSeek => "fs_seek",
        IntrinsicKind::FsRemoveFile => "fs_remove_file",
        IntrinsicKind::FsStat => "fs_stat",
        IntrinsicKind::FsReadDir => "fs_read_dir",
        IntrinsicKind::NetSetReadTimeout => "net_set_read_timeout",
        IntrinsicKind::NetSetWriteTimeout => "net_set_write_timeout",
        IntrinsicKind::NetPollReadable => "net_poll_readable",
        IntrinsicKind::IoRead => "io_read",
        IntrinsicKind::IoState => "io_state",
        IntrinsicKind::IoIsTty => "io_is_tty",
        IntrinsicKind::MemTryAlloc => "mem_try_alloc",
    }
}

fn write_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{BasicBlock, BlockId, SlotId, StackSlot, StrId};
    use crate::layout::{ConstEnv, TypeLayouts};
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn formats_module_deterministically() {
        let m = IrModule {
            functions: vec![IrFunc {
                id: FuncId(0),
                name: "main".to_string(),
                is_pub: true,
                crate_name: String::new(),
                params: vec![IrParam::Scalar {
                    name: "x".to_string(),
                    val: ValueId(0),
                    ty: IrType::I64,
                }],
                ret_ty: IrRetTy::Scalar(IrType::I64),
                slots: vec![StackSlot {
                    id: SlotId(0),
                    size: 8,
                    align: 8,
                }],
                blocks: vec![
                    BasicBlock {
                        id: BlockId(0),
                        params: Vec::new(),
                        insts: vec![
                            Inst::StrPtr {
                                dst: ValueId(1),
                                str_id: StrId(0),
                            },
                            Inst::SlotAddr {
                                dst: ValueId(2),
                                slot: SlotId(0),
                            },
                            Inst::Store {
                                addr: ValueId(2),
                                offset: 0,
                                val: ValueId(0),
                                width: MemWidth::I64,
                            },
                        ],
                        term: Terminator::Jump {
                            target: BlockId(1),
                            args: vec![ValueId(0)],
                        },
                    },
                    BasicBlock {
                        id: BlockId(1),
                        params: vec![(ValueId(3), IrType::I64)],
                        insts: vec![Inst::Intrinsic {
                            dst: Some(ValueId(4)),
                            dst_len: None,
                            kind: IntrinsicKind::IoPrintI64,
                            args: vec![ValueId(3)],
                        }],
                        term: Terminator::Return {
                            val: Some(ValueId(4)),
                            len: None,
                        },
                    },
                ],
                value_types: vec![
                    IrType::I64,
                    IrType::Ptr,
                    IrType::Ptr,
                    IrType::I64,
                    IrType::I64,
                ],
                leaf_const_ret: None,
                is_extern_c: false,
                export_name: None,
            }],
            fn_index: BTreeMap::from([("main".to_string(), FuncId(0))]),
            entry: Some(FuncId(0)),
            strings: vec!["hello\n\"world\"".into()],
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::from([IntrinsicKind::IoPrintI64]),
            externs: Vec::new(),
        };

        let expected = "\
entry @main (fn0)

str @s0 = \"hello\\n\\\"world\\\"\"

pub fn @main(x: v0: i64) -> i64 {
  slot ss0: size=8, align=8
  bb0:
    v1: ptr = str_ptr @s0
    v2: ptr = slot_addr ss0
    store.i64 [v2], v0
    jmp bb1(v0)
  bb1(v3: i64):
    v4: i64 = intrinsic io_print_i64(v3)
    ret v4
}
";
        let actual = format_module(&m);
        assert_eq!(actual, expected);
        assert_eq!(format_module(&m), actual);
    }

    #[test]
    fn formats_sret_call_branch_and_handles_invalid_ids_safely() {
        let m = IrModule {
            functions: vec![IrFunc {
                id: FuncId(0),
                name: "fill".to_string(),
                is_pub: false,
                crate_name: String::new(),
                params: vec![
                    IrParam::Slice {
                        name: "buf".to_string(),
                        ptr: ValueId(0),
                        len: ValueId(1),
                    },
                    IrParam::AggPtr {
                        name: "cfg".to_string(),
                        ptr: ValueId(2),
                        size: 16,
                    },
                ],
                ret_ty: IrRetTy::SRet(16),
                slots: Vec::new(),
                blocks: vec![
                    BasicBlock {
                        id: BlockId(0),
                        params: Vec::new(),
                        insts: vec![
                            Inst::SRetAddr { dst: ValueId(3) },
                            Inst::MemCopy {
                                dst: ValueId(3),
                                src: ValueId(2),
                                size: 16,
                            },
                            Inst::Load {
                                dst: ValueId(4),
                                addr: ValueId(2),
                                offset: -8,
                                width: MemWidth::U8,
                            },
                            Inst::Call {
                                dst: None,
                                dst_len: None,
                                callee: FuncId(99),
                                args: vec![ValueId(0), ValueId(1), ValueId(2)],
                                sret: Some(ValueId(3)),
                            },
                        ],
                        term: Terminator::Branch {
                            cond: ValueId(4),
                            then_bb: BlockId(1),
                            then_args: Vec::new(),
                            else_bb: BlockId(2),
                            else_args: Vec::new(),
                        },
                    },
                    BasicBlock {
                        id: BlockId(1),
                        params: Vec::new(),
                        insts: Vec::new(),
                        term: Terminator::Return {
                            val: None,
                            len: None,
                        },
                    },
                    BasicBlock {
                        id: BlockId(2),
                        params: Vec::new(),
                        insts: Vec::new(),
                        term: Terminator::Unreachable,
                    },
                ],
                value_types: vec![
                    IrType::Ptr,
                    IrType::I64,
                    IrType::Ptr,
                    IrType::Ptr,
                    IrType::U8,
                ],
                leaf_const_ret: None,
                is_extern_c: false,
                export_name: None,
            }],
            fn_index: BTreeMap::new(),
            entry: None,
            strings: Vec::new(),
            layouts: TypeLayouts::default(),
            consts: ConstEnv::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };

        let out = format_module(&m);
        assert!(out.contains(
            "fn @fill(buf: slice(v0: ptr, v1: i64), cfg: agg(v2: ptr, size=16)) -> sret(size=16)"
        ));
        assert!(out.contains("v3: ptr = sret_addr"));
        assert!(out.contains("memcopy dst=v3, src=v2, size=16"));
        assert!(out.contains("v4: u8 = load.u8 [v2 - 8]"));
        assert!(out.contains("call @fn99(v0, v1, v2) sret=v3"));
        assert!(out.contains("br v4, bb1, bb2"));
        assert!(out.contains("unreachable"));
    }
}
