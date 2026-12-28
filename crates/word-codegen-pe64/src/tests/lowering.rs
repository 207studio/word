mod memcopy {
    include!("../../../word-codegen-x64/tests/fixtures/memcopy.rs");
}

#[test]
fn memcopy_preserves_overlap_and_guards() {
    let module = memcopy::module();
    word_ir::verify_module(&module).unwrap();
    let result = word_ir_interp::interpret_entry(&module).unwrap();
    assert_eq!(result.ret, word_ir_interp::InterpVal::Scalar(0));
    let pe = compile_ir_to_pe64_bytes(&module).unwrap();
    let exe = image_path();
    fs::write(&exe, pe).unwrap();
    let asm = objdump::inspect(&exe, "-d");
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(0));
    fs::remove_file(exe).unwrap();
    assert!(asm.contains("movdqu"));
    assert!(!asm.contains("(bad)") && !asm.contains("<unknown>"));
}

#[test]
fn packed_slice_loops_match_scalar_ir() {
    let program = parse(include_str!(
        "../../../word-codegen-x64/tests/fixtures/packed.word"
    ));
    let module = compile_to_ir(
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap();
    let result = word_ir_interp::interpret_entry(&module).unwrap();
    assert_eq!(result.ret, word_ir_interp::InterpVal::Scalar(42));
    let pe = compile_ir_to_pe64_bytes(&module).unwrap();
    assert!(pe.windows(4).any(|w| w == [0x66, 0x0f, 0x66, 0xd1]));
    assert!(pe
        .windows(6)
        .any(|w| w == [0xf3, 0x41, 0x0f, 0x7f, 0x04, 0xc3]));
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        let exe = image_path();
        fs::write(&exe, pe).unwrap();
        let output = Command::new(&exe).output().unwrap();
        fs::remove_file(exe).unwrap();
        assert_eq!(output.status.code(), Some(42));
    }
}

#[test]
fn test_ir_parallel_block_param_swap_unreachable_and_all_binops() {
    let mut fn_index = BTreeMap::new();
    fn_index.insert("main".to_string(), FuncId(0));

    let func = IrFunc {
        id: FuncId(0),
        name: "main".to_string(),
        is_pub: true,
        crate_name: "main".to_string(),
        params: Vec::new(),
        ret_ty: IrRetTy::Scalar(IrType::I64),
        slots: Vec::new(),
        value_types: vec![
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::Bool,
            IrType::I64,
        ],
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
        blocks: vec![
            BasicBlock {
                id: BlockId(0),
                params: Vec::new(),
                insts: vec![
                    Inst::ConstInt {
                        dst: ValueId(0),
                        val: 10,
                        ty: IrType::I64,
                    },
                    Inst::ConstInt {
                        dst: ValueId(1),
                        val: 32,
                        ty: IrType::I64,
                    },
                ],
                term: Terminator::Jump {
                    target: BlockId(1),
                    args: vec![ValueId(0), ValueId(1)],
                },
            },
            BasicBlock {
                id: BlockId(1),
                params: vec![(ValueId(2), IrType::I64), (ValueId(3), IrType::I64)],
                insts: vec![
                    Inst::BinOp {
                        dst: ValueId(4),
                        op: IrBinOp::Min,
                        lhs: ValueId(2),
                        rhs: ValueId(3),
                    },
                    Inst::BinOp {
                        dst: ValueId(5),
                        op: IrBinOp::Lt,
                        lhs: ValueId(2),
                        rhs: ValueId(3),
                    },
                ],
                term: Terminator::Branch {
                    cond: ValueId(5),
                    then_bb: BlockId(1),
                    then_args: vec![ValueId(3), ValueId(2)],
                    else_bb: BlockId(2),
                    else_args: vec![ValueId(4)],
                },
            },
            BasicBlock {
                id: BlockId(2),
                params: vec![(ValueId(6), IrType::I64)],
                insts: Vec::new(),
                term: Terminator::Return {
                    val: Some(ValueId(6)),
                    len: None,
                },
            },
            BasicBlock {
                id: BlockId(3),
                params: Vec::new(),
                insts: Vec::new(),
                term: Terminator::Unreachable,
            },
        ],
    };

    let module = IrModule {
        functions: vec![func],
        fn_index,
        entry: Some(FuncId(0)),
        strings: Vec::new(),
        layouts: TypeLayouts::default(),
        consts: ConstEnv::default(),
        used_intrinsics: BTreeSet::new(),
        externs: Vec::new(),
    };

    let pe = CodegenPe64::compile_module(&module).expect("IR module compile failed");
    assert_eq!(&pe[0..2], b"MZ");
    let text = &pe[0x200..0x400];
    assert!(
        text.windows(2).any(|w| w == [0x0f, 0x0b]),
        "Terminator::Unreachable must emit ud2 (0f 0b)"
    );
}

#[test]
fn test_all_ir_insts_win64_abi_and_objdump_disassembly() {
    use word_ir::{SlotId, StackSlot, StrId};

    let all_ops = [
        IrBinOp::Add,
        IrBinOp::Sub,
        IrBinOp::Mul,
        IrBinOp::Div,
        IrBinOp::Mod,
        IrBinOp::BitAnd,
        IrBinOp::BitOr,
        IrBinOp::BitXor,
        IrBinOp::Shl,
        IrBinOp::Shr,
        IrBinOp::Eq,
        IrBinOp::Ne,
        IrBinOp::Lt,
        IrBinOp::Le,
        IrBinOp::Gt,
        IrBinOp::Ge,
        IrBinOp::Min,
        IrBinOp::Max,
        IrBinOp::SatSub,
        IrBinOp::WrappingAdd,
        IrBinOp::WrappingSub,
        IrBinOp::WrappingMul,
    ];

    let mut value_types = vec![IrType::I64, IrType::I64];
    let mut insts = vec![
        Inst::ConstInt {
            dst: ValueId(0),
            val: 100,
            ty: IrType::I64,
        },
        Inst::ConstInt {
            dst: ValueId(1),
            val: 7,
            ty: IrType::I64,
        },
    ];
    let mut acc = ValueId(0);
    for op in all_ops {
        let dst = ValueId(value_types.len() as u32);
        value_types.push(IrType::I64);
        insts.push(Inst::BinOp {
            dst,
            op,
            lhs: acc,
            rhs: ValueId(1),
        });
        acc = dst;
    }

    let neg_v = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::UnOp {
        dst: neg_v,
        op: IrUnOp::Neg,
        val: acc,
    });

    let not_v = ValueId(value_types.len() as u32);
    value_types.push(IrType::Bool);
    insts.push(Inst::UnOp {
        dst: not_v,
        op: IrUnOp::Not,
        val: neg_v,
    });

    let u8_v = ValueId(value_types.len() as u32);
    value_types.push(IrType::U8);
    insts.push(Inst::MaskU8 {
        dst: u8_v,
        val: not_v,
    });

    let str_v = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    insts.push(Inst::StrPtr {
        dst: str_v,
        str_id: StrId(0),
    });

    let s0_addr = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    insts.push(Inst::SlotAddr {
        dst: s0_addr,
        slot: SlotId(0),
    });
    let s1_addr = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    insts.push(Inst::SlotAddr {
        dst: s1_addr,
        slot: SlotId(1),
    });

    insts.push(Inst::Store {
        addr: s0_addr,
        offset: 0,
        val: u8_v,
        width: MemWidth::U8,
    });
    insts.push(Inst::Store {
        addr: s0_addr,
        offset: 8,
        val: acc,
        width: MemWidth::I64,
    });
    let ld_u8 = ValueId(value_types.len() as u32);
    value_types.push(IrType::U8);
    insts.push(Inst::Load {
        dst: ld_u8,
        addr: s0_addr,
        offset: 0,
        width: MemWidth::U8,
    });
    let ld_i64 = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Load {
        dst: ld_i64,
        addr: s0_addr,
        offset: 8,
        width: MemWidth::I64,
    });

    for sz in [1, 8, 16, 37] {
        insts.push(Inst::MemCopy {
            dst: s1_addr,
            src: s0_addr,
            size: sz,
        });
        insts.push(Inst::MemZero {
            dst: s1_addr,
            size: sz,
        });
    }

    let sret_call_slot = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    insts.push(Inst::SlotAddr {
        dst: sret_call_slot,
        slot: SlotId(2),
    });
    insts.push(Inst::Call {
        dst: None,
        dst_len: None,
        callee: FuncId(1),
        args: vec![ValueId(0), ValueId(1), ld_u8, ld_i64, ValueId(0)],
        sret: Some(sret_call_slot),
    });

    let sl_ptr = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    let sl_len = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Call {
        dst: Some(sl_ptr),
        dst_len: Some(sl_len),
        callee: FuncId(2),
        args: vec![str_v, ValueId(1)],
        sret: None,
    });

    let io1 = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Intrinsic {
        dst: Some(io1),
        dst_len: None,
        kind: IntrinsicKind::IoWriteStr,
        args: vec![sl_ptr, sl_len],
    });
    let io2 = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Intrinsic {
        dst: Some(io2),
        dst_len: None,
        kind: IntrinsicKind::IoWrite,
        args: vec![io1],
    });
    let io3 = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Intrinsic {
        dst: Some(io3),
        dst_len: None,
        kind: IntrinsicKind::IoPrintln,
        args: vec![sl_ptr, sl_len],
    });
    let io4 = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Intrinsic {
        dst: Some(io4),
        dst_len: None,
        kind: IntrinsicKind::IoPrintI64,
        args: vec![io3],
    });
    let clk = ValueId(value_types.len() as u32);
    value_types.push(IrType::I64);
    insts.push(Inst::Intrinsic {
        dst: Some(clk),
        dst_len: None,
        kind: IntrinsicKind::ClockNowNs,
        args: Vec::new(),
    });
    let mem_p = ValueId(value_types.len() as u32);
    value_types.push(IrType::Ptr);
    insts.push(Inst::Intrinsic {
        dst: Some(mem_p),
        dst_len: None,
        kind: IntrinsicKind::MemAlloc,
        args: vec![ValueId(0)],
    });
    insts.push(Inst::Intrinsic {
        dst: None,
        dst_len: None,
        kind: IntrinsicKind::MemFree,
        args: vec![mem_p, ValueId(0)],
    });

    let main_fn = IrFunc {
        id: FuncId(0),
        name: "main".to_string(),
        is_pub: true,
        crate_name: "main".to_string(),
        params: Vec::new(),
        ret_ty: IrRetTy::Scalar(IrType::I64),
        slots: vec![
            StackSlot {
                id: SlotId(0),
                size: 40,
                align: 8,
            },
            StackSlot {
                id: SlotId(1),
                size: 40,
                align: 8,
            },
            StackSlot {
                id: SlotId(2),
                size: 16,
                align: 8,
            },
        ],
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts,
            term: Terminator::Return {
                val: Some(clk),
                len: None,
            },
        }],
        value_types,
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    };

    let sret_callee = IrFunc {
        id: FuncId(1),
        name: "fill_sret".to_string(),
        is_pub: false,
        crate_name: "main".to_string(),
        params: vec![
            IrParam::Scalar {
                name: "a".to_string(),
                val: ValueId(0),
                ty: IrType::I64,
            },
            IrParam::Scalar {
                name: "b".to_string(),
                val: ValueId(1),
                ty: IrType::I64,
            },
            IrParam::Scalar {
                name: "c".to_string(),
                val: ValueId(2),
                ty: IrType::I64,
            },
            IrParam::Scalar {
                name: "d".to_string(),
                val: ValueId(3),
                ty: IrType::I64,
            },
            IrParam::Scalar {
                name: "e".to_string(),
                val: ValueId(4),
                ty: IrType::I64,
            },
        ],
        ret_ty: IrRetTy::SRet(16),
        slots: Vec::new(),
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts: vec![
                Inst::SRetAddr { dst: ValueId(5) },
                Inst::Store {
                    addr: ValueId(5),
                    offset: 0,
                    val: ValueId(4),
                    width: MemWidth::I64,
                },
            ],
            term: Terminator::Return {
                val: None,
                len: None,
            },
        }],
        value_types: vec![
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::I64,
            IrType::Ptr,
        ],
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    };

    let slice_callee = IrFunc {
        id: FuncId(2),
        name: "id_slice".to_string(),
        is_pub: false,
        crate_name: "main".to_string(),
        params: vec![IrParam::Slice {
            name: "s".to_string(),
            ptr: ValueId(0),
            len: ValueId(1),
        }],
        ret_ty: IrRetTy::Slice,
        slots: Vec::new(),
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Return {
                val: Some(ValueId(0)),
                len: Some(ValueId(1)),
            },
        }],
        value_types: vec![IrType::Ptr, IrType::I64],
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    };

    let mut fn_index = BTreeMap::new();
    fn_index.insert("main".to_string(), FuncId(0));
    fn_index.insert("fill_sret".to_string(), FuncId(1));
    fn_index.insert("id_slice".to_string(), FuncId(2));

    let module = IrModule {
        functions: vec![main_fn, sret_callee, slice_callee],
        fn_index,
        entry: Some(FuncId(0)),
        strings: vec!["hello".into()],
        layouts: TypeLayouts::default(),
        consts: ConstEnv::default(),
        used_intrinsics: BTreeSet::from([
            IntrinsicKind::IoWriteStr,
            IntrinsicKind::IoWrite,
            IntrinsicKind::IoPrintln,
            IntrinsicKind::IoPrintI64,
            IntrinsicKind::ClockNowNs,
            IntrinsicKind::MemAlloc,
            IntrinsicKind::MemFree,
        ]),
        externs: Vec::new(),
    };

    word_ir::verify_module(&module).expect("synthetic IR module must verify");
    let pe = CodegenPe64::compile_module(&module).expect("compile_module failed");

    let path = image_path();
    fs::write(&path, &pe).expect("write temp exe");
    let asm = objdump::inspect(&path, "-d");
    fs::remove_file(path).unwrap();
    assert!(
        !asm.contains("(bad)") && !asm.contains("<unknown>"),
        "objdump -d found invalid x86-64 opcode:\n{}",
        asm
    );
    assert!(asm.contains("cmovl"), "missing cmovl in disassembly");
    assert!(asm.contains("cmovg"), "missing cmovg in disassembly");
    assert!(asm.contains("idiv"), "missing idiv in disassembly");
    assert!(asm.contains("sar"), "missing sar in disassembly");
    assert!(asm.contains("shl"), "missing shl in disassembly");
}

#[test]
fn io_helpers_follow_ir_operand_count() {
    use IntrinsicKind::{IoPrintI64, IoPrintln, IoWrite};
    for (kind, n, direct) in [
        (IoWrite, 1, "$stdio_integer"),
        (IoWrite, 2, "$stdio_write"),
        (IoWrite, 3, "$win.WinWrite"),
        (IoPrintI64, 2, "$stdio_integer"),
        (IoPrintln, 1, "$stdio_integer"),
        (IoPrintln, 2, "$stdio_write"),
    ] {
        let mut module = one_block_module(
            vec![IrType::I64; 2],
            vec![
                Inst::ConstInt {
                    dst: ValueId(0),
                    val: 1,
                    ty: IrType::I64,
                },
                Inst::Intrinsic {
                    dst: Some(ValueId(1)),
                    dst_len: None,
                    kind,
                    args: vec![ValueId(0); n],
                },
            ],
        );
        module.used_intrinsics.insert(kind);
        module.functions[0].blocks[0].term = Terminator::Return {
            val: Some(ValueId(1)),
            len: None,
        };
        let (pe, plan) = live::capture(true, || compile_ir_to_pe64_bytes(&module).unwrap());
        assert_eq!(pe, compile_ir_to_pe64_bytes(&module).unwrap());
        let plan = plan.unwrap();
        let main = plan.spans.iter().find(|s| s.owner == "main").unwrap();
        let buffered = n != 3;
        let mut expected = vec![direct];
        if buffered {
            expected.push("$stdio_write");
        }
        assert_eq!(
            main.relocations
                .iter()
                .map(|edge| edge.target.as_str())
                .collect::<Vec<_>>(),
            expected
        );
        if buffered {
            let writer = plan
                .spans
                .iter()
                .find(|s| s.owner == "$stdio_write")
                .unwrap();
            assert!(writer
                .relocations
                .iter()
                .any(|r| r.target == "$win.WinWrite"));
        }
        let emitted: BTreeSet<_> = plan
            .spans
            .iter()
            .filter(|s| s.kind == SpanKind::Helper)
            .map(|s| s.owner.clone())
            .collect();
        let mut helpers = BTreeSet::from(["$win.WinWrite".to_owned()]);
        if buffered {
            helpers.extend(expected.into_iter().map(str::to_owned));
        }
        assert_eq!(emitted, helpers);
        assert_eq!(plan.planned, emitted);
        let mut imports = BTreeSet::from([
            "KERNEL32.dll!ExitProcess".to_owned(),
            "KERNEL32.dll!GetStdHandle".to_owned(),
            "KERNEL32.dll!WriteFile".to_owned(),
        ]);
        if buffered {
            imports.insert("KERNEL32.dll!GetConsoleMode".to_owned());
        }
        assert_eq!(plan.imports, imports);
    }
}

fn compile_two_param_func(mut module: IrModule, result: ValueId) -> Vec<u8> {
    let func = &mut module.functions[0];
    func.params = (0..2)
        .map(|id| IrParam::Scalar {
            name: format!("p{id}"),
            val: ValueId(id),
            ty: func.value_types[id as usize],
        })
        .collect();
    func.ret_ty = IrRetTy::Scalar(func.value_types[result.0 as usize]);
    func.blocks[0].term = Terminator::Return {
        val: Some(result),
        len: None,
    };
    word_ir::verify_module(&module).unwrap();

    let mut cg = CodegenPe64::new(&module);
    cg.compile_func(&module.functions[0]).unwrap();
    cg.code
}

#[test]
fn right_shift_uses_lhs_signedness() {
    use IrType::*;
    use ValueId as V;

    for (types, modrm) in [([I8, I16, I32, I64], 0xf8), ([U8, U16, U32, U64], 0xe8)] {
        for ty in types {
            let shift = Inst::BinOp {
                dst: V(2),
                op: IrBinOp::Shr,
                lhs: V(0),
                rhs: V(1),
            };
            let module = one_block_module(vec![ty, I64, I64], vec![shift]);
            let code = compile_two_param_func(module, V(2));
            assert!(
                code.windows(3)
                    .any(|w| w[..2] == [0x48, 0xd3] && w[2] & 0xf8 == modrm),
                "{ty:?}"
            );
        }
    }
}

#[test]
fn register_alu_shift_and_compare_need_no_local_stack() {
    use ValueId as V;
    let mut module = one_block_module(
        vec![IrType::I64; 6],
        vec![
            Inst::ConstInt {
                dst: V(2),
                val: 3,
                ty: IrType::I64,
            },
            Inst::BinOp {
                dst: V(3),
                op: IrBinOp::Add,
                lhs: V(0),
                rhs: V(1),
            },
            Inst::BinOp {
                dst: V(4),
                op: IrBinOp::Shl,
                lhs: V(3),
                rhs: V(2),
            },
            Inst::BinOp {
                dst: V(5),
                op: IrBinOp::Lt,
                lhs: V(4),
                rhs: V(1),
            },
        ],
    );
    module.functions[0].value_types[5] = IrType::Bool;
    assert_eq!(
        compile_two_param_func(module, V(5)),
        [
            0x53, 0x56, 0x57, 0x48, 0x89, 0xcb, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xdf, 0x48, 0x01,
            0xf7, 0x48, 0x89, 0xfb, 0x48, 0xc1, 0xe3, 0x03, 0x48, 0x39, 0xf3, 0x40, 0x0f, 0x9c,
            0xc7, 0x40, 0x0f, 0xb6, 0xff, 0x48, 0x89, 0xf8, 0x5f, 0x5e, 0x5b, 0xc3,
        ]
    );
}

#[test]
fn extended_bases_and_low_byte_registers_encode_rex_sib_and_displacement() {
    let mut cg = CodegenPe64::new(&one_block_module(vec![], vec![]));
    let r13 = Reg::new(13);
    cg.emit_store_reg_disp(R12, 0, RSI, MemWidth::U8);
    cg.emit_store_reg_disp(r13, 0, RDI, MemWidth::U8);
    cg.emit_load_reg_disp(r13, R12, -8, MemWidth::I64);
    cg.emit_load_reg_disp(R12, r13, 128, MemWidth::I32);
    cg.emit_canonical(RDI, RSI, IrType::U8);
    assert_eq!(
        cg.code,
        [
            0x41, 0x88, 0x34, 0x24, 0x41, 0x88, 0x7d, 0x00, 0x4d, 0x8b, 0x6c, 0x24, 0xf8, 0x4d,
            0x63, 0xa5, 0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xfe,
        ]
    );
}

#[test]
fn win64_call_space_spills_and_page_probes() {
    use word_ir::{SlotId, StackSlot};
    for count in 0..=10 {
        let mut module = one_block_module(vec![IrType::I64; count], vec![]);
        let func = &mut module.functions[0];
        func.params = (0..count)
            .map(|id| IrParam::Scalar {
                name: format!("p{id}"),
                val: ValueId(id as u32),
                ty: IrType::I64,
            })
            .collect();
        func.blocks[0].insts.push(Inst::Call {
            dst: None,
            dst_len: None,
            callee: func.id,
            args: (0..count as u32).map(ValueId).collect(),
            sret: None,
        });
        let layout = FnLayout::build(func).unwrap();
        assert_eq!(layout.frame.saved.len(), count.min(7));
        assert_eq!(layout.allocation.spills, count.saturating_sub(7));
        assert_eq!(layout.spill_base, 8 * count.max(4) as i32);
        let bytes = 8 * (count.max(4) + count) as u32;
        assert_eq!(layout.frame.size, (bytes + 8).next_multiple_of(16) - 8);
        assert_eq!(
            layout.incoming_disp(4).unwrap(),
            layout.frame.size as i32 + 40
        );
    }

    let mut module = one_block_module(
        vec![IrType::Ptr],
        vec![Inst::SlotAddr {
            dst: ValueId(0),
            slot: SlotId(0),
        }],
    );
    for pages in [1, 2, 3] {
        let size = PAGE_SIZE * pages;
        module.functions[0].slots = vec![StackSlot {
            id: SlotId(0),
            size: size as i32,
            align: 16,
        }];
        let mut cg = CodegenPe64::new(&module);
        cg.compile_func(&module.functions[0]).unwrap();
        assert!(cg
            .code
            .windows(10)
            .any(|w| w == [0x48, 0x81, 0xec, 0x00, 0x10, 0x00, 0x00, 0x85, 0x04, 0x24,]));
        if pages > 1 {
            assert!(cg
                .code
                .windows(6)
                .any(|w| w == [0x48, 0x29, 0xc4, 0x85, 0x04, 0x24]));
        }
    }
}

fn rejected(module: &IrModule, needle: &str) {
    let err = CodegenPe64::compile_module(module).expect_err(needle);
    assert!(err.contains(needle), "{err}");
}

#[test]
fn invalid_value_ids_are_rejected_before_allocation() {
    let mut module = one_block_module(vec![IrType::I64], vec![]);
    module.functions[0].blocks[0].term = Terminator::Return {
        val: Some(ValueId(9)),
        len: None,
    };
    let err = compile_ir_to_pe64_bytes(&module).unwrap_err();
    assert!(err.contains("v9"), "{err}");
}

#[test]
fn test_operand_class_mismatches_fail_closed() {
    let binop = |op, ty| {
        one_block_module(
            vec![ty, ty, IrType::I64],
            vec![Inst::BinOp {
                dst: ValueId(2),
                op,
                lhs: ValueId(0),
                rhs: ValueId(1),
            }],
        )
    };
    rejected(&binop(IrBinOp::Add, IrType::F64), "BinOp Add");
    rejected(&binop(IrBinOp::FAdd, IrType::I64), "BinOp FAdd");
    let unop = |op, ty| {
        one_block_module(
            vec![ty, ty],
            vec![Inst::UnOp {
                dst: ValueId(1),
                op,
                val: ValueId(0),
            }],
        )
    };
    rejected(&unop(IrUnOp::Neg, IrType::F32), "UnOp Neg");
    rejected(&unop(IrUnOp::FNeg, IrType::I64), "UnOp FNeg");
}

#[test]
fn test_unresolved_or_mismatched_extern_fails_closed() {
    let call = |name: &str| {
        one_block_module(
            vec![IrType::I64],
            vec![Inst::ExternCall {
                dst: Some(ValueId(0)),
                name: name.to_string(),
                args: Vec::new(),
                arg_tys: Vec::new(),
                ret_ty: IrType::I64,
            }],
        )
    };
    rejected(&call("ghost"), "unresolved extern symbol 'ghost'");
    rejected(&call(""), "unresolved extern symbol ''");
    let mut module = call("ghost");
    module.externs = vec![IrExtern {
        name: "ghost".to_string(),
        arg_tys: Vec::new(),
        ret_ty: IrType::I32,
    }];
    rejected(&module, "does not match its declaration");
}

#[test]
fn test_invalid_exports_fail_closed() {
    let mut module = one_block_module(Vec::new(), Vec::new());
    module.functions[0].is_extern_c = true;
    rejected(&module, "has no export name");

    module.functions[0].export_name = Some("x".to_string());
    let mut twin = module.functions[0].clone();
    twin.id = FuncId(1);
    module.functions.push(twin);
    rejected(&module, "duplicate export symbol 'x'");

    module.functions.pop();
    module.functions[0].ret_ty = IrRetTy::Slice;
    rejected(&module, "must return a scalar or unit");
}

#[test]
fn test_malformed_runtime_intrinsics_fail_closed() {
    let intrinsic = |kind, args: Vec<ValueId>, dst| {
        let mut module = one_block_module(
            vec![IrType::I64, IrType::I64],
            vec![Inst::Intrinsic {
                dst,
                dst_len: None,
                kind,
                args,
            }],
        );
        module.used_intrinsics = BTreeSet::from([kind]);
        module
    };
    for (kind, arity) in [
        (IntrinsicKind::Trap, 0),
        (IntrinsicKind::MemMove, 3),
        (IntrinsicKind::AtomicCas, 3),
        (IntrinsicKind::SyncWait, 2),
        (IntrinsicKind::SyncWakeOne, 1),
        (IntrinsicKind::FsOpen, 4),
        (IntrinsicKind::OsArgc, 0),
        (IntrinsicKind::OsArgv, 1),
        (IntrinsicKind::MemTryAlloc, 1),
        (IntrinsicKind::FsReadDir, 4),
        (IntrinsicKind::FsStat, 4),
        (IntrinsicKind::NetSend, 3),
        (IntrinsicKind::ThreadJoin, 1),
        (IntrinsicKind::OsExit, 1),
    ] {
        let wrong = vec![ValueId(0); arity + 1];
        rejected(
            &intrinsic(kind, wrong, None),
            &format!("expects {arity} args"),
        );
    }
    rejected(
        &intrinsic(IntrinsicKind::OsEnv, vec![ValueId(0); 2], Some(ValueId(1))),
        "OsEnv without a length result",
    );
    rejected(
        &intrinsic(IntrinsicKind::OsArgv, vec![ValueId(0)], Some(ValueId(1))),
        "OsArgv without a length result",
    );
    let dangling = one_block_module(
        vec![IrType::Ptr],
        vec![Inst::FuncAddr {
            dst: ValueId(0),
            func: FuncId(9),
        }],
    );
    rejected(&dangling, "unresolved call target");
}

#[test]
fn win64_float_spills_use_rsp_above_shadow_space() {
    let mut cg = CodegenPe64::new(&one_block_module(vec![], vec![]));
    cg.emit_binop(
        IrBinOp::FAdd,
        IrType::F64,
        Operand::Stack(48),
        Operand::Stack(32),
        Operand::Stack(40),
    )
    .unwrap();
    assert_eq!(
        cg.code,
        [
            0xf3, 0x0f, 0x7e, 0x44, 0x24, 32, 0xf2, 0x0f, 0x58, 0x44, 0x24, 40, 0xf2, 0x0f, 0x11,
            0x44, 0x24, 48,
        ]
    );
}

#[test]
fn isolated_runtime_calls_reject_invalid_inputs_and_limit_imports() {
    use IntrinsicKind::*;
    for (kind, args, symbol, result) in [
        (OsCwd, &[0, 0][..], "GetCurrentDirectoryW", -1),
        (TimeSleepMs, &[0], "Sleep", 0),
        (FsSeek, &[0, 0, 3], "SetFilePointerEx", -87),
        (FsRemoveFile, &[0, 4096], "DeleteFileW", -206),
        (FsStat, &[0, 1, 0, 2], "GetFileAttributesExW", -87),
        (FsReadDir, &[0, 4096, 0, 1], "FindClose", -206),
        (NetSetReadTimeout, &[-1, -1], "setsockopt", -10022),
        (NetSetWriteTimeout, &[-1, 2147483648], "setsockopt", -10022),
        (NetPollReadable, &[-1, -1], "select", -10022),
        (MemTryAlloc, &[268435457], "VirtualAlloc", 0),
        (MemAlloc, &[0], "VirtualAlloc", 137),
    ] {
        let dst = ValueId(args.len() as u32);
        let mut types = vec![IrType::I64; args.len()];
        types.push(if matches!(kind, MemAlloc | MemTryAlloc) {
            IrType::Ptr
        } else {
            IrType::I64
        });
        let mut insts: Vec<_> = args
            .iter()
            .enumerate()
            .map(|(i, &val)| Inst::ConstInt {
                dst: ValueId(i as u32),
                val,
                ty: IrType::I64,
            })
            .collect();
        insts.push(Inst::Intrinsic {
            dst: Some(dst),
            dst_len: None,
            kind,
            args: (0..dst.0).map(ValueId).collect(),
        });
        let mut module = one_block_module(types, insts);
        module.used_intrinsics.insert(kind);
        module.functions[0].blocks[0].term = Terminator::Return {
            val: Some(dst),
            len: None,
        };
        let (pe, plan) = live::capture(true, || compile_ir_to_pe64_bytes(&module).unwrap());
        let plan = plan.unwrap();
        let dll = if matches!(
            kind,
            NetSetReadTimeout | NetSetWriteTimeout | NetPollReadable
        ) {
            os::WS2_32
        } else {
            KERNEL32
        };
        assert!(
            plan.imports.contains(&format!("{dll}!{symbol}")),
            "{kind:?}"
        );
        let helper_exits = plan
            .spans
            .iter()
            .filter(|s| s.kind == SpanKind::Helper)
            .flat_map(|s| &s.relocations)
            .any(|edge| edge.target == "KERNEL32.dll!ExitProcess");
        assert_eq!(helper_exits, kind == MemAlloc);
        let path = image_path();
        fs::write(&path, pe).unwrap();
        let asm = objdump::inspect(&path, "-d");
        assert!(
            !asm.contains("(bad)") && !asm.contains("<unknown>"),
            "{asm}"
        );
        if cfg!(all(windows, target_arch = "x86_64")) {
            assert_eq!(
                Command::new(&path).status().unwrap().code(),
                Some(result),
                "{kind:?}"
            );
        }
        fs::remove_file(path).unwrap();
    }
}
