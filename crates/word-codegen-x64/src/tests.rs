use super::CodegenX64;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> word_ast::ast::Program {
    let tokens = tokenize(src).expect("tokenize");
    let mut p = Parser::new(tokens);
    p.parse_program().expect("parse")
}

#[test]
fn register_chain_only_allocates_saves_and_real_locals() {
    use word_ir_lower::{compile_to_ir_with_opt, LowerOptions, OptLevel};

    let program = parse(
        r#"
        pub extern "C" fn scale(a: i64) -> i64 {
            ret (((((a + 5) * 7) ^ 9) << 3) - 1024) | 4;
        }
    "#,
    );
    let compile = |opt| {
        compile_to_ir_with_opt(
            &program,
            LowerOptions {
                keep_pub_exports: true,
            },
            opt,
        )
        .unwrap()
    };
    let fast = compile(OptLevel::Fast);
    let frame = super::FrameLayout::build(&fast.functions[0]).unwrap();
    assert_eq!(frame.allocation.used_gprs, [3, 12]);
    assert_eq!(frame.allocation.spills, 0);
    assert_eq!(frame.slot_disps, [-24]);
    assert_eq!(frame.frame_size, 32);

    let module = compile(OptLevel::Release);
    let f = &module.functions[0];
    let frame = super::FrameLayout::build(f).unwrap();
    assert_eq!(frame.allocation.used_gprs, [3, 12]);
    assert_eq!(frame.allocation.spills, 0);
    assert_eq!(frame.frame_size, 16);
    let mut cg = CodegenX64::new(&module, false);
    cg.compile_ir_fn(&module, f).unwrap();
    assert!(cg.code.windows(4).any(|w| w == [0x4c, 0x6b, 0xc3, 7]));
    assert!(cg
        .code
        .starts_with(&[0x55, 0x48, 0x89, 0xe5, 0x53, 0x41, 0x54]));
    assert!(cg.code.ends_with(&[0x41, 0x5c, 0x5b, 0x5d, 0xc3]));
}

#[test]
fn live_values_avoid_volatile_registers_at_calls_and_intrinsics() {
    use super::{FrameLayout, Inst, Location, CALLEE_SAVED};
    use word_ir::IrBinOp;

    for call in [
        "let _ = clobber(a);",
        "let _ = io.println(a);",
        "let _ = os.syscall6(3, a, 0, 0, 0, 1, 2);",
    ] {
        let program = parse(&format!(
            r#"
            extern "C" {{ fn clobber(a: i64) -> i64; }}
            pub extern "C" fn keep(a: i64, b: f64) -> i64 eff {{ ffi, io, os }} {{
                let x = a * 7;
                let z = a * 11;
                let y = b + 2.5;
                {call}
                ret x + z + (y as i64);
            }}"#
        ));
        let module = super::compile_to_ir(
            &program,
            super::LowerOptions {
                keep_pub_exports: true,
            },
        )
        .unwrap();
        let f = &module.functions[0];
        let frame = FrameLayout::build(f).unwrap();
        let mut live = Vec::new();
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            match inst {
                Inst::BinOp {
                    op: IrBinOp::Mul | IrBinOp::FAdd,
                    dst,
                    ..
                } => live.push(frame.allocation.location(*dst).unwrap()),
                Inst::ExternCall { .. } | Inst::Intrinsic { .. } => break,
                _ => {}
            }
        }
        assert!(
            matches!(live.as_slice(), [Location::Reg(x), Location::Reg(z), Location::Stack(_)]
                if CALLEE_SAVED.contains(x) && CALLEE_SAVED.contains(z) && x != z),
            "{call}: {live:?}"
        );
        let mut cg = CodegenX64::new(&module, false);
        cg.compile_ir_fn(&module, f).unwrap();
    }
}

#[test]
fn extended_register_alu_comparisons_and_memory_encode_directly() {
    use super::{Encode, Integer, Operand, Reg, RSI, RSP};
    use word_ir::{IrBinOp, MemWidth};

    let module =
        super::compile_to_ir(&parse("fn main() -> i64 { ret 0; }"), Default::default()).unwrap();
    let mut cg = CodegenX64::new(&module, false);
    let [a, b, out] = [12, 13, 14].map(Reg::new);
    let [lhs, rhs, dst] = [a, b, out].map(Operand::Reg);
    cg.emit_int_binop(IrBinOp::Add, false, dst, lhs, rhs)
        .unwrap();
    assert_eq!(cg.code, [0x4d, 0x89, 0xe6, 0x4d, 0x03, 0xf5]);
    cg.code.clear();
    cg.emit_int_binop(IrBinOp::Mul, false, dst, lhs, Operand::Imm(7))
        .unwrap();
    assert_eq!(cg.code, [0x4d, 0x6b, 0xf4, 7]);
    cg.code.clear();
    cg.emit_int_binop(IrBinOp::Shl, false, dst, lhs, Operand::Imm(3))
        .unwrap();
    assert_eq!(cg.code, [0x4d, 0x89, 0xe6, 0x49, 0xc1, 0xe6, 3]);
    cg.code.clear();
    cg.emit_int_binop(IrBinOp::Lt, false, dst, lhs, rhs)
        .unwrap();
    assert_eq!(
        cg.code,
        [0x4d, 0x3b, 0xe5, 0x41, 0x0f, 0x9c, 0xc6, 0x45, 0x0f, 0xb6, 0xf6]
    );
    cg.code.clear();
    cg.emit_load_reg_disp(out, a, 0, MemWidth::U64);
    cg.emit_store_reg_disp(b, 0, out, MemWidth::U8);
    cg.emit_store_reg_disp(RSP, 0, RSI, MemWidth::U8);
    assert_eq!(
        cg.code,
        [0x4d, 0x8b, 0x34, 0x24, 0x45, 0x88, 0x75, 0, 0x40, 0x88, 0x34, 0x24]
    );
}

#[test]
fn test_x64_minimal_elf_and_baremetal_sizes_and_headers() {
    let prog = parse("fn main() -> i64 { ret 42; }");
    let elf = CodegenX64::compile_to_elf_bytes(&prog).expect("elf");
    assert!(elf.len() <= 206, "elf size {} > 206", elf.len());
    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([elf[16], elf[17]]), 3);
    assert_eq!(u16::from_le_bytes([elf[18], elf[19]]), 62);
    assert_eq!(u16::from_le_bytes([elf[56], elf[57]]), 2);

    let bm = CodegenX64::compile_to_baremetal_bytes(&prog, 0x100000).expect("baremetal");
    assert!(bm.len() <= 23, "baremetal size {} > 23", bm.len());
    assert!(!bm.windows(2).any(|w| w == [0x0f, 0x05]));
}

#[test]
fn test_x64_linux_rejects_hw_port_io_and_baremetal_accepts_it() {
    use word_ast::ast::{Expr, ExprKind, FnDecl, Program, Span, Stmt, StmtKind, Type};

    let prog_out = parse("fn main() -> i64 eff { hw } { hw.out(1016, 65); ret 0; }");
    assert!(CodegenX64::compile_to_elf_bytes(&prog_out).is_err());
    let bm_out = CodegenX64::compile_to_baremetal_bytes(&prog_out, 0x100000).expect("bm out");
    assert!(bm_out.contains(&0xee));
    assert!(!bm_out.windows(2).any(|w| w == [0x0f, 0x05]));

    let sp = Span::new(1, 1);
    let prog_in = Program {
        drops: Vec::new(),
        extern_fns: Vec::new(),
        dispatch_tables: Default::default(),
        imports: Vec::new(),
        uses: Vec::new(),
        consts: Vec::new(),
        resources: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        type_aliases: Vec::new(),
        ifaces: Vec::new(),
        iface_impls: Vec::new(),
        functions: vec![FnDecl {
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_lemma: false,
            is_ghost: false,
            is_extern_c: false,
            is_pub: true,
            crate_name: "main".to_string(),
            name: "main".to_string(),
            params: Vec::new(),
            ret_ty: Type::I64,
            ret_ownership: word_ast::ast::Ownership::Copy,
            ret_refinement: None,
            effects: vec!["hw".to_string()],
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            body: vec![Stmt {
                kind: StmtKind::Return(Expr {
                    kind: ExprKind::Call {
                        type_args: Vec::new(),
                        callee: "hw.in".to_string(),
                        args: vec![Expr {
                            kind: ExprKind::Int(1016),
                            span: sp,
                        }],
                    },
                    span: sp,
                }),
                span: sp,
            }],
            span: sp,
        }],
    };
    assert!(CodegenX64::compile_to_elf_bytes(&prog_in).is_err());
    let bm_in = CodegenX64::compile_to_baremetal_bytes(&prog_in, 0x100000).expect("bm in");
    assert!(bm_in.contains(&0xec));
    assert!(!bm_in.windows(2).any(|w| w == [0x0f, 0x05]));
}

#[test]
fn test_x64_ir_compiles_all_ops_abi_overflow_aggregates_and_examples() {
    let src = r#"
        struct Pair { a: i64 = 10, b: i64 = 32 }
        enum Msg { Data(Slice<u8>) = 1, Num(i64) = 2, Empty = 3 }

        fn sum8(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64 {
            ret a + b + c + d + e + f + g + h;
        }

        fn swap_pair(p: Pair) -> Pair {
            ret Pair { a: p.b, b: p.a };
        }

        fn all_ops(x: i64, y: i64) -> i64 {
            let r: i64 = (x + y) - (x * 2) + (x / 3) + (x % 3);
            let b: i64 = ((x & y) | (x ^ y)) + (x << 1) + (x >> 1);
            let m: i64 = min(x, y) + max(x, y) + sat_sub(x, y);
            let w: i64 = wrapping_add(x, y) + wrapping_sub(x, y) + wrapping_mul(x, y);
            let c: bool = !(x == y) && (x != y) && (x < y || x <= y || x > y || x >= y);
            if c { ret -r + b + m + w; }
            ret 0;
        }

        fn main() -> i64 eff { io, mem, os } {
            let p = Pair {};
            let q = swap_pair(p);
            let s = sum8(1, 2, 3, 4, 5, 6, 7, 8);
            let o = all_ops(q.a, q.b);
            let argc: i64 = os.argc();
            let arg0: Slice<u8> = os.argv(0);
            let _ = io.println("hi");
            let _ = io.print_i64(s + o + argc + arg0.len);
            let buf: i64 = mem.alloc(64);
            mem.free(buf, 64);
            let m = Msg::Data("ok");
            let k: i64 = match m {
                Msg::Data(d) => d.len,
                Msg::Num(n) => n,
                Msg::Empty => 0
            };
            ret k;
        }
    "#;
    let prog = parse(src);
    let elf = CodegenX64::compile_to_elf_bytes(&prog).expect("elf compile");
    assert_eq!(&elf[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([elf[56], elf[57]]), 3);

    for path in [
        "../../examples/http_loopback_demo.word",
        "../../examples/v2_1_showcase.word",
    ] {
        let ex_src = std::fs::read_to_string(path).expect(path);
        let ex_prog = parse(&ex_src);
        let ex_elf = CodegenX64::compile_to_elf_bytes(&ex_prog)
            .unwrap_or_else(|e| panic!("failed x64 ELF compile for {}: {}", path, e));
        assert_eq!(&ex_elf[0..4], b"\x7fELF");
    }
}

#[test]
fn register_pressure_uses_string_registers_only_outside_bulk_copies() {
    use super::{FrameLayout, Inst, Location};
    let program = parse(include_str!("../tests/fixtures/strided.word"));
    let module = super::compile_to_ir(
        &program,
        super::LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap();
    let mut f = module.functions[0].clone();
    assert_eq!(f.name, "strided");
    let frame = FrameLayout::build(&f).unwrap();
    assert_eq!(frame.allocation.spills, 0);
    let mut cg = CodegenX64::new(&module, false);
    cg.compile_ir_fn(&module, &f).unwrap();
    let addr = word_ir::ValueId(f.value_types.len() as u32);
    f.value_types.push(word_ir::IrType::Ptr);
    f.slots.push(word_ir::StackSlot {
        id: word_ir::SlotId(0),
        size: 32,
        align: 8,
    });
    f.blocks[0].insts.splice(
        0..0,
        [
            Inst::SlotAddr {
                dst: addr,
                slot: word_ir::SlotId(0),
            },
            Inst::MemZero {
                dst: addr,
                size: 32,
            },
        ],
    );
    let frame = FrameLayout::build(&f).unwrap();
    assert!(f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .flat_map(Inst::defs)
        .all(|v| !matches!(frame.allocation.location(v), Some(Location::Reg(6 | 7)))));
}
