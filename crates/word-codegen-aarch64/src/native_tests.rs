use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use word_ir::{
    canonical_int, verify_module, BasicBlock, BlockId, FuncId, Inst, IrBinOp, IrFunc, IrModule,
    IrParam, IrRetTy, IrType, IrUnOp, SlotId, StackSlot, Terminator, ValueId,
};
use word_ir_interp::{interpret_fn, InterpVal};

use crate::compile_ir_to_object_artifact;
use crate::macho64::{wrap_macho64_arm64_object, ApplePlatform};

const INTS: [IrType; 9] = [
    IrType::I8,
    IrType::I16,
    IrType::I32,
    IrType::I64,
    IrType::U8,
    IrType::U16,
    IrType::U32,
    IrType::U64,
    IrType::Usize,
];
const FLOATS: [IrType; 2] = [IrType::F32, IrType::F64];

struct Case {
    func: IrFunc,
    inputs: Vec<Vec<i64>>,
}

fn c_param(ty: IrType) -> &'static str {
    match ty {
        IrType::F32 => "float",
        IrType::F64 => "double",
        _ => "int64_t",
    }
}

fn func(
    name: String,
    params: &[IrType],
    ret: IrType,
    mut value_types: Vec<IrType>,
    insts: Vec<Inst>,
    result: u32,
    slots: Vec<StackSlot>,
) -> IrFunc {
    for (i, &ty) in params.iter().enumerate() {
        value_types[i] = ty;
    }
    IrFunc {
        id: FuncId(0),
        name,
        is_pub: true,
        crate_name: "t".to_string(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, &ty)| IrParam::Scalar {
                name: format!("p{i}"),
                val: ValueId(i as u32),
                ty,
            })
            .collect(),
        ret_ty: IrRetTy::Scalar(ret),
        slots,
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts,
            term: Terminator::Return {
                val: Some(ValueId(result)),
                len: None,
            },
        }],
        value_types,
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    }
}

fn run_cases(mut cases: Vec<Case>) {
    static ID: AtomicU64 = AtomicU64::new(0);
    for (i, case) in cases.iter_mut().enumerate() {
        case.func.id = FuncId(i as u32);
    }
    let module = IrModule {
        functions: cases.iter().map(|c| c.func.clone()).collect(),
        fn_index: cases
            .iter()
            .map(|c| (c.func.name.clone(), c.func.id))
            .collect::<BTreeMap<_, _>>(),
        entry: None,
        strings: Vec::new(),
        layouts: Default::default(),
        consts: Default::default(),
        used_intrinsics: BTreeSet::new(),
        externs: Vec::new(),
    };
    verify_module(&module).expect("verify");

    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\
         static float f32(uint64_t b){float f;uint32_t w=(uint32_t)b;memcpy(&f,&w,4);return f;}\n\
         static double f64(uint64_t b){double d;memcpy(&d,&b,8);return d;}\n",
    );
    let mut main = String::from("int main(void){\n");
    let mut expected = Vec::new();
    for (n, case) in cases.iter().enumerate() {
        let f = &case.func;
        let params: Vec<IrType> = f.value_types[..f.params.len()].to_vec();
        let IrRetTy::Scalar(ret) = f.ret_ty else {
            panic!("scalar return expected")
        };
        let decl: Vec<&str> = params.iter().map(|&t| c_param(t)).collect();
        writeln!(c, "{} {}({});", c_param(ret), f.name, decl.join(",")).unwrap();

        let mut rows = Vec::new();
        for input in &case.inputs {
            let canon: Vec<i64> = input
                .iter()
                .zip(&params)
                .map(|(&v, &t)| match t {
                    IrType::F32 => v as u32 as i64,
                    IrType::Bool => (v as u8 != 0) as i64,
                    t => canonical_int(v, t),
                })
                .collect();
            let Ok(out) = interpret_fn(&module, &f.name, &canon) else {
                continue;
            };
            let InterpVal::Scalar(v) = out.ret else {
                panic!("scalar result expected")
            };
            expected.push((f.name.clone(), canon, v));
            rows.push(input.clone());
        }
        if rows.is_empty() {
            continue;
        }
        write!(
            c,
            "static const uint64_t in{n}[][{}]={{",
            params.len().max(1)
        )
        .unwrap();
        for row in &rows {
            let cells: Vec<String> = row.iter().map(|&v| format!("{}ull", v as u64)).collect();
            write!(c, "{{{}}},", cells.join(",")).unwrap();
        }
        c.push_str("};\n");
        let args: Vec<String> = params
            .iter()
            .enumerate()
            .map(|(i, &t)| match t {
                IrType::F32 => format!("f32(in{n}[i][{i}])"),
                IrType::F64 => format!("f64(in{n}[i][{i}])"),
                _ => format!("(int64_t)in{n}[i][{i}]"),
            })
            .collect();
        writeln!(
            main,
            "for(int i=0;i<{};i++){{ {} r={}({}); uint64_t b=0; memcpy(&b,&r,sizeof r); printf(\"%llu\\n\",(unsigned long long)b); }}",
            rows.len(),
            c_param(ret),
            f.name,
            args.join(",")
        )
        .unwrap();
    }
    main.push_str("return 0;}\n");
    c.push_str(&main);

    let artifact = compile_ir_to_object_artifact(&module).expect("codegen");
    let obj = wrap_macho64_arm64_object(&artifact, ApplePlatform::MacOS).expect("macho");
    let base = std::env::temp_dir().join(format!(
        "word_a64_diff_{}_{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&base).unwrap();
    let (o, src, exe) = (base.join("w.o"), base.join("d.c"), base.join("d"));
    std::fs::write(&o, obj).unwrap();
    std::fs::write(&src, c).unwrap();
    let cc = Command::new("cc")
        .arg(&src)
        .arg(&o)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("cc");
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe).output().expect("run");
    assert!(run.status.success(), "exit {:?}", run.status);
    let got: Vec<i64> = String::from_utf8(run.stdout)
        .unwrap()
        .lines()
        .map(|l| l.parse::<u64>().unwrap() as i64)
        .collect();
    assert_eq!(got.len(), expected.len());
    let is_nan = |ty: IrRetTy, v: i64| match ty {
        IrRetTy::Scalar(IrType::F32) => f32::from_bits(v as u32).is_nan(),
        IrRetTy::Scalar(IrType::F64) => f64::from_bits(v as u64).is_nan(),
        _ => false,
    };
    let mut bad = Vec::new();
    for (g, (name, input, want)) in got.iter().zip(&expected) {
        let ret = module.functions[module.fn_index[name].0 as usize].ret_ty;
        if g != want && !(is_nan(ret, *g) && is_nan(ret, *want)) {
            bad.push(format!("{name}{input:?}: native {g:#x} interp {want:#x}"));
        }
    }
    assert!(
        bad.is_empty(),
        "{} mismatches:\n{}",
        bad.len(),
        bad[..bad.len().min(30)].join("\n")
    );
    let _ = std::fs::remove_dir_all(&base);
}

fn samples(ty: IrType) -> Vec<i64> {
    match ty {
        IrType::F64 => [
            0.0,
            -0.0,
            0.5,
            1.0,
            -1.0,
            1.5,
            -2.5,
            127.9,
            -128.9,
            255.5,
            256.0,
            32768.0,
            -32769.0,
            65536.0,
            2147483648.0,
            -2147483649.0,
            4294967296.0,
            9223372036854775807.0,
            -9223372036854775808.0,
            18446744073709551615.0,
            1e300,
            -1e300,
            1.000_000_059_604_644_8,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ]
        .iter()
        .map(|v: &f64| v.to_bits() as i64)
        .collect(),
        IrType::F32 => [
            0.0f32,
            -0.0,
            0.5,
            1.0,
            -1.0,
            -2.5,
            127.9,
            -129.0,
            255.5,
            65536.0,
            2147483648.0,
            4294967296.0,
            9223372036854775807.0,
            18446744073709551615.0,
            1e38,
            f32::INFINITY,
            f32::NEG_INFINITY,
            f32::NAN,
        ]
        .iter()
        .map(|v| v.to_bits() as i64)
        .collect(),
        IrType::Bool => vec![0, 1],
        _ => {
            let mut v: Vec<i64> = [
                0,
                1,
                2,
                7,
                63,
                -1,
                -7,
                i8::MIN as i64,
                i8::MAX as i64,
                u8::MAX as i64,
                i16::MIN as i64,
                u16::MAX as i64,
                i32::MIN as i64,
                i32::MAX as i64,
                u32::MAX as i64,
                i64::MIN,
                i64::MAX,
                0x0020_0000_2000_0001,
                0x8000_0080_0000_0001u64 as i64,
                0x1234_5678_9abc_def0,
            ]
            .iter()
            .map(|&x| canonical_int(x, ty))
            .collect();
            v.sort_unstable();
            v.dedup();
            v
        }
    }
}

fn pairs(a: IrType) -> Vec<Vec<i64>> {
    let s = samples(a);
    s.iter()
        .flat_map(|&x| s.iter().map(move |&y| vec![x, y]))
        .collect()
}

#[test]
fn every_cast_pair_matches_interpreter() {
    let all: Vec<IrType> = INTS
        .iter()
        .chain(&FLOATS)
        .copied()
        .chain([IrType::Bool])
        .collect();
    let mut cases = Vec::new();
    for &from in &all {
        for &to in &all {
            if to == IrType::Bool && from != IrType::Bool {
                continue;
            }
            cases.push(Case {
                func: func(
                    format!("cast_{from:?}_{to:?}"),
                    &[from],
                    to,
                    vec![from, to],
                    vec![Inst::Cast {
                        dst: ValueId(1),
                        val: ValueId(0),
                        from,
                        to,
                    }],
                    1,
                    Vec::new(),
                ),
                inputs: samples(from).into_iter().map(|v| vec![v]).collect(),
            });
        }
    }
    run_cases(cases);
}

fn binop_case(op: IrBinOp, ty: IrType, ret: IrType, leaf: bool) -> Case {
    let mut insts = vec![Inst::BinOp {
        dst: ValueId(2),
        op,
        lhs: ValueId(0),
        rhs: ValueId(1),
    }];
    let mut values = vec![ty, ty, ret];
    let mut slots = Vec::new();
    if !leaf {
        values.push(IrType::Ptr);
        slots.push(StackSlot {
            id: SlotId(0),
            size: 8,
            align: 8,
        });
        insts.push(Inst::SlotAddr {
            dst: ValueId(3),
            slot: SlotId(0),
        });
    }
    let inputs = if matches!(op, IrBinOp::Shl | IrBinOp::Shr) {
        samples(ty)
            .into_iter()
            .flat_map(|x| [0i64, 1, 7, 31, 63].map(|s| vec![x, s]))
            .collect()
    } else {
        pairs(ty)
    };
    Case {
        func: func(
            format!("op_{op:?}_{ty:?}_{}", leaf as u8),
            &[ty, ty],
            ret,
            values,
            insts,
            2,
            slots,
        ),
        inputs,
    }
}

#[test]
fn integer_leaf_keeps_incoming_registers_and_returns_without_a_frame() {
    let mut case = binop_case(IrBinOp::WrappingMul, IrType::I64, IrType::I64, true);
    case.func.value_types.push(IrType::I64);
    case.func.blocks[0].insts.push(Inst::BinOp {
        dst: ValueId(3),
        op: IrBinOp::WrappingAdd,
        lhs: ValueId(2),
        rhs: ValueId(1),
    });
    case.func.blocks[0].term = Terminator::Return {
        val: Some(ValueId(3)),
        len: None,
    };
    let layout = crate::FnLayout::build(&case.func, true).unwrap();
    assert_eq!(layout.frame_size, 0);
    run_cases(vec![case]);
}

#[test]
fn shifted_bit_masks_match_interpreter() {
    let mut cases = Vec::new();
    for op in [IrBinOp::BitAnd, IrBinOp::BitOr, IrBinOp::BitXor] {
        for val in [0, 1, 126, 128, 254, 255, 0x555, 0x800, 0xffe, 0xfff] {
            let ty = IrType::I64;
            let insts = vec![
                Inst::ConstInt {
                    dst: ValueId(1),
                    val,
                    ty,
                },
                Inst::BinOp {
                    dst: ValueId(2),
                    op,
                    lhs: ValueId(0),
                    rhs: ValueId(1),
                },
            ];
            cases.push(Case {
                func: func(
                    format!("mask_{op:?}_{val}"),
                    &[ty],
                    ty,
                    vec![ty; 3],
                    insts,
                    2,
                    Vec::new(),
                ),
                inputs: samples(ty).into_iter().map(|x| vec![x]).collect(),
            });
        }
    }
    run_cases(cases);
}

#[test]
fn every_integer_binop_matches_interpreter() {
    use IrBinOp::*;
    let ops = [
        Add,
        Sub,
        Mul,
        Div,
        Mod,
        BitAnd,
        BitOr,
        BitXor,
        Shl,
        Shr,
        Eq,
        Ne,
        Lt,
        Le,
        Gt,
        Ge,
        Min,
        Max,
        SatSub,
        WrappingAdd,
        WrappingSub,
        WrappingMul,
    ];
    let mut cases = Vec::new();
    for ty in INTS {
        for op in ops {
            let ret = if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) {
                IrType::Bool
            } else {
                ty
            };
            for leaf in [true, false] {
                if leaf || matches!(ty, IrType::I64 | IrType::U64) {
                    let mut case = binop_case(op, ty, ret, leaf);
                    if ret == ty && ty.bits() < 64 {
                        case.func.value_types.push(ty);
                        let dst = ValueId(case.func.value_types.len() as u32 - 1);
                        case.func.blocks[0].insts.push(Inst::Cast {
                            dst,
                            val: ValueId(2),
                            from: ty,
                            to: ty,
                        });
                        case.func.blocks[0].term = Terminator::Return {
                            val: Some(dst),
                            len: None,
                        };
                    }
                    cases.push(case);
                }
            }
        }
    }
    run_cases(cases);
}

#[test]
fn every_float_op_matches_interpreter_including_nan() {
    use IrBinOp::*;
    let mut cases = Vec::new();
    for ty in FLOATS {
        for op in [FAdd, FSub, FMul, FDiv, FEq, FNe, FLt, FLe, FGt, FGe] {
            let ret = if matches!(op, FAdd | FSub | FMul | FDiv) {
                ty
            } else {
                IrType::Bool
            };
            cases.push(binop_case(op, ty, ret, true));
        }
        cases.push(Case {
            func: func(
                format!("fneg_{ty:?}"),
                &[ty],
                ty,
                vec![ty, ty],
                vec![Inst::UnOp {
                    dst: ValueId(1),
                    op: IrUnOp::FNeg,
                    val: ValueId(0),
                }],
                1,
                Vec::new(),
            ),
            inputs: samples(ty).into_iter().map(|v| vec![v]).collect(),
        });
    }
    run_cases(cases);
}

#[test]
fn mismatched_operand_classes_fail_closed() {
    for (op, ty) in [(IrBinOp::Add, IrType::F64), (IrBinOp::FAdd, IrType::I64)] {
        let case = binop_case(op, ty, ty, true);
        let module = IrModule {
            functions: vec![case.func],
            fn_index: BTreeMap::new(),
            entry: None,
            strings: Vec::new(),
            layouts: Default::default(),
            consts: Default::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };
        let err = compile_ir_to_object_artifact(&module).expect_err("must fail");
        assert!(err.contains("is not defined"), "{err}");
    }
}

#[test]
fn casts_to_bool_from_non_bool_fail_closed() {
    for from in [IrType::I64, IrType::F64] {
        let cast = func(
            "bad".to_string(),
            &[from],
            IrType::Bool,
            vec![from, IrType::Bool],
            vec![Inst::Cast {
                dst: ValueId(1),
                val: ValueId(0),
                from,
                to: IrType::Bool,
            }],
            1,
            Vec::new(),
        );
        let module = IrModule {
            functions: vec![cast],
            fn_index: BTreeMap::new(),
            entry: None,
            strings: Vec::new(),
            layouts: Default::default(),
            consts: Default::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };
        let err = compile_ir_to_object_artifact(&module).expect_err("must fail");
        assert!(err.contains("invalid cast"), "{err}");
    }
}
