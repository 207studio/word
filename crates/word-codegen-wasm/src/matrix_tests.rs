use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::process::Command;

use word_ir::{
    BasicBlock, BlockId, FuncId, Inst, IrBinOp, IrFunc, IrModule, IrParam, IrRetTy, IrType, IrUnOp,
    MemWidth, SlotId, StackSlot, Terminator, ValueId,
};
use word_ir_interp::interpret_fn;

use super::compile_ir_module;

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

fn values(ty: IrType) -> Vec<i64> {
    let floats: [f64; 34] = [
        0.0,
        -0.0,
        0.5,
        -0.5,
        -0.99,
        1.0,
        1.5,
        -1.5,
        127.9,
        128.0,
        -128.9,
        -129.0,
        255.5,
        256.0,
        32767.5,
        -32769.0,
        65535.9,
        65536.0,
        2147483647.0,
        2147483648.0,
        -2147483649.0,
        4294967295.5,
        4294967296.0,
        9223372036854775807.0,
        -9223372036854777856.0,
        18446744073709551616.0,
        1e39,
        -1e39,
        1e300,
        -1e300,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        0.1,
    ];
    let ints: [i64; 20] = [
        0,
        1,
        -1,
        2,
        3,
        7,
        63,
        127,
        128,
        -128,
        255,
        32768,
        65535,
        (1 << 24) + 1,
        (1 << 53) + 1,
        0x8000_0080_0000_0001u64 as i64,
        0x8000_0000_0000_0401u64 as i64,
        i64::MAX,
        i64::MIN,
        u32::MAX as i64,
    ];
    let mut out: Vec<i64> = match ty {
        IrType::F32 => floats
            .iter()
            .map(|&f| i64::from((f as f32).to_bits()))
            .collect(),
        IrType::F64 => floats.iter().map(|f| f.to_bits() as i64).collect(),
        _ => ints
            .iter()
            .map(|&v| word_ir::canonical_int(v, ty))
            .collect(),
    };
    out.sort_unstable();
    out.dedup();
    out
}

struct Case {
    func: IrFunc,
    args: Vec<Vec<i64>>,
    float_result: Option<IrType>,
}

fn func(params: &[IrType], extra: &[IrType], ret: IrType, insts: Vec<Inst>, slot: bool) -> IrFunc {
    let mut value_types = params.to_vec();
    value_types.extend_from_slice(extra);
    let result = ValueId(value_types.len() as u32 - 1);
    IrFunc {
        id: FuncId(0),
        name: String::new(),
        is_pub: true,
        crate_name: "t".to_string(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, &ty)| IrParam::Scalar {
                name: format!("p{}", i),
                val: ValueId(i as u32),
                ty,
            })
            .collect(),
        ret_ty: IrRetTy::Scalar(ret),
        slots: if slot {
            vec![StackSlot {
                id: SlotId(0),
                size: 16,
                align: 8,
            }]
        } else {
            Vec::new()
        },
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: Vec::new(),
            insts,
            term: Terminator::Return {
                val: Some(result),
                len: None,
            },
        }],
        value_types,
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    }
}

fn is_nan(ty: IrType, bits: i64) -> bool {
    match ty {
        IrType::F32 => f32::from_bits(bits as u32).is_nan(),
        _ => f64::from_bits(bits as u64).is_nan(),
    }
}

fn run_matrix(tag: &str, mut cases: Vec<Case>) {
    for (i, case) in cases.iter_mut().enumerate() {
        case.func.id = FuncId(i as u32);
        case.func.name = format!("f{}", i);
    }
    let module = IrModule {
        fn_index: cases
            .iter()
            .map(|c| (c.func.name.clone(), c.func.id))
            .collect::<BTreeMap<_, _>>(),
        functions: cases.iter().map(|c| c.func.clone()).collect(),
        entry: None,
        strings: Vec::new(),
        layouts: word_ir::TypeLayouts::default(),
        consts: word_ir::ConstEnv::default(),
        used_intrinsics: BTreeSet::new(),
        externs: Vec::new(),
    };
    let wasm = compile_ir_module(&module).expect("compile matrix");

    let mut calls = String::new();
    let mut expected = Vec::new();
    for case in &cases {
        for args in &case.args {
            let Ok(result) = interpret_fn(&module, &case.func.name, args) else {
                continue;
            };
            let word_ir_interp::InterpVal::Scalar(v) = result.ret else {
                panic!("non-scalar result");
            };
            calls.push_str(&case.func.name);
            for a in args {
                calls.push_str(&format!(" {}", a));
            }
            calls.push('\n');
            expected.push((
                v,
                case.float_result,
                case.func.blocks[0].insts.clone(),
                args,
            ));
        }
    }
    assert!(!expected.is_empty());

    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("SKIP {}: node is not installed", tag);
        return;
    }
    let base =
        std::env::temp_dir().join(format!("word_wasm_matrix_{}_{}", std::process::id(), tag));
    let wasm_path = base.with_extension("wasm");
    let calls_path = base.with_extension("calls");
    fs::write(&wasm_path, wasm).expect("write wasm");
    fs::write(&calls_path, calls).expect("write calls");
    let script = "const fs=require('fs');const [w,c]=process.argv.slice(1);\
        WebAssembly.instantiate(fs.readFileSync(w)).then(r=>{const e=r.instance.exports;\
        const out=fs.readFileSync(c,'utf8').trim().split('\\n').map(l=>{const [n,...a]=l.split(' ');\
        return String(e[n](...a.map(BigInt)));});process.stdout.write(out.join('\\n'));});";
    let output = Command::new("node")
        .args(["-e", script])
        .arg(&wasm_path)
        .arg(&calls_path)
        .output()
        .expect("run node");
    let _ = fs::remove_file(&wasm_path);
    let _ = fs::remove_file(&calls_path);
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8_lossy(&output.stdout);
    let actual: Vec<i64> = text.lines().map(|l| l.parse().expect("i64")).collect();
    assert_eq!(actual.len(), expected.len());
    for (got, (want, float, insts, args)) in actual.into_iter().zip(expected) {
        let same = got == want || float.is_some_and(|t| is_nan(t, got) && is_nan(t, want));
        assert!(
            same,
            "{:?} args {:?}: wasm {} interp {}",
            insts, args, got, want
        );
    }
}

#[test]
fn casts_between_every_scalar_type_match_interpreter() {
    let all: Vec<IrType> = INTS
        .iter()
        .chain(&FLOATS)
        .chain(&[IrType::Bool])
        .copied()
        .collect();
    let mut cases = Vec::new();
    for &from in &all {
        for &to in &all {
            let insts = vec![Inst::Cast {
                dst: ValueId(1),
                val: ValueId(0),
                from,
                to,
            }];
            cases.push(Case {
                func: func(&[from], &[to], to, insts, false),
                args: values(from).into_iter().map(|v| vec![v]).collect(),
                float_result: to.is_float().then_some(to),
            });
        }
    }
    run_matrix("cast", cases);
}

#[test]
fn binary_and_unary_operators_match_interpreter() {
    use IrBinOp::*;
    let int_ops = [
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
        Gt,
        Le,
        Ge,
        Min,
        Max,
        SatSub,
        WrappingAdd,
        WrappingSub,
        WrappingMul,
    ];
    let float_ops = [FAdd, FSub, FMul, FDiv, FEq, FNe, FLt, FLe, FGt, FGe];
    let pairs = |ty: IrType| -> Vec<Vec<i64>> {
        let v = values(ty);
        v.iter()
            .flat_map(|&a| v.iter().map(move |&b| vec![a, b]))
            .collect()
    };
    let mut cases = Vec::new();
    for (ops, types) in [(&int_ops[..], &INTS[..]), (&float_ops[..], &FLOATS[..])] {
        for &ty in types {
            for &op in ops {
                let out = match op {
                    Eq | Ne | Lt | Gt | Le | Ge => IrType::Bool,
                    _ if op.is_float_compare() => IrType::Bool,
                    _ => ty,
                };
                let insts = vec![Inst::BinOp {
                    dst: ValueId(2),
                    op,
                    lhs: ValueId(0),
                    rhs: ValueId(1),
                }];
                let mut args = pairs(ty);
                if op == Shr {
                    let shift = ty.bits() - 1;
                    let lhs = word_ir::canonical_int((1 << shift) | 1, ty);
                    args.push(vec![lhs, i64::from(shift)]);
                }
                cases.push(Case {
                    func: func(&[ty, ty], &[out], out, insts, false),
                    args,
                    float_result: out.is_float().then_some(out),
                });
            }
        }
    }
    let unops = [
        (IrUnOp::Neg, IrType::I64),
        (IrUnOp::Neg, IrType::I8),
        (IrUnOp::Not, IrType::Bool),
        (IrUnOp::FNeg, IrType::F32),
        (IrUnOp::FNeg, IrType::F64),
    ];
    for (op, ty) in unops {
        let insts = vec![Inst::UnOp {
            dst: ValueId(1),
            op,
            val: ValueId(0),
        }];
        let args: Vec<Vec<i64>> = values(ty).into_iter().map(|v| vec![v]).collect();
        if op == IrUnOp::FNeg {
            let sign = if ty == IrType::F32 { 1 << 31 } else { i64::MIN };
            for a in &args {
                assert!(interpret_fneg(ty, a[0]) == a[0] ^ sign);
            }
        }
        cases.push(Case {
            func: func(&[ty], &[ty], ty, insts, false),
            args,
            float_result: ty.is_float().then_some(ty),
        });
    }
    run_matrix("ops", cases);
}

fn interpret_fneg(ty: IrType, bits: i64) -> i64 {
    match ty {
        IrType::F32 => i64::from((-f32::from_bits(bits as u32)).to_bits()),
        _ => (-f64::from_bits(bits as u64)).to_bits() as i64,
    }
}

#[test]
fn loads_and_stores_of_every_width_match_interpreter() {
    use MemWidth::*;
    let widths = [I8, U8, I16, U16, I32, U32, I64, U64, F32, F64];
    let mut cases = Vec::new();
    for store in widths {
        for load in widths {
            for offset in [0, 3] {
                let insts = vec![
                    Inst::SlotAddr {
                        dst: ValueId(1),
                        slot: SlotId(0),
                    },
                    Inst::MemZero {
                        dst: ValueId(1),
                        size: 16,
                    },
                    Inst::Store {
                        addr: ValueId(1),
                        offset,
                        val: ValueId(0),
                        width: store,
                    },
                    Inst::Load {
                        dst: ValueId(2),
                        addr: ValueId(1),
                        offset,
                        width: load,
                    },
                ];
                cases.push(Case {
                    func: func(
                        &[IrType::I64],
                        &[IrType::Ptr, IrType::I64],
                        IrType::I64,
                        insts,
                        true,
                    ),
                    args: values(IrType::I64).into_iter().map(|v| vec![v]).collect(),
                    float_result: None,
                });
            }
        }
    }
    run_matrix("mem", cases);
}

#[test]
fn const_float_bits_are_preserved() {
    let mut cases = Vec::new();
    for (ty, bits) in [
        (IrType::F32, 0x7fc0_0001u64),
        (IrType::F32, 0x8000_0000),
        (IrType::F64, 0x7ff8_0000_0000_0001),
        (IrType::F64, 0x3ff8_0000_0000_0000),
    ] {
        let insts = vec![Inst::ConstFloat {
            dst: ValueId(0),
            bits,
            ty,
        }];
        cases.push(Case {
            func: func(&[], &[ty], ty, insts, false),
            args: vec![Vec::new()],
            float_result: None,
        });
    }
    run_matrix("const", cases);
}

fn single(f: IrFunc, externs: Vec<word_ir::IrExtern>) -> IrModule {
    let mut f = f;
    f.name = "f".to_string();
    IrModule {
        fn_index: BTreeMap::from([(f.name.clone(), FuncId(0))]),
        functions: vec![f],
        entry: None,
        strings: Vec::new(),
        layouts: word_ir::TypeLayouts::default(),
        consts: word_ir::ConstEnv::default(),
        used_intrinsics: BTreeSet::new(),
        externs,
    }
}

#[test]
fn malformed_ir_fails_closed() {
    let call = || {
        func(
            &[IrType::I64],
            &[IrType::I64],
            IrType::I64,
            vec![Inst::ExternCall {
                dst: Some(ValueId(1)),
                name: "missing".to_string(),
                args: vec![ValueId(0)],
                arg_tys: vec![IrType::I64],
                ret_ty: IrType::I64,
            }],
            false,
        )
    };
    let error = compile_ir_module(&single(call(), Vec::new())).expect_err("unresolved");
    assert!(
        error.contains("unresolved extern symbol 'missing'"),
        "{}",
        error
    );

    let wrong = word_ir::IrExtern {
        name: "missing".to_string(),
        arg_tys: vec![IrType::F64],
        ret_ty: IrType::I64,
    };
    let error = compile_ir_module(&single(call(), vec![wrong])).expect_err("mismatch");
    assert!(error.contains("signature mismatch"), "{}", error);

    let float_on_int = func(
        &[IrType::I64, IrType::I64],
        &[IrType::I64],
        IrType::I64,
        vec![Inst::BinOp {
            dst: ValueId(2),
            op: IrBinOp::FAdd,
            lhs: ValueId(0),
            rhs: ValueId(1),
        }],
        false,
    );
    assert!(compile_ir_module(&single(float_on_int, Vec::new())).is_err());
}
