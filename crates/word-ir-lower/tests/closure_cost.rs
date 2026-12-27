use std::fs;
use std::path::Path;
use word_ast::Ownership;
use word_hir::{
    CaptureMode, DefId, HirCallTarget, HirExprKind, HirProgram, HirStmt, HirStmtKind, HirTy,
};
use word_ir::{format_module, FuncId, Inst, IntrinsicKind, IrModule, IrParam};
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_hir_to_ir_with_opt, LowerOptions, OptLevel};
use word_parse::{lexer::tokenize, parser::Parser};

fn direct_calls(hir: &HirProgram, body: &[HirStmt], order: &mut Vec<DefId>) -> usize {
    let mut calls = 0;
    for stmt in body {
        let value = match &stmt.kind {
            HirStmtKind::Return(value)
            | HirStmtKind::Let { value, .. }
            | HirStmtKind::Assign { value, .. }
            | HirStmtKind::Expr(value) => value,
            HirStmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                calls += direct_calls(hir, then_body, order) + direct_calls(hir, else_body, order);
                continue;
            }
            other => panic!("unexpected statement {other:?}"),
        };
        if let HirExprKind::Call { target, args } = &value.kind {
            let HirCallTarget::Direct(id, types) = target else {
                panic!("non-direct call {target:?}");
            };
            let f = hir.fn_by_def(*id).unwrap();
            assert!(types.is_empty() && f.type_params.is_empty());
            assert_eq!(f.params.len(), args.len());
            for (p, a) in f.params.iter().zip(args) {
                assert_eq!(p.ty, a.ty, "{}", f.name);
            }
            calls += 1;
            if !order.contains(id) {
                order.push(*id);
            }
        }
    }
    calls
}

fn call_order(hir: &HirProgram) -> Vec<DefId> {
    let complete = hir.validate_complete().unwrap();
    let mut order = vec![hir.fn_by_name("", "main").unwrap().def_id];
    let mut calls = 0;
    for i in 0..hir.fns.len() {
        let f = hir.fn_by_def(order[i]).unwrap();
        assert_eq!(f.vis.is_pub(), f.name == "probe");
        calls += direct_calls(hir, &f.body, &mut order);
    }
    for drop in &hir.drops {
        assert_eq!(drop.body.len(), 1);
        let HirStmtKind::Expr(expr) = &drop.body[0].kind else {
            panic!("missing drop trace");
        };
        assert!(matches!(&expr.kind, HirExprKind::Call {
            target: HirCallTarget::Intrinsic(word_hir::IntrinsicKind::Io, name, _), ..
        } if name == "io.println"));
    }
    assert_eq!(complete.calls, calls + hir.drops.len());
    order
}

#[derive(Debug, PartialEq)]
struct Release {
    params: Vec<Vec<(Ownership, HirTy)>>,
    ir: String,
}

fn canonical_ir(mut module: IrModule, names: &[&str], inline: bool, label: &str) -> String {
    println!("word3-ir {label}\n{}word3-end", format_module(&module));
    assert_eq!(module.entry, Some(module.fn_index["main"]));
    assert!(module.fn_index.contains_key("probe"));
    let mut order: Vec<_> = names
        .iter()
        .filter_map(|name| module.fn_index.get(*name).copied())
        .collect();
    if let Some(id) = module.fn_index.get("drop$Tag") {
        order.push(*id);
    }
    assert_eq!(order.len(), module.functions.len());
    let position = |id| FuncId(order.iter().position(|&old| old == id).unwrap() as u32);
    module.entry = module.entry.map(position);
    module.functions.sort_by_key(|f| position(f.id));
    let (mut ops, mut calls, mut copy_bytes, mut slot_bytes) = (0, 0, 0, 0);
    for f in &mut module.functions {
        assert_eq!(f.is_pub, f.name == "probe");
        assert!(!f.is_extern_c && f.export_name.is_none());
        f.id = position(f.id);
        f.name = format!("f{}", f.id.0);
        for param in &mut f.params {
            match param {
                IrParam::Scalar { name, .. } | IrParam::AggPtr { name, .. } => name.clear(),
                IrParam::Slice { .. } => panic!("unexpected slice argument"),
            }
        }
        slot_bytes += f.slots.iter().map(|s| s.size).sum::<i32>();
        for block in &mut f.blocks {
            ops += block.insts.len() + 1;
            for inst in &mut block.insts {
                match inst {
                    Inst::Call { callee, .. } => {
                        *callee = position(*callee);
                        calls += 1;
                    }
                    Inst::MemCopy { size, .. } => copy_bytes += *size,
                    Inst::ConstInt { .. }
                    | Inst::StrPtr { .. }
                    | Inst::BinOp { .. }
                    | Inst::Load { .. }
                    | Inst::Store { .. }
                    | Inst::SlotAddr { .. }
                    | Inst::MemZero { .. } => {}
                    Inst::Intrinsic {
                        kind: IntrinsicKind::IoPrintln,
                        args,
                        ..
                    } => assert_eq!(args.len(), 1),
                    other => panic!("unexpected release operation {other:?}"),
                }
            }
        }
    }
    if inline {
        assert_eq!(order.len(), 2, "{label}");
        assert_eq!(calls, 0, "{label}");
        assert_eq!(slot_bytes, 0, "{label}");
    }
    let text = format_module(&module);
    println!(
        "word3-cost {label} {} {ops} {calls} {copy_bytes} {slot_bytes} {}",
        order.len(),
        text.len()
    );
    text
}

fn compile(case: &str, form: &str, captures: &[&[CaptureMode]], drops: &[i64]) -> Release {
    let label = format!("{case}.{form}");
    let source = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../bench/word3/closures/{label}.word.tpl")),
    )
    .unwrap();
    let raw = Parser::new(tokenize(&source).unwrap())
        .parse_program_raw()
        .unwrap();
    let plans = word_hir::plan_closures(&raw).unwrap();
    let modes = plans
        .closures
        .values()
        .map(|plan| plan.captures.iter().map(|c| c.mode).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    assert_eq!(modes, captures, "{label}");
    let program = word_mono::elaborate_program(&raw).unwrap();
    assert!(program.functions.iter().all(|f| !f.is_extern_c));
    let hir = word_hir::build_hir(&program);
    let order = call_order(&hir);
    let functions: Vec<_> = order.iter().map(|id| hir.fn_by_def(*id).unwrap()).collect();
    let params = functions
        .iter()
        .map(|f| {
            f.params
                .iter()
                .map(|p| (p.ownership, p.ty.clone()))
                .collect()
        })
        .collect();
    let names: Vec<_> = functions.iter().map(|f| f.name.as_str()).collect();
    let module = compile_hir_to_ir_with_opt(
        &hir,
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
        OptLevel::Release,
    )
    .unwrap();
    let result = interpret_entry(&module).unwrap();
    assert_eq!(result.ret, InterpVal::Scalar(42), "{label}");
    assert_eq!(result.live_heap_blocks, 0, "{label}");
    let events = String::from_utf8(result.stdout).unwrap();
    assert_eq!(
        events
            .lines()
            .map(|s| s.parse::<i64>().unwrap())
            .collect::<Vec<_>>(),
        drops,
        "{label}"
    );
    let inline = matches!(case, "empty" | "scalar" | "nested");
    let ir = canonical_ir(module, &names, inline, &label);
    Release { params, ir }
}

fn compare(case: &str, captures: &[&[CaptureMode]], drops: &[i64]) {
    let explicit = compile(case, "explicit", &[], drops);
    let closure = compile(case, "closure", captures, drops);
    assert_eq!(explicit, closure, "{case}");
}

#[test]
fn empty() {
    compare("empty", &[&[]], &[]);
}

#[test]
fn scalar() {
    compare("scalar", &[&[CaptureMode::Copy]], &[]);
}

#[test]
fn shared() {
    compare("shared", &[&[CaptureMode::Shared]], &[58]);
}

#[test]
fn unique() {
    compare("unique", &[&[CaptureMode::Unique]], &[]);
}

#[test]
fn moved() {
    compare("moved", &[&[CaptureMode::Move]], &[58, 59]);
}

#[test]
fn nested() {
    compare(
        "nested",
        &[
            &[CaptureMode::Copy],
            &[CaptureMode::Copy, CaptureMode::Copy],
        ],
        &[],
    );
}
