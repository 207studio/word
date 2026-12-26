use std::collections::BTreeMap;

use word_ir::cfg::ControlFlow;
use word_ir::{FuncId, Inst, IrBinOp, IrFunc, IrType, IrUnOp, SlotId, StrId, ValueId};

use super::{for_edges, resolve_alias, rewrite_func_aliases, rewrite_inst_uses};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Expression {
    Integer(i64, IrType),
    Float(u64, IrType),
    String(StrId),
    Function(FuncId),
    Local(SlotId),
    Load(ValueId, i32, u8, usize),
    Sret,
    Binary(IrBinOp, ValueId, ValueId),
    Unary(IrUnOp, ValueId),
    Mask(ValueId),
    Cast(ValueId, IrType, IrType),
}

fn expression(inst: &Inst, memory: Option<usize>) -> Option<(ValueId, Expression)> {
    use Expression::*;
    Some(match *inst {
        Inst::ConstInt { dst, val, ty } => (dst, Integer(val, ty)),
        Inst::ConstFloat { dst, bits, ty } => (dst, Float(bits, ty)),
        Inst::StrPtr { dst, str_id } => (dst, String(str_id)),
        Inst::FuncAddr { dst, func } => (dst, Function(func)),
        Inst::SlotAddr { dst, slot } => (dst, Local(slot)),
        Inst::SRetAddr { dst } => (dst, Sret),
        Inst::Load {
            dst,
            addr,
            offset,
            width,
        } => (dst, Load(addr, offset, width as u8, memory?)),
        Inst::BinOp { dst, op, lhs, rhs } => (dst, Binary(op, lhs, rhs)),
        Inst::UnOp { dst, op, val } => (dst, Unary(op, val)),
        Inst::MaskU8 { dst, val } => (dst, Mask(val)),
        Inst::Cast { dst, val, from, to } => (dst, Cast(val, from, to)),
        _ => return None,
    })
}

fn read_only(inst: &Inst) -> bool {
    inst.is_pure() || matches!(inst, Inst::Load { .. })
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow, stable: bool) -> bool {
    let immutable = stable && func.blocks.iter().flat_map(|b| &b.insts).all(read_only);
    let mut memory = 0;
    let mut available = BTreeMap::new();
    let mut inserted = Vec::new();
    let mut alias = BTreeMap::new();
    let mut stack = vec![(0usize, None)];
    while let Some((b, checkpoint)) = stack.pop() {
        if let Some(mark) = checkpoint {
            for key in inserted.drain(mark..) {
                available.remove(&key);
            }
            continue;
        }
        stack.push((b, Some(inserted.len())));
        memory += usize::from(!immutable);
        func.blocks[b].insts.retain_mut(|inst| {
            rewrite_inst_uses(inst, &alias);
            memory += usize::from(!read_only(inst));
            let Some((dst, expr)) = expression(inst, stable.then_some(memory)) else {
                return true;
            };
            let key = (func.value_types[dst.0 as usize], expr);
            if let Some(&prior) = available.get(&key) {
                alias.insert(dst, prior);
                false
            } else {
                available.insert(key, dst);
                inserted.push(key);
                true
            }
        });
        stack.extend(cfg.children[b].iter().rev().map(|&child| (child, None)));
    }
    rewrite_func_aliases(func, &alias);
    !alias.is_empty()
}

pub(super) fn simplify_params(func: &mut IrFunc) -> bool {
    let mut inputs: Vec<Vec<_>> = func
        .blocks
        .iter()
        .map(|block| {
            block
                .params
                .iter()
                .map(|&(v, _)| (v, None, false))
                .collect()
        })
        .collect();
    for block in &mut func.blocks {
        for_edges(&mut block.term, |target, args| {
            for ((v, value, conflict), &arg) in
                inputs[target.0 as usize].iter_mut().zip(args.iter())
            {
                if *v != arg {
                    *conflict |= value.replace(arg).is_some_and(|prev| prev != arg);
                }
            }
        });
    }
    let mut alias = BTreeMap::new();
    for params in inputs.iter().skip(1) {
        for &(v, value, conflict) in params {
            if let (Some(source), false) = (value, conflict) {
                if resolve_alias(&alias, source) != v {
                    alias.insert(v, source);
                }
            }
        }
    }
    if alias.is_empty() {
        return false;
    }
    for block in &mut func.blocks {
        block.params.retain(|(v, _)| !alias.contains_key(v));
        for_edges(&mut block.term, |target, args| {
            let mut params = inputs[target.0 as usize].iter();
            args.retain(|_| !alias.contains_key(&params.next().expect("edge arity").0));
        });
    }
    rewrite_func_aliases(func, &alias);
    true
}
