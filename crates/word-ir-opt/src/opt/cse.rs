use std::collections::BTreeMap;

use word_ir::cfg::ControlFlow;
use word_ir::{
    FuncId, Inst, IrBinOp, IrFunc, IrParam, IrType, IrUnOp, MemWidth, SlotId, StrId, Terminator,
    ValueId,
};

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

fn predicate(op: IrBinOp, lhs: ValueId, rhs: ValueId) -> Option<(Expression, bool)> {
    use IrBinOp::*;
    let (op, a, b, positive) = match op {
        Lt | Ge => (Lt, lhs, rhs, op == Lt),
        Gt | Le => (Lt, rhs, lhs, op == Gt),
        Eq | Ne => (Eq, lhs.min(rhs), lhs.max(rhs), op == Eq),
        _ => return None,
    };
    Some((Expression::Binary(op, a, b), positive))
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow, stable: bool) -> bool {
    let immutable = stable && func.blocks.iter().flat_map(|b| &b.insts).all(read_only);
    let mut memory = 0usize;
    let mut facts = BTreeMap::new();
    let mut conditions = vec![None; func.value_types.len()];
    let mut folded = false;
    let mut available = BTreeMap::new();
    let mut inserted = Vec::new();
    let mut alias = BTreeMap::new();
    let mut stack = vec![(0usize, None)];
    while let Some((b, checkpoint)) = stack.pop() {
        if let Some((mark, previous, fact)) = checkpoint {
            memory = previous;
            if let Some(key) = fact {
                facts.remove(&key);
            }
            for key in inserted.drain(mark..) {
                available.remove(&key);
            }
            continue;
        }
        let mut fact = None;
        let previous = memory;
        if let &[pred] = cfg.preds[b].as_slice() {
            if let Terminator::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } = func.blocks[pred].term
            {
                if let Some((key, positive)) = conditions[cond.0 as usize] {
                    if then_bb != else_bb && !facts.contains_key(&key) {
                        facts.insert(key, (then_bb.0 as usize == b) == positive);
                        fact = Some(key);
                    }
                }
            }
        } else {
            memory += usize::from(!immutable);
        }
        stack.push((b, Some((inserted.len(), previous, fact))));
        func.blocks[b].insts.retain_mut(|inst| {
            rewrite_inst_uses(inst, &alias);
            memory += usize::from(!read_only(inst));
            if let Inst::BinOp { dst, op, lhs, rhs } = *inst {
                let ty = func.value_types[lhs.0 as usize];
                if !ty.is_float() && ty == func.value_types[rhs.0 as usize]
                    && func.value_types[dst.0 as usize] == IrType::Bool
                {
                    if let Some((key, positive)) = predicate(op, lhs, rhs) {
                        if let Some(&known) = facts.get(&key) {
                            *inst = Inst::ConstInt { dst, val: i64::from(known == positive), ty: IrType::Bool };
                            folded = true;
                        } else {
                            conditions[dst.0 as usize] = Some((key, positive));
                        }
                    }
                }
            }
            if let Inst::Store { addr, offset, width, val } = *inst {
                let ty = func.value_types[val.0 as usize];
                if stable && offset == 0 && width == MemWidth::I64 && ty == IrType::I64
                    && func.params.iter().any(|p| matches!(p, IrParam::Scalar { val, ty: IrType::Ptr, .. } if *val == addr)) {
                    let key = (ty, Expression::Load(addr, offset, width as u8, memory));
                    available.insert(key, val);
                    inserted.push(key);
                }
                return true;
            }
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
    folded || !alias.is_empty()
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
