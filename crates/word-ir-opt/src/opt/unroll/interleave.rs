use std::collections::{BTreeMap, BTreeSet};

use word_ir::cfg::ControlFlow;
use word_ir::{BasicBlock, BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{batch_bound, collect_consts, fresh, split, Constants};

const LANES: usize = 8;

#[cfg(test)]
mod tests;

type Values = BTreeMap<ValueId, ValueId>;

fn branch(block: &BasicBlock) -> Option<(usize, usize)> {
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        then_args,
        else_args,
    } = &block.term
    else {
        return None;
    };
    if then_bb == else_bb
        || !then_args.is_empty()
        || !else_args.is_empty()
        || !matches!(block.insts.last(), Some(Inst::BinOp { dst, .. }) if dst == cond)
    {
        return None;
    }
    Some((then_bb.0 as usize, else_bb.0 as usize))
}

fn jump(block: &BasicBlock) -> Option<(usize, &[ValueId])> {
    match &block.term {
        Terminator::Jump { target, args } => Some((target.0 as usize, args)),
        _ => None,
    }
}

fn comparison(block: &BasicBlock) -> Option<(ValueId, ValueId)> {
    match block.insts.as_slice() {
        [Inst::BinOp {
            lhs,
            rhs,
            op: IrBinOp::Lt,
            ..
        }] => Some((*lhs, *rhs)),
        _ => None,
    }
}

struct Search {
    header: usize,
    prefix: usize,
    walk: usize,
    probe: usize,
    finish: usize,
    key: ValueId,
    key_inputs: BTreeSet<ValueId>,
    middle: ValueId,
    one: ValueId,
}

fn pure(func: &IrFunc, inst: &Inst, constants: &Constants, step: ValueId) -> bool {
    use IrBinOp::*;
    if inst
        .uses()
        .into_iter()
        .chain(inst.defs())
        .any(|v| super::value_type(func, v) != Some(IrType::I64))
    {
        return false;
    }
    match *inst {
        Inst::BinOp {
            op: WrappingMul | WrappingAdd | WrappingSub | BitAnd | BitOr | BitXor,
            ..
        } => true,
        Inst::BinOp {
            op: Shl | Shr, rhs, ..
        } => constants.get(&rhs).is_some_and(|n| (0..64).contains(n)),
        Inst::BinOp { op: Add, dst, .. } => dst == step,
        _ => false,
    }
}

fn analyze(
    func: &IrFunc,
    cfg: &ControlFlow,
    header: usize,
    constants: &Constants,
) -> Option<Search> {
    use IrBinOp::*;
    let blocks = &func.blocks;
    let outer = &blocks[header];
    let (index, limit) = comparison(outer)?;
    let (prefix, _) = branch(outer)?;
    let (walk, bounds) = jump(&blocks[prefix])?;
    let (lo, hi) = comparison(&blocks[walk])?;
    let (probe, finish) = branch(&blocks[walk])?;
    let (left, right) = branch(&blocks[probe])?;
    let (back, next) = jump(&blocks[finish])?;
    let (lower, yes) = jump(&blocks[left])?;
    let (upper, no) = jump(&blocks[right])?;
    let [start, len] = bounds else { return None };
    let position = outer
        .params
        .iter()
        .position(|p| p.0 == index && p.1 == IrType::I64)?;
    let step = next.get(position).copied()?;
    if back != header
        || lower != walk
        || upper != walk
        || constants.get(start) != Some(&0)
        || blocks[walk].params != [(lo, IrType::I64), (hi, IrType::I64)]
        || outer
            .params
            .iter()
            .any(|p| p.0 == limit || p.1 != IrType::I64)
        || [index, limit, *start, *len]
            .iter()
            .any(|&v| super::value_type(func, v) != Some(IrType::I64))
        || !cfg.dominates(header, finish)
        || cfg.preds[walk].len() != 3
        || [
            (prefix, header),
            (probe, walk),
            (finish, walk),
            (left, probe),
            (right, probe),
        ]
        .iter()
        .any(|&(b, pred)| !blocks[b].params.is_empty() || cfg.preds[b] != [pred])
        || blocks[prefix].insts.len() + blocks[finish].insts.len() > 16
        || !blocks[prefix]
            .insts
            .iter()
            .chain(&blocks[finish].insts)
            .all(|inst| pure(func, inst, constants, step))
        || split(&blocks[finish].insts, constants, step, Add) != Some((index, 1))
    {
        return None;
    }
    let [Inst::BinOp {
        dst: gap,
        op: Sub,
        lhs: high,
        rhs: low,
    }, Inst::BinOp {
        dst: half,
        op: Shr,
        lhs: diff,
        rhs: one,
    }, Inst::BinOp {
        dst: middle,
        op: Add,
        lhs: base,
        rhs: delta,
    }, Inst::BinOp {
        dst: offset,
        op: Mul,
        lhs: idx,
        rhs: stride,
    }, Inst::BinOp {
        dst: address,
        op: Add,
        lhs: data,
        rhs: bytes,
    }, Inst::Load {
        dst: item,
        addr,
        offset: 0,
        width,
    }, Inst::BinOp {
        op: Lt,
        lhs: value,
        rhs: key,
        ..
    }] = blocks[probe].insts.as_slice()
    else {
        return None;
    };
    let [Inst::BinOp {
        op: Add,
        lhs: pivot,
        rhs: advance,
        dst: successor,
    }] = blocks[left].insts.as_slice()
    else {
        return None;
    };
    if *high != hi
        || *low != lo
        || gap != diff
        || constants.get(one) != Some(&1)
        || *base != lo
        || delta != half
        || idx != middle
        || offset != bytes
        || addr != address
        || constants.get(stride) != Some(&(width.bytes() as i64))
        || item != value
        || super::value_type(func, *data) != Some(IrType::Ptr)
        || super::value_type(func, *address) != Some(IrType::Ptr)
        || [
            gap, half, middle, offset, key, item, successor, stride, one, advance,
        ]
        .iter()
        .any(|&&v| super::value_type(func, v) != Some(IrType::I64))
        || [data, len].into_iter().any(|v| {
            outer.params.iter().any(|p| p.0 == *v)
                || blocks[prefix]
                    .insts
                    .iter()
                    .flat_map(Inst::defs)
                    .any(|d| d == *v)
        })
        || pivot != middle
        || constants.get(advance) != Some(&1)
        || yes != [*successor, hi]
        || no != [lo, *middle]
        || !blocks[right].insts.is_empty()
    {
        return None;
    }
    let mut forbidden = BTreeSet::from([lo, hi]);
    forbidden.extend(
        blocks[finish]
            .insts
            .iter()
            .chain(&blocks[walk].insts)
            .chain(&blocks[probe].insts)
            .flat_map(Inst::defs),
    );
    let mut key_inputs = BTreeSet::from([*key]);
    loop {
        let prior = key_inputs.len();
        for inst in blocks[prefix].insts.iter().rev() {
            if inst.defs().iter().any(|v| key_inputs.contains(v)) {
                key_inputs.extend(inst.uses());
            }
        }
        for (&(param, _), &value) in outer.params.iter().zip(next) {
            if key_inputs.contains(&param) {
                key_inputs.insert(value);
            }
        }
        if prior == key_inputs.len() {
            break;
        }
    }
    if !forbidden.is_disjoint(&key_inputs) {
        return None;
    }
    Some(Search {
        header,
        prefix,
        walk,
        probe,
        finish,
        key: *key,
        key_inputs,
        middle: *middle,
        one: *one,
    })
}

fn copy_insts(types: &mut Vec<IrType>, block: &BasicBlock, names: &mut Values) -> Vec<Inst> {
    let mut insts = block.insts.clone();
    for inst in &mut insts {
        super::super::visit_inst_uses(inst, |v| *v = *names.get(v).unwrap_or(v));
        let (Inst::BinOp { dst, .. } | Inst::Load { dst, .. }) = inst else {
            unreachable!()
        };
        let ty = types[dst.0 as usize];
        let new = fresh(types, ty);
        names.insert(*dst, new);
        *dst = new;
    }
    insts
}

fn br(cond: ValueId, yes: BlockId, no: BlockId) -> Terminator {
    Terminator::Branch {
        cond,
        then_bb: yes,
        then_args: vec![],
        else_bb: no,
        else_args: vec![],
    }
}

fn emit(blocks: &mut Vec<BasicBlock>, params: &[ValueId], insts: Vec<Inst>, term: Terminator) {
    blocks.push(BasicBlock {
        id: BlockId(blocks.len() as u32),
        params: params.iter().map(|&v| (v, IrType::I64)).collect(),
        insts,
        term,
    });
}

fn goto(target: BlockId, args: Vec<ValueId>) -> Terminator {
    Terminator::Jump { target, args }
}

fn less(dst: ValueId, lhs: ValueId, rhs: ValueId) -> Inst {
    Inst::BinOp {
        dst,
        op: IrBinOp::Lt,
        lhs,
        rhs,
    }
}

fn resolve(names: &Values, value: ValueId) -> ValueId {
    names.get(&value).copied().unwrap_or(value)
}

impl Search {
    fn probe(
        &self,
        func: &mut IrFunc,
        bounds: [ValueId; 2],
        key: ValueId,
        params: &[ValueId],
    ) -> [ValueId; 2] {
        let (lo, hi) = comparison(&func.blocks[self.walk]).unwrap();
        let mut names = Values::from([(lo, bounds[0]), (hi, bounds[1]), (self.key, key)]);
        let block = &func.blocks[self.probe];
        let insts = copy_insts(&mut func.value_types, block, &mut names);
        let Terminator::Branch { cond, .. } = block.term else {
            unreachable!()
        };
        let pivot = names[&self.middle];
        let next = fresh(&mut func.value_types, IrType::I64);
        let i = func.blocks.len() as u32;
        let after = BlockId(i + 2);
        emit(
            &mut func.blocks,
            params,
            insts,
            Terminator::Branch {
                cond: names[&cond],
                then_bb: BlockId(i + 1),
                then_args: vec![],
                else_bb: after,
                else_args: vec![bounds[0], pivot],
            },
        );
        let inc = Inst::BinOp {
            dst: next,
            op: IrBinOp::Add,
            lhs: pivot,
            rhs: self.one,
        };
        emit(
            &mut func.blocks,
            &[],
            vec![inc],
            goto(after, vec![next, bounds[1]]),
        );
        std::array::from_fn(|_| fresh(&mut func.value_types, IrType::I64))
    }

    fn advance(&self, func: &IrFunc, names: &Values) -> Values {
        let (_, next) = jump(&func.blocks[self.finish]).unwrap();
        func.blocks[self.header]
            .params
            .iter()
            .zip(next)
            .map(|(&(v, _), &n)| (v, resolve(names, n)))
            .collect()
    }

    fn apply(&self, func: &mut IrFunc, cfg: &ControlFlow) {
        let (index, limit) = comparison(&func.blocks[self.header]).unwrap();
        let (lo, hi) = comparison(&func.blocks[self.walk]).unwrap();
        let pre = *cfg.preds[self.header]
            .iter()
            .find(|&&p| p != self.finish)
            .unwrap();
        let bound = batch_bound(func, pre, limit, LANES as i64);
        let (fallback, initial) = jump(&func.blocks[self.prefix]).unwrap();
        let (zero, len) = (initial[0], initial[1]);
        let base = func.blocks.len() as u32;
        let condition = fresh(&mut func.value_types, IrType::Bool);
        let mut setup = Vec::new();
        let mut names = Values::new();
        let mut generation = func.blocks[self.prefix].clone();
        generation
            .insts
            .retain(|i| i.defs().iter().any(|v| self.key_inputs.contains(v)));
        let mut keys = [self.key; LANES];
        for key in keys.iter_mut().skip(1) {
            names = self.advance(func, &names);
            setup.extend(copy_insts(&mut func.value_types, &generation, &mut names));
            *key = resolve(&names, self.key);
        }
        let prefix = func.blocks[self.prefix].clone();
        func.blocks[self.prefix].term = Terminator::Branch {
            cond: condition,
            then_bb: BlockId(base),
            then_args: vec![],
            else_bb: BlockId(fallback as u32),
            else_args: vec![zero, len],
        };
        func.blocks[self.prefix]
            .insts
            .push(less(condition, index, bound));
        let head = BlockId(base + 1);
        let mut args = vec![len];
        args.extend([zero, len].repeat(LANES));
        emit(&mut func.blocks, &[], setup, goto(head, args));
        let remaining = fresh(&mut func.value_types, IrType::I64);
        let mut params = vec![remaining];
        let ranges: [[_; 2]; LANES] = std::array::from_fn(|_| {
            std::array::from_fn(|_| fresh(&mut func.value_types, IrType::I64))
        });
        params.extend(ranges.iter().flatten());
        let more = fresh(&mut func.value_types, IrType::Bool);
        let cleanup = BlockId(base + 3 + 2 * LANES as u32);
        emit(
            &mut func.blocks,
            &params,
            vec![less(more, zero, remaining)],
            br(more, BlockId(base + 2), cleanup),
        );
        let mut edge = Vec::new();
        let reduced = fresh(&mut func.value_types, IrType::I64);
        let half = fresh(&mut func.value_types, IrType::I64);
        let mut next = vec![half];
        for (range, key) in ranges.into_iter().zip(keys) {
            let updated = self.probe(func, range, key, &edge);
            next.extend(updated);
            edge = updated.to_vec();
        }
        emit(
            &mut func.blocks,
            &edge,
            vec![
                Inst::BinOp {
                    dst: reduced,
                    op: IrBinOp::Sub,
                    lhs: remaining,
                    rhs: self.one,
                },
                Inst::BinOp {
                    dst: half,
                    op: IrBinOp::Shr,
                    lhs: reduced,
                    rhs: self.one,
                },
            ],
            goto(head, next),
        );
        let mut results = Vec::new();
        edge.clear();
        for (range, key) in ranges.into_iter().zip(keys) {
            let i = func.blocks.len() as u32;
            let extra = fresh(&mut func.value_types, IrType::Bool);
            emit(
                &mut func.blocks,
                &edge,
                vec![less(extra, range[0], range[1])],
                Terminator::Branch {
                    cond: extra,
                    then_bb: BlockId(i + 1),
                    then_args: vec![],
                    else_bb: BlockId(i + 3),
                    else_args: range.to_vec(),
                },
            );
            let result = self.probe(func, range, key, &[]);
            results.push(result);
            edge = result.to_vec();
        }
        let mut reduce = Vec::new();
        let mut names = Values::new();
        for (i, [l, h]) in results.into_iter().enumerate() {
            if i > 0 {
                names = self.advance(func, &names);
                reduce.extend(copy_insts(&mut func.value_types, &prefix, &mut names));
            }
            names.extend([(lo, l), (hi, h)]);
            reduce.extend(copy_insts(
                &mut func.value_types,
                &func.blocks[self.finish],
                &mut names,
            ));
        }
        let (_, next) = jump(&func.blocks[self.finish]).unwrap();
        let args = next.iter().map(|&v| resolve(&names, v)).collect();
        emit(
            &mut func.blocks,
            &edge,
            reduce,
            goto(BlockId(self.header as u32), args),
        );
    }
}
pub(in crate::opt) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    let mut constants = None;
    for &header in &cfg.rpo {
        if header == 0
            || cfg.preds[header].len() != 2
            || !(2..=4).contains(&func.blocks[header].params.len())
        {
            continue;
        }
        if let Some(plan) = analyze(
            func,
            cfg,
            header,
            constants.get_or_insert_with(|| collect_consts(func)),
        ) {
            plan.apply(func, cfg);
            return true;
        }
    }
    false
}
