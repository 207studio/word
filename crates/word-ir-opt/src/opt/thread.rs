use word_ir::cfg::ControlFlow;
use word_ir::{BasicBlock, BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator, ValueId};

use super::{collect_consts, fold_binop, for_edges, prune_unreachable_blocks, strength};

struct Split {
    arms: [BlockId; 2],
    destinations: Vec<usize>,
    fields: Vec<Option<usize>>,
}

fn plan(func: &IrFunc, cfg: &ControlFlow, join: usize) -> Option<Split> {
    use IrBinOp::*;
    let block = &func.blocks[join];
    let [Inst::BinOp { dst, op, lhs, rhs }] = block.insts.as_slice() else {
        return None;
    };
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        ..
    } = block.term
    else {
        return None;
    };
    let arms = [else_bb, then_bb];
    if *dst != cond
        || then_bb == else_bb
        || !matches!(op, Eq | Ne | Lt | Ge | Le | Gt)
        || func.value_types[lhs.0 as usize] != IrType::I64
        || arms.iter().any(|&id| {
            let b = id.0 as usize;
            b == 0 || cfg.preds[b] != [join] || !func.blocks[b].params.is_empty()
        })
    {
        return None;
    }
    let index = block.params.iter().position(|p| p.0 == *lhs)?;
    let constants = collect_consts(func);
    let limit = *constants.get(rhs)?;
    let mut bounds = None;
    let mut destinations = Vec::new();
    for &pred in &cfg.preds[join] {
        let Terminator::Jump { args, .. } = &func.blocks[pred].term else {
            return None;
        };
        if cfg.dominates(join, pred) {
            return None;
        }
        let value = args[index];
        let taken = if let Some(&n) = constants.get(&value) {
            fold_binop(*op, n, limit)?
        } else {
            let max = bounds.get_or_insert_with(|| strength::maxima(func, cfg))[value.0 as usize];
            let max = i64::try_from(max).ok()?;
            if matches!(op, Eq | Ne) && (0..=max).contains(&limit) && max != 0 {
                return None;
            }
            let low = fold_binop(*op, 0, limit)?;
            if low != fold_binop(*op, max, limit)? {
                return None;
            }
            low
        };
        destinations.push(taken as usize);
    }
    let mut fields = vec![None; block.params.len()];
    for (b, user) in func.blocks.iter().enumerate() {
        if b == join {
            continue;
        }
        for v in user
            .insts
            .iter()
            .flat_map(Inst::uses)
            .chain(user.term.uses())
        {
            if v == cond {
                return None;
            }
            if let Some(i) = block.params.iter().position(|p| p.0 == v) {
                let arm = arms.iter().position(|a| cfg.dominates(a.0 as usize, b))?;
                if fields[i].replace(arm).is_some_and(|prev| prev != arm) {
                    return None;
                }
            }
        }
    }
    Some(Split {
        arms,
        destinations,
        fields,
    })
}

fn comparison(b: &BasicBlock) -> Option<(ValueId, ValueId, ValueId, BlockId, BlockId)> {
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        then_args,
        else_args,
    } = &b.term
    else {
        return None;
    };
    let Inst::BinOp { dst, op, lhs, rhs } = *b.insts.last()? else {
        return None;
    };
    if dst != *cond || !then_args.is_empty() || !else_args.is_empty() {
        return None;
    }
    let (a, b) = match op {
        IrBinOp::Lt => (lhs, rhs),
        IrBinOp::Gt => (rhs, lhs),
        _ => return None,
    };
    Some((dst, a, b, *then_bb, *else_bb))
}

fn three_way(func: &mut IrFunc, cfg: &ControlFlow, root: usize) -> Option<()> {
    let (first, a, b, low, next) = comparison(&func.blocks[root])?;
    let middle = &func.blocks[next.0 as usize];
    let (other, x, y, high, equal) = comparison(middle)?;
    if (x, y) != (b, a)
        || middle.insts.len() != 1
        || cfg.preds[next.0 as usize] != [root]
        || func.value_types[a.0 as usize] != func.value_types[b.0 as usize]
        || func.value_types[first.0 as usize] != IrType::Bool
        || func.value_types[other.0 as usize] != IrType::Bool
    {
        return None;
    }
    let arm = |id: BlockId, pred: usize| {
        let block = &func.blocks[id.0 as usize];
        let Terminator::Jump { target, args } = &block.term else {
            return None;
        };
        let [v] = args.as_slice() else { return None };
        (cfg.preds[id.0 as usize] == [pred]
            && block
                .insts
                .iter()
                .all(|i| matches!(i, Inst::ConstInt { .. }))
            && func.value_types[v.0 as usize] == IrType::I64)
            .then_some((*target, *v))
    };
    let (join, l) = arm(low, root)?;
    let (j, h) = arm(high, next.0 as usize)?;
    let (k, e) = arm(equal, next.0 as usize)?;
    if join != j || join != k || !cfg.dominates(root, join.0 as usize) || join.0 as usize == root {
        return None;
    }
    let constants = collect_consts(func);
    let center = *constants.get(&e)?;
    let steps = (
        constants.get(&l)?.checked_sub(center)?,
        constants.get(&h)?.checked_sub(center)?,
    );
    let mut new_value = |ty| {
        let id = ValueId(func.value_types.len() as u32);
        func.value_types.push(ty);
        id
    };
    let second = match steps {
        (-1, 1) | (1, -1) => new_value(IrType::Bool),
        _ => return None,
    };
    let [u, v, delta, base, result] = std::array::from_fn(|_| new_value(IrType::I64));
    let (lhs, rhs) = if steps.0 < 0 { (v, u) } else { (u, v) };
    let block = &mut func.blocks[root];
    block.insts.extend([
        Inst::BinOp {
            dst: second,
            op: IrBinOp::Lt,
            lhs: b,
            rhs: a,
        },
        Inst::Cast {
            dst: u,
            val: first,
            from: IrType::Bool,
            to: IrType::I64,
        },
        Inst::Cast {
            dst: v,
            val: second,
            from: IrType::Bool,
            to: IrType::I64,
        },
        Inst::BinOp {
            dst: delta,
            op: IrBinOp::Sub,
            lhs,
            rhs,
        },
        Inst::ConstInt {
            dst: base,
            val: center,
            ty: IrType::I64,
        },
        Inst::BinOp {
            dst: result,
            op: IrBinOp::Add,
            lhs: base,
            rhs: delta,
        },
    ]);
    block.term = Terminator::Jump {
        target: join,
        args: vec![result],
    };
    prune_unreachable_blocks(func);
    Some(())
}

fn short_circuit(func: &mut IrFunc, cfg: &ControlFlow, join: usize) -> bool {
    let block = &func.blocks[join];
    let (
        [(param, IrType::Bool)],
        [],
        Terminator::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        },
    ) = (block.params.as_slice(), block.insts.as_slice(), &block.term)
    else {
        return false;
    };
    if param != cond
        || [*then_bb, *else_bb].contains(&block.id)
        || func.use_counts()[cond.0 as usize] != 1
    {
        return false;
    }
    let arms = [(*else_bb, else_args.clone()), (*then_bb, then_args.clone())];
    let constants = collect_consts(func);
    let mut changed = false;
    for &pred in &cfg.preds[join] {
        for_edges(&mut func.blocks[pred].term, |target, args| {
            if target.0 as usize == join {
                if let [value] = args.as_slice() {
                    if let Some(&known) = constants.get(value) {
                        let (dest, values) = &arms[usize::from(known != 0)];
                        *target = *dest;
                        args.clone_from(values);
                        changed = true;
                    }
                }
            }
        });
    }
    changed
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    if cfg
        .rpo
        .iter()
        .any(|&root| three_way(func, cfg, root).is_some())
    {
        return true;
    }
    for &join in cfg.rpo.iter().skip(1) {
        if cfg.preds[join].len() < 2 || func.blocks[join].params.is_empty() {
            continue;
        }
        if short_circuit(func, cfg, join) {
            return true;
        }
        let Some(Split {
            arms,
            destinations,
            fields,
        }) = plan(func, cfg, join)
        else {
            continue;
        };
        let params = std::mem::take(&mut func.blocks[join].params);
        for (param, &arm) in params.into_iter().zip(&fields) {
            if let Some(i) = arm {
                func.blocks[arms[i].0 as usize].params.push(param);
            }
        }
        for (&pred, arm) in cfg.preds[join].iter().zip(destinations) {
            let Terminator::Jump { target, args } = &mut func.blocks[pred].term else {
                unreachable!()
            };
            *target = arms[arm];
            let mut keep = fields.iter();
            args.retain(|_| keep.next() == Some(&Some(arm)));
        }
        return prune_unreachable_blocks(func);
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::testkit::*;
    use word_ir::{IrBinOp::*, IrModule, IrType::Bool, Terminator};

    fn dispatch() -> IrModule {
        empty_module(vec![func(
            &[WORD],
            WORD,
            &[],
            vec![
                block(
                    0,
                    vec![constant(1, 0), constant(2, -1), bin(3, Lt, 0, 1)],
                    branch(3, 1, &[], 2, &[]),
                ),
                block(
                    1,
                    vec![constant(4, 255), bin(5, BitAnd, 0, 4)],
                    jump(3, &[5, 0]),
                ),
                block(2, vec![], jump(3, &[2, 1])),
                param_block(
                    3,
                    &[(6, WORD), (7, WORD)],
                    vec![bin(8, Lt, 6, 1)],
                    branch(8, 4, &[], 5, &[]),
                ),
                block(4, vec![], ret(2)),
                block(5, vec![bin(9, WrappingAdd, 6, 7)], ret(9)),
            ],
            vec![WORD, WORD, WORD, Bool, WORD, WORD, WORD, WORD, Bool, WORD],
        )])
    }

    fn branches(m: &IrModule) -> usize {
        m.functions[0]
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Terminator::Branch { .. }))
            .count()
    }

    fn ordering(mid: i64) -> IrModule {
        empty_module(vec![func(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                block(0, vec![bin(2, Lt, 0, 1)], branch(2, 1, &[], 2, &[])),
                block(1, vec![constant(3, mid - 1)], jump(5, &[3])),
                block(2, vec![bin(4, Gt, 0, 1)], branch(4, 3, &[], 4, &[])),
                block(3, vec![constant(5, mid + 1)], jump(5, &[5])),
                block(4, vec![constant(6, mid)], jump(5, &[6])),
                param_block(5, &[(7, WORD)], vec![], ret(7)),
            ],
            vec![WORD, WORD, Bool, WORD, Bool, WORD, WORD, WORD],
        )])
    }

    #[test]
    fn comparing_ordered_outcomes_keeps_the_original_comparison() {
        let args = binary_args(&EDGES, &EDGES);
        for ty in [WORD, word_ir::IrType::U64, word_ir::IrType::Usize] {
            for (op, value, remaining) in [
                (Eq, 12, 1),
                (Eq, 13, 1),
                (Ne, 13, 1),
                (Lt, 14, 1),
                (Le, 13, 1),
                (Gt, 12, 1),
                (Ge, 14, 1),
                (Lt, 12, 0),
                (Le, 14, 0),
            ] {
                let mut m = ordering(13);
                let f = &mut m.functions[0];
                for param in &mut f.params {
                    let word_ir::IrParam::Scalar { ty: param_ty, .. } = param else {
                        unreachable!()
                    };
                    *param_ty = ty;
                }
                f.value_types[..2].fill(ty);
                f.value_types.extend([WORD, Bool, WORD]);
                f.blocks[5].insts = vec![
                    constant(8, value),
                    bin(9, op, 7, 8),
                    cast(10, 9, Bool, WORD),
                ];
                f.blocks[5].term = ret(10);
                let reduced = check(&m, &args);
                assert_eq!(binops(&reduced).len(), remaining, "{ty:?} {op:?} {value}");
                m.functions[0].blocks[5].insts[1] = bin(9, op, 8, 7);
                let reversed = check(&m, &args);
                assert!(binops(&reversed).len() <= 1, "{ty:?} {value} {op:?}");
            }
        }
    }

    #[test]
    fn ordered_outcomes_need_no_branches() {
        let args = binary_args(&EDGES, &EDGES);
        for mid in [i64::MIN + 1, 0, 1, i64::MAX - 1] {
            let mut m = ordering(mid);
            assert_eq!(branches(&check(&m, &args)), 0);
            m.functions[0].blocks[1].insts[0] = constant(3, mid + 1);
            m.functions[0].blocks[3].insts[0] = constant(5, mid - 1);
            assert_eq!(branches(&check(&m, &args)), 0);
        }
    }

    #[test]
    fn ordered_outcomes_require_exclusive_conditions_and_unit_steps() {
        let args = binary_args(&EDGES, &EDGES);
        let mut m = ordering(1);
        m.functions[0].value_types[2] = WORD;
        check(&m, &args);
        let mut m = ordering(1);
        m.functions[0].blocks[2].insts[0] = bin(4, Gt, 1, 0);
        check(&m, &args);
        let mut m = ordering(1);
        m.functions[0].blocks[1].insts[0] = constant(3, 5);
        check(&m, &args);
        let mut m = ordering(1);
        m.functions[0].blocks[3].insts[0] = bin(5, Div, 0, 1);
        check(&m, &args);
    }

    #[test]
    fn short_circuit_edges_skip_only_a_single_use_boolean_join() {
        let mut m = empty_module(vec![func(
            &[WORD],
            WORD,
            &[],
            vec![
                block(
                    0,
                    vec![constant(1, 0), typed_const(2, 1, Bool), bin(3, Lt, 0, 1)],
                    branch(3, 2, &[2], 1, &[]),
                ),
                block(1, vec![bin(4, Eq, 0, 1)], jump(2, &[4])),
                param_block(2, &[(5, Bool)], vec![], branch(5, 3, &[], 4, &[])),
                block(3, vec![], ret(0)),
                block(4, vec![], ret(1)),
            ],
            vec![WORD, WORD, Bool, Bool, Bool, Bool],
        )]);
        let opt = check(&m, &unary_args(&EDGES));
        assert_eq!(opt.functions[0].blocks.len(), 4);
        assert_eq!(run(&opt, &[-9]), scalar(-9));
        m.functions[0].blocks[3].term = branch(5, 4, &[], 5, &[]);
        m.functions[0].blocks.push(block(5, vec![], ret(0)));
        assert_eq!(run(&check(&m, &unary_args(&EDGES)), &[-9]), scalar(0));
    }

    #[test]
    fn routes_known_edges_and_preserves_the_selected_payload() {
        let opt = check(&dispatch(), &unary_args(&EDGES));
        assert_eq!(branches(&opt), 1);
        assert_eq!(run(&opt, &[-2]), scalar(252));
    }

    #[test]
    fn leaves_unknown_comparisons_and_shared_payloads_intact() {
        let mut m = dispatch();
        m.functions[0].blocks[3].insts[0] = bin(8, Eq, 6, 1);
        assert_eq!(branches(&check(&m, &unary_args(&EDGES))), 2);
        let mut m = dispatch();
        m.functions[0].blocks[4].term = ret(7);
        assert_eq!(branches(&check(&m, &unary_args(&EDGES))), 2);
    }

    #[test]
    fn a_test_with_a_trapping_instruction_is_not_bypassed() {
        let mut m = dispatch();
        let f = &mut m.functions[0];
        f.value_types.push(WORD);
        f.blocks[3].insts.insert(0, bin(10, Div, 2, 0));
        let opt = check(&m, &unary_args(&EDGES));
        assert!(run(&opt, &[0]).is_err());
        assert_eq!(branches(&opt), 2);
    }
}
