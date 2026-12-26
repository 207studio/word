use word_ir::cfg::ControlFlow;
use word_ir::{BlockId, Inst, IrBinOp, IrFunc, IrType, Terminator};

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
