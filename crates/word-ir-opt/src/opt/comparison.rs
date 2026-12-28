use super::{collect_consts, fold_binop};
use std::collections::BTreeMap;
use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrBinOp, IrFunc, IrType, ValueId};

#[derive(Clone, Copy)]
struct Outcomes {
    args: (ValueId, ValueId),
    values: [i64; 3],
}

impl Outcomes {
    fn compare(op: IrBinOp, lhs: ValueId, rhs: ValueId) -> Option<Self> {
        let (args, less, greater) = if lhs <= rhs {
            ((lhs, rhs), 0, 2)
        } else {
            ((rhs, lhs), 2, 0)
        };
        let [a, b, c] = [less, 1, greater].map(|x| fold_binop(op, x, 1));
        Some(Self {
            args,
            values: [a?, b?, c?],
        })
    }

    fn combine(
        op: IrBinOp,
        lhs: ValueId,
        rhs: ValueId,
        known: &[Option<Self>],
        constants: &BTreeMap<ValueId, i64>,
    ) -> Option<Self> {
        let a = known[lhs.0 as usize];
        let b = known[rhs.0 as usize];
        let args = a.or(b)?.args;
        let operand = |value: Option<Self>, id| match value {
            Some(v) => (v.args == args).then_some(v.values),
            None => Some([*constants.get(&id)?; 3]),
        };
        let x = operand(a, lhs)?;
        let y = operand(b, rhs)?;
        let mut values = [0; 3];
        for i in 0..3 {
            values[i] = fold_binop(op, x[i], y[i])?;
        }
        Some(Self { args, values })
    }

    fn predicate(self, dst: ValueId) -> Inst {
        use IrBinOp::*;
        let op = match self.values {
            [1, 0, 0] => Lt,
            [1, 1, 0] => Le,
            [0, 1, 0] => Eq,
            [1, 0, 1] => Ne,
            [0, 1, 1] => Ge,
            [0, 0, 1] => Gt,
            [val, _, _] => {
                return Inst::ConstInt {
                    dst,
                    val,
                    ty: IrType::Bool,
                }
            }
        };
        let (lhs, rhs) = self.args;
        Inst::BinOp { dst, op, lhs, rhs }
    }
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow) -> bool {
    use IrBinOp::*;
    use IrType::{Bool, I64};
    if !func.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        matches!(
            i,
            Inst::Cast {
                from: Bool,
                to: I64,
                ..
            }
        )
    }) {
        return false;
    }
    let constants = collect_consts(func);
    let mut known = vec![None; func.value_types.len()];
    let ty = |v: ValueId| func.value_types[v.0 as usize];
    let mut changed = false;
    for &b in &cfg.rpo {
        for inst in &mut func.blocks[b].insts {
            match *inst {
                Inst::Cast {
                    dst,
                    val,
                    from: Bool,
                    to: I64,
                } => {
                    known[dst.0 as usize] = known[val.0 as usize];
                }
                Inst::BinOp { dst, op, lhs, rhs } if ty(lhs) == ty(rhs) => {
                    let compare = matches!(op, Eq | Ne | Lt | Le | Ge | Gt) && ty(dst) == Bool;
                    let mut value = None;
                    if ty(lhs) == I64 && (compare || ty(dst) == I64) {
                        value = Outcomes::combine(op, lhs, rhs, &known, &constants);
                        if let Some(result) = value {
                            let wrapping = match op {
                                Add => Some(WrappingAdd),
                                Sub => Some(WrappingSub),
                                Mul => Some(WrappingMul),
                                _ => None,
                            };
                            if compare {
                                *inst = result.predicate(dst);
                                changed = true;
                            } else if let Some(op) = wrapping {
                                *inst = Inst::BinOp { dst, op, lhs, rhs };
                                changed = true;
                            }
                        }
                    }
                    if value.is_none()
                        && compare
                        && !matches!(
                            ty(lhs),
                            IrType::F32 | IrType::F64 | IrType::Ptr | IrType::Unit
                        )
                    {
                        value = Outcomes::compare(op, lhs, rhs);
                    }
                    known[dst.0 as usize] = value;
                }
                _ => {}
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use crate::testkit::*;
    use word_ir::{IrBinOp::*, IrType::Bool};

    #[test]
    fn distinct_relations_and_possible_overflow_remain_observable() {
        let args = binary_args(&EDGES, &EDGES);
        let different = single(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                constant(2, 0),
                bin(3, Lt, 0, 1),
                bin(4, Lt, 1, 2),
                cast(5, 3, Bool, WORD),
                cast(6, 4, Bool, WORD),
                bin(7, Sub, 5, 6),
                bin(8, Eq, 7, 2),
                cast(9, 8, Bool, WORD),
            ],
            9,
            vec![WORD, WORD, WORD, Bool, Bool, WORD, WORD, WORD, Bool, WORD],
        );
        check(&different, &args);
        let overflow = single(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                constant(2, i64::MAX),
                bin(3, Lt, 0, 1),
                cast(4, 3, Bool, WORD),
                bin(5, Add, 4, 2),
                bin(6, Eq, 5, 2),
                cast(7, 6, Bool, WORD),
            ],
            7,
            vec![WORD, WORD, WORD, Bool, WORD, WORD, Bool, WORD],
        );
        let optimized = check(&overflow, &args);
        assert!(binops(&optimized).contains(&Add));
        let mut division = overflow;
        division.functions[0].blocks[0].insts[0] = constant(2, 1);
        division.functions[0].blocks[0].insts[3] = bin(5, Div, 2, 4);
        let reduced = check(&division, &args);
        assert!(run(&reduced, &[1, 1]).is_err());
        assert_eq!(run(&reduced, &[0, 1]), scalar(1));
    }
}
