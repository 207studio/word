use std::collections::BTreeMap;
use word_ir::{Inst, IrBinOp, IrFunc, IrType, ValueId};
use IrBinOp::{WrappingAdd, WrappingMul, WrappingSub};

#[derive(Clone, Default)]
struct Linear {
    terms: BTreeMap<ValueId, i64>,
    bias: i64,
    depth: usize,
    private_ops: usize,
}

impl Linear {
    fn input(v: ValueId, constants: &BTreeMap<ValueId, i64>) -> Self {
        if let Some(&bias) = constants.get(&v) {
            Self {
                bias,
                ..Self::default()
            }
        } else {
            Self {
                terms: BTreeMap::from([(v, 1)]),
                ..Self::default()
            }
        }
    }

    fn combine(mut self, op: IrBinOp, mut rhs: Self) -> Option<Self> {
        let latency = if op == WrappingMul { 3 } else { 1 };
        let depth = self.depth.max(rhs.depth) + latency;
        let private_ops = self.private_ops + rhs.private_ops + 1;
        match op {
            WrappingAdd | WrappingSub => {
                let sign = if op == WrappingSub { -1 } else { 1 };
                for (v, coefficient) in rhs.terms {
                    let target = self.terms.entry(v).or_default();
                    *target = target.wrapping_add(coefficient.wrapping_mul(sign));
                }
                self.bias = self.bias.wrapping_add(rhs.bias.wrapping_mul(sign));
            }
            WrappingMul => {
                if self.terms.is_empty() {
                    std::mem::swap(&mut self, &mut rhs);
                }
                if !rhs.terms.is_empty() {
                    return None;
                }
                self.bias = self.bias.wrapping_mul(rhs.bias);
                for coefficient in self.terms.values_mut() {
                    *coefficient = coefficient.wrapping_mul(rhs.bias);
                }
            }
            _ => return None,
        }
        self.terms.retain(|_, n| *n != 0);
        self.depth = depth;
        self.private_ops = private_ops;
        (self.terms.len() <= 4).then_some(self)
    }

    fn profitable(&self) -> bool {
        let mut ops = usize::from(self.bias != 0 && !self.terms.is_empty());
        let mut depth = 0;
        for (index, &factor) in self.terms.values().enumerate() {
            let scaled = usize::from(factor != 1);
            let add = usize::from(index != 0);
            ops += scaled + add;
            depth = depth.max(3 * scaled) + add;
        }
        depth += usize::from(self.bias != 0);
        ops <= self.private_ops && depth < self.depth
    }

    fn emit(&self, types: &mut Vec<IrType>, out: &mut Vec<Inst>, dst: ValueId) {
        let ty = types[dst.0 as usize];
        let mut fresh = || {
            let v = ValueId(types.len() as u32);
            types.push(ty);
            v
        };
        let mut sum = None;
        for (i, (&input, &factor)) in self.terms.iter().enumerate() {
            let last = i + 1 == self.terms.len() && self.bias == 0;
            let term = if factor == 1 {
                input
            } else {
                let k = fresh();
                out.push(Inst::ConstInt {
                    dst: k,
                    val: factor,
                    ty,
                });
                let product = if last && i == 0 { dst } else { fresh() };
                out.push(Inst::BinOp {
                    dst: product,
                    op: WrappingMul,
                    lhs: input,
                    rhs: k,
                });
                product
            };
            sum = Some(if let Some(lhs) = sum {
                let next = if last { dst } else { fresh() };
                out.push(Inst::BinOp {
                    dst: next,
                    op: WrappingAdd,
                    lhs,
                    rhs: term,
                });
                next
            } else {
                term
            });
        }
        match sum {
            None => out.push(Inst::ConstInt {
                dst,
                val: self.bias,
                ty,
            }),
            Some(lhs) if lhs != dst => {
                let rhs = fresh();
                out.push(Inst::ConstInt {
                    dst: rhs,
                    val: self.bias,
                    ty,
                });
                out.push(Inst::BinOp {
                    dst,
                    op: WrappingAdd,
                    lhs,
                    rhs,
                });
            }
            Some(_) => {}
        }
    }
}

pub(super) fn run(func: &mut IrFunc) -> bool {
    if !func.blocks.iter().any(|b| {
        b.insts
            .iter()
            .filter(|i| {
                matches!(
                    i,
                    Inst::BinOp {
                        op: WrappingAdd | WrappingSub | WrappingMul,
                        ..
                    }
                )
            })
            .nth(1)
            .is_some()
    }) {
        return false;
    }
    let constants = super::collect_consts(func);
    let uses = func.use_counts();
    let mut changed = false;
    for block in &mut func.blocks {
        let mut forms: BTreeMap<ValueId, Linear> = BTreeMap::new();
        let mut rewrites = BTreeMap::new();
        for inst in &block.insts {
            let Inst::BinOp {
                dst,
                op: op @ (WrappingAdd | WrappingSub | WrappingMul),
                lhs,
                rhs,
            } = *inst
            else {
                continue;
            };
            let ty = func.value_types[dst.0 as usize];
            if !matches!(ty, IrType::I64 | IrType::U64 | IrType::Usize)
                || func.value_types[lhs.0 as usize] != ty
                || func.value_types[rhs.0 as usize] != ty
            {
                continue;
            }
            let form = |v| {
                forms
                    .get(&v)
                    .cloned()
                    .unwrap_or_else(|| Linear::input(v, &constants))
            };
            let Some(mut result) = form(lhs).combine(op, form(rhs)) else {
                continue;
            };
            if result.profitable() {
                rewrites.insert(dst, result.clone());
            }
            if uses[dst.0 as usize] != 1 {
                result.private_ops = 0;
            }
            forms.insert(dst, result);
        }
        if rewrites.is_empty() {
            continue;
        }
        changed = true;
        let mut out = Vec::with_capacity(block.insts.len());
        for inst in std::mem::take(&mut block.insts) {
            if let Inst::BinOp { dst, .. } = inst {
                if let Some(form) = rewrites.get(&dst) {
                    form.emit(&mut func.value_types, &mut out, dst);
                    continue;
                }
            }
            out.push(inst);
        }
        block.insts = out;
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    #[test]
    fn cancels_independent_wrapping_terms_at_both_integer_limits() {
        let m = single(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                constant(2, 17),
                constant(3, 23),
                constant(4, 6),
                bin(5, WrappingMul, 0, 2),
                bin(6, WrappingAdd, 5, 1),
                bin(7, WrappingMul, 0, 3),
                bin(8, WrappingSub, 6, 7),
                bin(9, WrappingMul, 4, 0),
                bin(10, WrappingAdd, 9, 8),
            ],
            10,
            vec![WORD; 11],
        );
        let optimized = check(&m, &binary_args(&EDGES, &EDGES));
        assert_eq!(returned(&optimized), ValueId(1));
        assert!(binops(&optimized).is_empty());
    }

    #[test]
    fn preserves_checked_overflow_and_non_linear_products() {
        let m = single(
            &[WORD, WORD],
            WORD,
            &[],
            vec![
                constant(2, 3),
                bin(3, IrBinOp::Add, 0, 2),
                bin(4, WrappingMul, 3, 1),
                bin(5, WrappingAdd, 4, 2),
                bin(6, WrappingSub, 5, 2),
            ],
            6,
            vec![WORD; 7],
        );
        let optimized = check(&m, &binary_args(&EDGES, &EDGES));
        assert_eq!(binops(&optimized), [IrBinOp::Add, WrappingMul]);
    }
}
