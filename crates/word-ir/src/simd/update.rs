use super::*;

#[derive(Clone, Copy)]
pub enum Bias {
    Zero,
    Value(ValueId),
    Product(ValueId, ValueId),
}

#[derive(Clone, Copy)]
pub struct Address {
    pub base: ValueId,
    pub indirect: bool,
    pub bias: Bias,
}

#[derive(Clone, Copy)]
pub struct Update {
    pub index: ValueId,
    pub limit: ValueId,
    pub source: Address,
    pub output: Address,
    pub transform: Option<(IrBinOp, ValueId, bool)>,
    pub combine: IrBinOp,
}

struct Expression<'a> {
    analysis: &'a Analysis<'a>,
    ops: &'a [Inst],
    index: ValueId,
    cond: ValueId,
    used: u32,
}

impl Expression<'_> {
    fn definition(&mut self, v: ValueId) -> Option<&Inst> {
        let i = self.ops.iter().position(|inst| {
            matches!(inst,
            Inst::BinOp { dst, .. } | Inst::Load { dst, .. } if *dst == v)
        })?;
        self.used |= 1 << i;
        Some(&self.ops[i])
    }

    fn invariant(&self, v: ValueId) -> bool {
        v != self.index && v != self.cond && !self.ops.iter().any(|inst| inst.defs().contains(&v))
    }

    fn address(&mut self, value: ValueId) -> Option<(ValueId, Address)> {
        let Inst::Load {
            addr,
            offset: 0,
            width: MemWidth::F64,
            ..
        } = *self.definition(value)?
        else {
            return None;
        };
        let (_, Add | WrappingAdd, base, bytes) = binary(self.definition(addr)?)? else {
            return None;
        };
        let (_, op, lhs, rhs) = binary(self.definition(bytes)?)?;
        let a = self.analysis;
        if a.ty(value) != IrType::F64
            || a.ty(addr) != IrType::Ptr
            || a.ty(bytes) != IrType::I64
            || !matches!(a.ty(base), IrType::I64 | IrType::Ptr)
        {
            return None;
        }
        let position = match (op, a.constant(rhs)) {
            (Mul | WrappingMul, Some(8)) | (Shl, Some(3)) => lhs,
            _ => return None,
        };
        let bias = if position == self.index {
            Bias::Zero
        } else {
            let (_, Add | WrappingAdd, x, y) = binary(self.definition(position)?)? else {
                return None;
            };
            let v = other(x, y, self.index)?;
            if a.ty(position) != IrType::I64 || a.ty(v) != IrType::I64 {
                return None;
            }
            if self.invariant(v) {
                Bias::Value(v)
            } else {
                let (_, Mul | WrappingMul, x, y) = binary(self.definition(v)?)? else {
                    return None;
                };
                if !self.invariant(x)
                    || !self.invariant(y)
                    || a.ty(x) != IrType::I64
                    || a.ty(y) != IrType::I64
                {
                    return None;
                }
                Bias::Product(x, y)
            }
        };
        let indirect = !self.invariant(base);
        let base = if indirect {
            let Inst::Load {
                addr,
                offset: 0,
                width: MemWidth::I64,
                ..
            } = *self.definition(base)?
            else {
                return None;
            };
            if !self.invariant(addr) {
                return None;
            }
            addr
        } else {
            base
        };
        Some((
            addr,
            Address {
                base,
                indirect,
                bias,
            },
        ))
    }
}

impl Analysis<'_> {
    pub(super) fn update(
        &self,
        head: &BasicBlock,
        body: &BasicBlock,
        index: ValueId,
        limit: ValueId,
        cond: ValueId,
    ) -> Option<Update> {
        let [ops @ .., Inst::Store {
            addr,
            val,
            offset: 0,
            width: MemWidth::F64,
        }, step] = body.insts.as_slice()
        else {
            return None;
        };
        let Terminator::Jump { target, args } = &body.term else {
            return None;
        };
        if *target != head.id || args != &[self.step(step, index)?] {
            return None;
        }
        let mut expr = Expression {
            analysis: self,
            ops,
            index,
            cond,
            used: 0,
        };
        let (_, combine @ (FAdd | FSub | FMul | FDiv), old, rhs) = binary(expr.definition(*val)?)?
        else {
            return None;
        };
        let (loaded, output) = expr.address(old)?;
        if loaded != *addr || self.ty(*val) != IrType::F64 {
            return None;
        }
        let (input, transform) = match binary(expr.definition(rhs)?) {
            Some((_, op @ (FAdd | FSub | FMul | FDiv), x, y)) => {
                let left = expr.invariant(x);
                let (key, input) = if left { (x, y) } else { (y, x) };
                if !expr.invariant(key)
                    || self.ty(key) != IrType::F64
                    || self.ty(rhs) != IrType::F64
                {
                    return None;
                }
                (input, Some((op, key, left)))
            }
            None => (rhs, None),
            _ => return None,
        };
        let (_, source) = expr.address(input)?;
        (expr.used == (1 << ops.len()) - 1).then_some(Update {
            index,
            limit,
            source,
            output,
            transform,
            combine,
        })
    }
}
