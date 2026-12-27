use crate::{BasicBlock, Inst, IrBinOp, IrFunc, IrType, MemWidth, Terminator, ValueId};
use IrBinOp::*;

mod update;
pub use update::{Address, Bias, Update};

#[derive(Clone, Copy)]
pub enum Schedule {
    Stream(Plan),
    Update(Update),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Element {
    Byte,
    Int,
    Long,
    Double,
}

impl Element {
    pub fn shift(self) -> u32 {
        match self {
            Self::Byte => 0,
            Self::Int => 2,
            Self::Long | Self::Double => 3,
        }
    }

    pub fn lanes(self) -> u32 {
        16 >> self.shift()
    }

    fn from_width(width: MemWidth) -> Option<Self> {
        Some(match width {
            MemWidth::U8 => Self::Byte,
            MemWidth::I32 => Self::Int,
            MemWidth::I64 => Self::Long,
            MemWidth::F64 => Self::Double,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Predicate {
    pub op: IrBinOp,
    pub key: ValueId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduction {
    Sum,
    Count(Predicate),
    Filter(Predicate),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Reduce {
        acc: ValueId,
        kind: Reduction,
    },
    Map {
        output: ValueId,
        transform: Option<(IrBinOp, ValueId)>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    pub index: ValueId,
    pub limit: ValueId,
    pub source: ValueId,
    pub element: Element,
    pub kernel: Kernel,
    pub checked: bool,
}

struct Stream<'a> {
    source: ValueId,
    output: Option<ValueId>,
    element: Element,
    value: ValueId,
    ops: &'a [Inst],
}

struct Analysis<'a> {
    func: &'a IrFunc,
    constants: Vec<Option<i64>>,
}

fn binary(inst: &Inst) -> Option<(ValueId, IrBinOp, ValueId, ValueId)> {
    match *inst {
        Inst::BinOp { dst, op, lhs, rhs } => Some((dst, op, lhs, rhs)),
        _ => None,
    }
}

fn other(lhs: ValueId, rhs: ValueId, value: ValueId) -> Option<ValueId> {
    if lhs == value {
        Some(rhs)
    } else if rhs == value {
        Some(lhs)
    } else {
        None
    }
}

fn map_op(
    tail: &[Inst],
    element: Element,
    value: ValueId,
    invariant: impl Fn(ValueId) -> bool,
) -> Option<Option<(IrBinOp, ValueId)>> {
    let (Inst::Store { val, .. }, mut ops) = tail.split_last()? else {
        return None;
    };
    let mut result = *val;
    while let Some((cast, prefix)) = ops.split_last() {
        match *cast {
            Inst::Cast { dst, val, from, to }
                if dst == result
                    && !from.is_float()
                    && !to.is_float()
                    && to.bits() >= 8 << element.shift() =>
            {
                result = val
            }
            Inst::MaskU8 { dst, val } if dst == result && element == Element::Byte => result = val,
            _ => break,
        }
        ops = prefix;
    }
    let transform = match ops {
        [] if result == value => None,
        [op] => {
            let (dst, op, lhs, rhs) = binary(op)?;
            let key = if matches!(op, WrappingAdd | BitAnd | BitOr | BitXor) {
                other(lhs, rhs, value)?
            } else if lhs == value {
                rhs
            } else {
                return None;
            };
            if dst != result || !invariant(key) {
                return None;
            }
            match (element, op) {
                (Element::Double, FAdd | FSub | FMul | FDiv) => {}
                (Element::Double, _) => return None,
                (_, WrappingAdd | WrappingSub | BitAnd | BitOr | BitXor) => {}
                _ => return None,
            }
            Some((op, key))
        }
        _ => return None,
    };
    Some(transform)
}

impl Analysis<'_> {
    fn ty(&self, v: ValueId) -> IrType {
        self.func.value_types[v.0 as usize]
    }

    fn constant(&self, v: ValueId) -> Option<i64> {
        self.constants[v.0 as usize]
    }

    fn step(&self, inst: &Inst, index: ValueId) -> Option<ValueId> {
        let (dst, Add | WrappingAdd, lhs, rhs) = binary(inst)? else {
            return None;
        };
        (self.constant(other(lhs, rhs, index)?) == Some(1)).then_some(dst)
    }

    fn predicate(
        &self,
        cmp: &Inst,
        cond: ValueId,
        element: Element,
        value: ValueId,
        invariant: impl Fn(ValueId) -> bool,
    ) -> Option<Predicate> {
        let (dst, mut op, lhs, rhs) = binary(cmp)?;
        let key = other(lhs, rhs, value)?;
        if lhs != value {
            op = match op {
                Eq | Ne | FEq | FNe => op,
                Lt => Gt,
                Le => Ge,
                Gt => Lt,
                Ge => Le,
                FLt => FGt,
                FLe => FGe,
                FGt => FLt,
                FGe => FLe,
                _ => return None,
            }
        }
        if dst != cond || !invariant(key) || self.ty(lhs).is_unsigned64() {
            return None;
        }
        match (element, op) {
            (Element::Double, FEq | FNe | FLt | FLe | FGt | FGe) => {}
            (Element::Double, _) => return None,
            (_, Eq | Ne | Lt | Le | Gt | Ge) if !self.ty(value).is_unsigned64() => {}
            _ => return None,
        }
        let ty = self.ty(key);
        if !(match element {
            Element::Int => {
                ty == IrType::I32 || self.constant(key).is_some_and(|c| i32::try_from(c).is_ok())
            }
            Element::Byte => {
                ty == IrType::U8 || self.constant(key).is_some_and(|c| u8::try_from(c).is_ok())
            }
            Element::Long => ty == IrType::I64,
            Element::Double => ty == IrType::F64,
        }) {
            return None;
        }
        Some(Predicate { op, key })
    }

    fn stream<'a>(
        &self,
        body: &'a BasicBlock,
        index: ValueId,
        invariant: impl Fn(ValueId) -> bool,
    ) -> Option<Stream<'a>> {
        let width = body.insts.iter().find_map(|i| match i {
            Inst::Load { width, .. } => Some(*width),
            _ => None,
        })?;
        let element = Element::from_width(width)?;
        let mut rest = body.insts.as_slice();
        let offset = if element == Element::Byte {
            index
        } else {
            let (mul, tail) = rest.split_first()?;
            let (dst, op, lhs, rhs) = binary(mul)?;
            match op {
                Mul | WrappingMul
                    if self.constant(other(lhs, rhs, index)?) == Some(width.bytes() as i64) => {}
                Shl if lhs == index && self.constant(rhs) == Some(i64::from(element.shift())) => {}
                _ => return None,
            }
            rest = tail;
            dst
        };
        let mut addresses = Vec::with_capacity(2);
        while let Some(Inst::BinOp {
            dst,
            op: Add | WrappingAdd,
            lhs,
            rhs,
        }) = rest.first()
        {
            let base = other(*lhs, *rhs, offset)?;
            if !invariant(base) || self.ty(*dst) != IrType::Ptr || addresses.len() == 2 {
                return None;
            }
            addresses.push((*dst, base));
            rest = &rest[1..];
        }
        let [Inst::Load {
            dst,
            addr,
            offset: 0,
            ..
        }, tail @ ..] = rest
        else {
            return None;
        };
        let source = addresses.iter().find(|a| a.0 == *addr)?.1;
        if !matches!(
            (element, self.ty(*dst)),
            (Element::Double, IrType::F64)
                | (Element::Long, IrType::I64)
                | (Element::Int, IrType::I32 | IrType::I64)
                | (Element::Byte, IrType::U8 | IrType::I64)
        ) {
            return None;
        }
        rest = tail;
        let mut value = *dst;
        while let [Inst::Cast { dst, val, from, to }, tail @ ..] = rest {
            if *val != value || !(*from == *to || (!from.is_float() && *to == IrType::I64)) {
                return None;
            }
            value = *dst;
            rest = tail;
        }

        let output = if let [.., Inst::Store {
            addr: out,
            offset: 0,
            width: w,
            ..
        }, _] = rest
        {
            if width != *w || (addresses.len() == 2 && addr == out) {
                return None;
            }
            Some(addresses.iter().find(|a| a.0 == *out)?.1)
        } else {
            if addresses.len() != 1 {
                return None;
            }
            None
        };
        Some(Stream {
            source,
            output,
            element,
            value,
            ops: rest,
        })
    }

    fn schedule(&self, head: &BasicBlock) -> Option<Schedule> {
        let [Inst::BinOp {
            dst,
            op: Lt,
            lhs: index,
            rhs: limit,
        }] = head.insts.as_slice()
        else {
            return None;
        };
        let (index, limit) = (*index, *limit);
        let Terminator::Branch {
            cond,
            then_bb,
            ref then_args,
            else_bb,
            ..
        } = head.term
        else {
            return None;
        };
        if *dst != cond
            || !then_args.is_empty()
            || then_bb == else_bb
            || self.ty(index) != IrType::I64
            || self.ty(limit) != IrType::I64
            || head.params.iter().any(|p| p.0 == limit)
        {
            return None;
        }
        let body = self.func.blocks.get(then_bb.0 as usize)?;
        if !body.params.is_empty() || body.insts.len() > 18 {
            return None;
        }
        let slot = head.params.iter().position(|p| p.0 == index)?;
        if head.params.len() == 1 {
            if let Some(plan) = self.update(head, body, index, limit, cond) {
                return Some(Schedule::Update(plan));
            }
        }
        if body.insts.len() > 12 {
            return None;
        }
        let invariant = |v: ValueId| {
            !head.params.iter().any(|p| p.0 == v)
                && v != cond
                && !body.insts.iter().any(|i| i.defs().contains(&v))
        };
        let Stream {
            source,
            output,
            element,
            value,
            ops: rest,
        } = self.stream(body, index, invariant)?;
        let mut checked = false;
        let kernel = match head.params.len() {
            1 => {
                let (step, tail) = rest.split_last()?;
                let next = self.step(step, index)?;
                let Terminator::Jump { target, ref args } = body.term else {
                    return None;
                };
                if target != head.id || args != &[next] {
                    return None;
                }
                let output = output?;
                let transform = map_op(tail, element, value, invariant)?;
                Kernel::Map { output, transform }
            }
            2 if output.is_none() => {
                let acc = head.params[1 - slot].0;
                let (kind, op, step, next, latch) = match &body.term {
                    Terminator::Jump { .. } => {
                        let [add, step] = rest else { return None };
                        let (dst, op, lhs, rhs) = binary(add)?;
                        if other(lhs, rhs, acc) != Some(value) || (op == FAdd && lhs != acc) {
                            return None;
                        }
                        (Reduction::Sum, op, step, dst, body)
                    }
                    Terminator::Branch {
                        cond,
                        then_bb,
                        then_args,
                        else_bb,
                        else_args,
                    } if then_args.is_empty() && else_args == &[acc] => {
                        let [cmp] = rest else { return None };
                        let pred = self.predicate(cmp, *cond, element, value, invariant)?;
                        let taken = self.func.blocks.get(then_bb.0 as usize)?;
                        let join = self.func.blocks.get(else_bb.0 as usize)?;
                        let (add, extension) = taken.insts.split_last()?;
                        let filtered = match extension {
                            [] => value,
                            [Inst::Cast {
                                dst,
                                val,
                                from,
                                to: IrType::I64,
                            }] if *val == value && !from.is_float() => *dst,
                            _ => return None,
                        };
                        let (dst, add_op, left, right) = binary(add)?;
                        let increment = other(left, right, acc)?;
                        let kind = if self.constant(increment) == Some(1) {
                            Reduction::Count(pred)
                        } else if increment == filtered && element != Element::Double {
                            Reduction::Filter(pred)
                        } else {
                            return None;
                        };
                        let Terminator::Jump { target, ref args } = taken.term else {
                            return None;
                        };
                        if target != *else_bb || args != &[dst] || !taken.params.is_empty() {
                            return None;
                        }
                        let [(next, _)] = join.params.as_slice() else {
                            return None;
                        };
                        let [step] = join.insts.as_slice() else {
                            return None;
                        };
                        (kind, add_op, step, *next, join)
                    }
                    _ => return None,
                };
                let Terminator::Jump { target, ref args } = latch.term else {
                    return None;
                };
                if target != head.id
                    || args.len() != 2
                    || args[1 - slot] != next
                    || args[slot] != self.step(step, index)?
                {
                    return None;
                }
                match (op, self.ty(acc), kind) {
                    (FAdd, IrType::F64, Reduction::Sum) if element == Element::Double => {}
                    (WrappingAdd, IrType::I64, _)
                        if element != Element::Double || matches!(kind, Reduction::Count(_)) => {}
                    (Add, IrType::I64, _) => {
                        if !matches!(kind, Reduction::Count(_))
                            && !matches!(element, Element::Int | Element::Byte)
                        {
                            return None;
                        }
                        checked = true;
                    }
                    _ => return None,
                }
                Kernel::Reduce { acc, kind }
            }
            _ => return None,
        };
        Some(Schedule::Stream(Plan {
            index,
            limit,
            source,
            element,
            kernel,
            checked,
        }))
    }
}

pub fn plans(func: &IrFunc) -> Vec<Option<Plan>> {
    schedules(func)
        .into_iter()
        .map(|schedule| match schedule {
            Some(Schedule::Stream(plan)) => Some(plan),
            _ => None,
        })
        .collect()
}

pub fn schedules(func: &IrFunc) -> Vec<Option<Schedule>> {
    let mut plans = vec![None; func.blocks.len()];
    if !func
        .blocks
        .iter()
        .any(|b| !b.params.is_empty() && matches!(b.term, Terminator::Branch { .. }))
    {
        return plans;
    }
    let mut constants = vec![None; func.value_types.len()];
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::ConstInt { dst, val, .. } = *inst {
            constants[dst.0 as usize] = Some(val)
        }
    }
    let analysis = Analysis { func, constants };
    for (index, head) in func.blocks.iter().enumerate().skip(1) {
        if (1..=2).contains(&head.params.len()) {
            plans[index] = analysis.schedule(head);
        }
    }
    plans
}

impl Plan {
    pub fn splat(self) -> Option<ValueId> {
        match self.kernel {
            Kernel::Map { transform, .. } => transform.map(|(_, v)| v),
            Kernel::Reduce {
                kind: Reduction::Count(p) | Reduction::Filter(p),
                ..
            } => Some(p.key),
            _ => None,
        }
    }

    pub fn max_limit(self) -> i64 {
        if self.checked {
            i32::MAX as i64
        } else {
            i64::MAX >> self.element.shift()
        }
    }

    pub fn ordered(self) -> bool {
        self.element == Element::Double
            && matches!(
                self.kernel,
                Kernel::Reduce {
                    kind: Reduction::Sum,
                    ..
                }
            )
    }
}
