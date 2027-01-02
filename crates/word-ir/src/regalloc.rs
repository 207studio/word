use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use crate::cfg::Traversal;
use crate::{BasicBlock, BlockId, Inst, IrFunc, IrParam, Terminator, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Location {
    Reg(u8),
    FReg(u8),
    Stack(usize),
    Immediate(i64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Allocation {
    locations: Vec<Option<Location>>,
    pub spills: usize,
    pub used_gprs: Vec<u8>,
    pub used_fprs: Vec<u8>,
}

impl Allocation {
    pub fn location(&self, value: ValueId) -> Option<Location> {
        self.locations.get(value.0 as usize).copied().flatten()
    }

    pub fn edge_copies(
        &self,
        target: &BasicBlock,
        args: &[ValueId],
    ) -> Result<Vec<CopyOp>, String> {
        if target.params.len() != args.len() {
            return Err(format!(
                "edge to bb{} passes {} args, expected {}",
                target.id.0,
                args.len(),
                target.params.len()
            ));
        }
        let location = |v: ValueId| {
            self.location(v)
                .ok_or_else(|| format!("missing allocation for v{}", v.0))
        };
        let mut copies = Vec::with_capacity(args.len());
        for (&arg, &(param, _)) in args.iter().zip(&target.params) {
            let src = location(arg)?;
            let dst = location(param)?;
            if src != dst {
                copies.push((src, dst));
            }
        }
        Ok(schedule_parallel_copies(&copies))
    }
}

#[derive(Clone, Copy)]
struct Interval {
    value: usize,
    start: usize,
    end: usize,
    use_depth: usize,
    weighted_uses: u64,
}

impl Interval {
    fn priority(self) -> (usize, u64, Reverse<usize>) {
        let distance = if self.use_depth == 0 {
            self.end
        } else {
            self.end - self.start
        };
        (self.use_depth, self.weighted_uses, Reverse(distance))
    }
}

#[derive(Clone, Copy)]
struct Point {
    block: usize,
    pos: usize,
}

#[derive(Clone, Copy)]
struct Barrier {
    pos: usize,
    intrinsic: bool,
}

fn intervals(
    func: &IrFunc,
    locations: &mut [Option<Location>],
    encodable: impl Fn(i64) -> bool,
    barriers: &mut Vec<Barrier>,
    mut calls: Option<&mut Vec<usize>>,
    hints: &mut [Vec<(usize, usize)>],
) -> Vec<Interval> {
    let (cfg, loop_depth) = Traversal::for_allocation(func);
    let mut defs = vec![None; func.value_types.len()];
    let mut uses = vec![Vec::new(); defs.len()];
    for param in &func.params {
        let mut define = |v: ValueId| defs[v.0 as usize] = Some((None, 0));
        match *param {
            IrParam::Scalar { val, .. } => define(val),
            IrParam::AggPtr { ptr, .. } => define(ptr),
            IrParam::Slice { ptr, len, .. } => {
                define(ptr);
                define(len);
            }
        }
    }

    let mut exits = vec![None; func.blocks.len()];
    let unreachable = (0..func.blocks.len()).filter(|&b| !cfg.reachable(b));
    let mut pos = 0;
    for block in cfg.rpo.iter().copied().chain(unreachable) {
        let bb = &func.blocks[block];
        for &(value, _) in &bb.params {
            defs[value.0 as usize] = Some((Some(block), pos));
        }
        for inst in &bb.insts {
            pos += 1;
            if matches!(
                inst,
                Inst::Call { .. }
                    | Inst::CallTable { .. }
                    | Inst::ExternCall { .. }
                    | Inst::Intrinsic { .. }
            ) {
                barriers.push(Barrier {
                    pos,
                    intrinsic: matches!(inst, Inst::Intrinsic { .. }),
                });
                if let Some(calls) = calls.as_deref_mut() {
                    calls.push(pos);
                }
            }
            if let Inst::ConstInt { dst, val, .. } = *inst {
                if encodable(val) {
                    locations[dst.0 as usize] = Some(Location::Immediate(val));
                    continue;
                }
            }
            for value in inst.uses() {
                uses[value.0 as usize].push(Point { block, pos });
            }
            for value in inst.defs() {
                defs[value.0 as usize] = Some((Some(block), pos));
            }
        }
        pos += 1;
        if matches!(bb.term, Terminator::Return { .. }) {
            barriers.push(Barrier {
                pos,
                intrinsic: false,
            });
        }
        let exit = Point { block, pos };
        exits[block] = Some(exit);
        let mut edge = |target: BlockId, args: &[ValueId]| {
            let Some(dest) = func.blocks.get(target.0 as usize) else {
                return;
            };
            for (&arg, &(param, _)) in args.iter().zip(&dest.params) {
                let (a, p) = (arg.0 as usize, param.0 as usize);
                if a != p {
                    hints[p].push((loop_depth[block], a));
                    hints[a].push((loop_depth[block], p));
                }
            }
        };
        match &bb.term {
            Terminator::Jump { target, args } => edge(*target, args),
            Terminator::Branch {
                then_bb,
                then_args,
                else_bb,
                else_args,
                ..
            } => {
                edge(*then_bb, then_args);
                edge(*else_bb, else_args);
            }
            _ => {}
        }
        for value in bb.term.uses() {
            uses[value.0 as usize].push(exit);
        }
        pos += 1;
    }

    let mut ranges = Vec::new();
    let mut live_in = vec![None; func.blocks.len()];
    for (value, mut work) in uses.into_iter().enumerate() {
        let Some((def_block, start)) = defs[value] else {
            continue;
        };
        let mut range = Interval {
            value,
            start,
            end: start,
            use_depth: 0,
            weighted_uses: 0,
        };
        for point in &work {
            let depth = loop_depth[point.block];
            range.use_depth = range.use_depth.max(depth);
            range.weighted_uses += [1, 10, 100, 1000, 10000, 100000][depth.min(5)];
        }
        while let Some(point) = work.pop() {
            range.start = range.start.min(point.pos);
            range.end = range.end.max(point.pos);
            let block = point.block;
            if def_block == Some(block) || live_in[block] == Some(value) {
                continue;
            }
            live_in[block] = Some(value);
            for &pred in &cfg.preds[block] {
                work.push(exits[pred].expect("reachable predecessor has an exit"));
            }
        }
        ranges.push(range);
    }
    ranges.sort_unstable_by_key(|range| (range.start, range.value));
    ranges
}

struct Bank {
    free: BTreeSet<u8>,
    active: Vec<(Interval, u8)>,
}

impl Bank {
    fn new(pool: &[u8]) -> Self {
        Self {
            free: pool.iter().copied().collect(),
            active: Vec::new(),
        }
    }

    fn assign(
        &mut self,
        range: Interval,
        locations: &mut [Option<Location>],
        hints: &[(usize, usize)],
        eligible: impl Fn(u8) -> bool,
    ) -> Option<u8> {
        self.active.retain(|&(other, reg)| {
            if other.end < range.start {
                self.free.insert(reg);
                false
            } else {
                true
            }
        });
        let preferred = hints
            .iter()
            .filter_map(|&(depth, value)| {
                let (Location::Reg(r) | Location::FReg(r)) = locations[value]? else {
                    return None;
                };
                (self.free.contains(&r) && eligible(r)).then_some((depth, Reverse(r)))
            })
            .max()
            .map(|(_, Reverse(r))| r);
        let reg = if let Some(reg) =
            preferred.or_else(|| self.free.iter().copied().find(|&r| eligible(r)))
        {
            self.free.remove(&reg);
            reg
        } else {
            let (idx, &(victim, reg)) = self
                .active
                .iter()
                .enumerate()
                .filter(|(_, (_, reg))| eligible(*reg))
                .min_by_key(|(_, (other, _))| other.priority())?;
            if victim.priority() >= range.priority() {
                return None;
            }
            locations[victim.value] = None;
            self.active.swap_remove(idx);
            reg
        };
        self.active.push((range, reg));
        Some(reg)
    }
}

pub fn allocate(func: &IrFunc, callee_saved_gprs: &[u8], callee_saved_fprs: &[u8]) -> Allocation {
    allocate_with_immediates(func, callee_saved_gprs, callee_saved_fprs, |_| false)
}

pub fn allocate_with_immediates(
    func: &IrFunc,
    callee_saved_gprs: &[u8],
    callee_saved_fprs: &[u8],
    encodable: impl Fn(i64) -> bool,
) -> Allocation {
    allocate_with_temporaries(func, callee_saved_gprs, callee_saved_fprs, &[], encodable)
}

pub fn allocate_with_temporaries(
    func: &IrFunc,
    callee_saved_gprs: &[u8],
    callee_saved_fprs: &[u8],
    caller_saved_gprs: &[u8],
    encodable: impl Fn(i64) -> bool,
) -> Allocation {
    allocate_with_caller_saved(
        func,
        callee_saved_gprs,
        callee_saved_fprs,
        caller_saved_gprs,
        &[],
        encodable,
    )
}

pub fn allocate_with_caller_saved(
    func: &IrFunc,
    callee_saved_gprs: &[u8],
    callee_saved_fprs: &[u8],
    caller_saved_gprs: &[u8],
    caller_saved_fprs: &[u8],
    encodable: impl Fn(i64) -> bool,
) -> Allocation {
    allocate_with_call_scratch(
        func,
        callee_saved_gprs,
        callee_saved_fprs,
        caller_saved_gprs,
        caller_saved_fprs,
        &[],
        encodable,
    )
}

pub fn allocate_with_call_scratch(
    func: &IrFunc,
    callee_saved_gprs: &[u8],
    callee_saved_fprs: &[u8],
    caller_saved_gprs: &[u8],
    caller_saved_fprs: &[u8],
    non_argument_gprs: &[u8],
    encodable: impl Fn(i64) -> bool,
) -> Allocation {
    let mut locations = vec![None; func.value_types.len()];
    let mut barriers = vec![Barrier {
        pos: 0,
        intrinsic: false,
    }];
    let mut calls = Vec::new();
    let mut hints = vec![Vec::new(); locations.len()];
    let ranges = intervals(
        func,
        &mut locations,
        encodable,
        &mut barriers,
        (!caller_saved_fprs.is_empty()).then_some(&mut calls),
        &mut hints,
    );
    let mut gprs = Bank::new(callee_saved_gprs);
    gprs.free.extend(caller_saved_gprs);
    let mut fprs = Bank::new(callee_saved_fprs);
    fprs.free.extend(caller_saved_fprs);
    for &range in &ranges {
        locations[range.value] = if func.value_types[range.value].is_float() {
            let crosses_call = !caller_saved_fprs.is_empty()
                && calls
                    .get(calls.partition_point(|&p| p <= range.start))
                    .is_some_and(|&p| p < range.end);
            fprs.assign(range, &mut locations, &hints[range.value], |r| {
                !crosses_call || callee_saved_fprs.contains(&r)
            })
            .map(Location::FReg)
        } else {
            let first = barriers.partition_point(|b| b.pos < range.start);
            let touched = &barriers[first..];
            let must_save = !caller_saved_gprs.is_empty()
                && touched.first().is_some_and(|b| b.pos <= range.end);
            let endpoints_only = !non_argument_gprs.is_empty()
                && touched
                    .iter()
                    .take_while(|b| b.pos <= range.end)
                    .all(|b| !b.intrinsic && (b.pos == range.start || b.pos == range.end));
            gprs.assign(range, &mut locations, &hints[range.value], |r| {
                !must_save
                    || callee_saved_gprs.contains(&r)
                    || (endpoints_only && non_argument_gprs.contains(&r))
            })
            .map(Location::Reg)
        };
    }

    let mut used_gprs = BTreeSet::new();
    let mut used_fprs = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut free = BTreeSet::new();
    let mut spills = 0;
    for range in ranges {
        match locations[range.value] {
            Some(Location::Reg(reg)) => {
                if callee_saved_gprs.contains(&reg) {
                    used_gprs.insert(reg);
                }
            }
            Some(Location::FReg(reg)) => {
                if callee_saved_fprs.contains(&reg) {
                    used_fprs.insert(reg);
                }
            }
            None => {
                while let Some(&(end, slot)) = active.first() {
                    if end >= range.start {
                        break;
                    }
                    active.pop_first();
                    free.insert(slot);
                }
                let slot = free.pop_first().unwrap_or_else(|| {
                    spills += 1;
                    spills - 1
                });
                active.insert((range.end, slot));
                locations[range.value] = Some(Location::Stack(slot));
            }
            Some(Location::Stack(_) | Location::Immediate(_)) => unreachable!(),
        }
    }
    Allocation {
        locations,
        spills,
        used_gprs: used_gprs.into_iter().collect(),
        used_fprs: used_fprs.into_iter().collect(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopyOp {
    Move { src: Location, dst: Location },
    SaveToScratch { src: Location },
    RestoreFromScratch { dst: Location },
}

pub(crate) fn schedule_parallel_copies(src_dst: &[(Location, Location)]) -> Vec<CopyOp> {
    if let &[(src, dst)] = src_dst {
        return if src == dst {
            vec![]
        } else {
            vec![CopyOp::Move { src, dst }]
        };
    }
    let mut pending = BTreeMap::new();
    let mut readers = BTreeMap::new();
    for &(src, dst) in src_dst {
        if let Some(old) = pending.insert(dst, src) {
            assert_eq!(old, src, "conflicting parallel copy destinations");
        } else if src != dst {
            *readers.entry(src).or_insert(0usize) += 1;
        }
    }
    pending.retain(|dst, src| dst != src);
    let mut ready: BTreeSet<_> = pending
        .keys()
        .copied()
        .filter(|dst| !readers.contains_key(dst))
        .collect();
    let mut ops = Vec::with_capacity(pending.len());
    while let Some(dst) = ready.pop_first() {
        let src = pending.remove(&dst).expect("ready copy");
        ops.push(CopyOp::Move { src, dst });
        let count = readers.get_mut(&src).expect("pending reader");
        *count -= 1;
        if *count == 0 && pending.contains_key(&src) {
            ready.insert(src);
        }
    }
    while let Some(&start) = pending.keys().next() {
        ops.push(CopyOp::SaveToScratch { src: start });
        let mut dst = start;
        loop {
            let src = pending.remove(&dst).expect("remaining copies form cycles");
            if src == start {
                ops.push(CopyOp::RestoreFromScratch { dst });
                break;
            }
            ops.push(CopyOp::Move { src, dst });
            dst = src;
        }
    }
    ops
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hot_edge_hints_respect_liveness_and_call_constraints() {
        let mut bank = Bank::new(&[0, 1, 19]);
        let mut locations = [
            Some(Location::Reg(0)),
            Some(Location::Reg(1)),
            Some(Location::Reg(19)),
            None,
            None,
            None,
        ];
        let range = Interval {
            value: 3,
            start: 4,
            end: 6,
            use_depth: 1,
            weighted_uses: 10,
        };
        let hints = [(0, 0), (2, 1), (1, 2)];
        assert_eq!(
            bank.assign(range, &mut locations, &hints, |_| true),
            Some(1)
        );
        assert_eq!(
            bank.assign(
                Interval { value: 4, ..range },
                &mut locations,
                &hints,
                |r| r == 19
            ),
            Some(19)
        );
        assert_eq!(
            bank.assign(
                Interval { value: 5, ..range },
                &mut locations,
                &hints,
                |_| true
            ),
            Some(0)
        );
    }
}
