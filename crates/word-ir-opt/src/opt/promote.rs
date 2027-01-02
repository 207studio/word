use std::collections::{BTreeMap, BTreeSet};

use word_ir::cfg::ControlFlow;
use word_ir::{Inst, IrBinOp, IrFunc, IrRetTy, IrType, MemWidth, SlotId, Terminator, ValueId};

use super::{for_edges, rewrite_func_aliases, width_matches, SlotAnalysis};

#[derive(Default)]
struct Local {
    end: i32,
    ty: Option<IrType>,
    defs: BTreeSet<usize>,
    live_in: BTreeSet<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Field(SlotId, i32);

pub(super) const MAX_TRANSFER: i32 = 96;

#[derive(Clone, Copy)]
struct Address {
    base: ValueId,
    slot: SlotId,
    offset: i32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Access {
    ty: IrType,
    width: MemWidth,
}

impl Access {
    fn new(ty: IrType, width: MemWidth, store: bool) -> Option<Self> {
        let ty = if store && width == MemWidth::I64 && ty == IrType::U8 {
            IrType::I64
        } else {
            ty
        };
        width_matches(width, ty).then_some(Self { ty, width })
    }

    fn raw(limit: usize) -> Self {
        let (ty, width) = match limit {
            8.. => (IrType::I64, MemWidth::I64),
            4.. => (IrType::U32, MemWidth::U32),
            2.. => (IrType::U16, MemWidth::U16),
            _ => (IrType::U8, MemWidth::U8),
        };
        Self { ty, width }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Lane {
    boundary: bool,
    limit: usize,
    access: Option<Access>,
}

impl Lane {
    fn merge(&mut self, other: Self) -> bool {
        let old = *self;
        self.boundary |= other.boundary;
        self.limit = self.limit.min(other.limit);
        if self.access.is_some() && other.access.is_some() && self.access != other.access {
            self.limit = 0;
        }
        self.access = self.access.or(other.access);
        *self != old
    }
}

#[derive(Default)]
struct Layout {
    lanes: Vec<Lane>,
    links: Vec<(usize, usize, usize, usize)>,
    escaped: bool,
}

impl Layout {
    fn mark(&mut self, offset: i32, size: i32) -> bool {
        if offset < 0 || size <= 0 || i64::from(offset) + i64::from(size) > self.lanes.len() as i64
        {
            self.escaped = true;
            return false;
        }
        self.lanes[offset as usize].boundary = true;
        if let Some(end) = self.lanes.get_mut((offset + size) as usize) {
            end.boundary = true;
        }
        true
    }

    fn parts(&self, start: i32, size: i32) -> Option<Vec<(i32, Access)>> {
        let lanes = self
            .lanes
            .get(start as usize..start.checked_add(size)? as usize)?;
        let mut parts = Vec::new();
        let mut pos = 0;
        while pos < lanes.len() {
            let lane = lanes[pos];
            let limit = lanes[pos..]
                .iter()
                .take(lane.limit)
                .enumerate()
                .take_while(|(i, l)| *i == 0 || !l.boundary)
                .count();
            let access = lane.access.unwrap_or_else(|| Access::raw(limit));
            if access.width.bytes() > limit {
                return None;
            }
            parts.push((pos as i32, access));
            pos += access.width.bytes();
        }
        Some(parts)
    }
}

fn layouts(func: &IrFunc, addresses: &BTreeMap<ValueId, Address>) -> Vec<Layout> {
    let mut layouts: Vec<_> = func
        .slots
        .iter()
        .map(|slot| {
            let mut layout = Layout::default();
            if (1..=MAX_TRANSFER).contains(&slot.size) {
                layout.lanes = (0..slot.size)
                    .map(|i| Lane {
                        boundary: false,
                        limit: 1 << (slot.align | i).trailing_zeros().min(3),
                        access: None,
                    })
                    .collect();
            } else {
                layout.escaped = true;
            }
            layout
        })
        .collect();
    let index = |addr: &ValueId| addresses.get(addr).map(|a| (a.slot.0 as usize, a.offset));
    for block in &func.blocks {
        for inst in &block.insts {
            match *inst {
                Inst::Load {
                    addr,
                    offset,
                    dst: val,
                    width,
                }
                | Inst::Store {
                    addr,
                    offset,
                    val,
                    width,
                } => {
                    let store = matches!(inst, Inst::Store { .. });
                    if store {
                        if let Some((s, _)) = index(&val) {
                            layouts[s].escaped = true;
                        }
                    }
                    let Some((s, start)) = index(&addr) else {
                        continue;
                    };
                    let Some(at) = start.checked_add(offset) else {
                        layouts[s].escaped = true;
                        continue;
                    };
                    if layouts[s].mark(at, width.bytes() as i32) {
                        let access = Access::new(func.value_types[val.0 as usize], width, store);
                        let lane = &mut layouts[s].lanes[at as usize];
                        lane.merge(Lane {
                            boundary: true,
                            limit: access.map_or(0, |a| a.width.bytes()),
                            access,
                        });
                    }
                }
                Inst::MemCopy { dst, src, size } => {
                    let mut endpoint = |addr| {
                        let (s, at) = index(addr)?;
                        layouts[s].mark(at, size).then_some((s, at as usize))
                    };
                    if let (Some((a, x)), Some((b, y))) = (endpoint(&src), endpoint(&dst)) {
                        if size > 64
                            && (layouts[a].lanes.len() != size as usize
                                || layouts[b].lanes.len() != size as usize)
                        {
                            layouts[a].escaped = true;
                            layouts[b].escaped = true;
                            continue;
                        }
                        layouts[a].links.push((x, b, y, size as usize));
                        layouts[b].links.push((y, a, x, size as usize));
                    }
                }
                Inst::MemZero { dst, size } => {
                    if let Some((s, at)) = index(&dst) {
                        layouts[s].mark(at, size);
                    }
                }
                Inst::BinOp { dst, .. } if addresses.contains_key(&dst) => {}
                _ => {
                    for (s, _) in inst.uses().iter().filter_map(index) {
                        layouts[s].escaped = true;
                    }
                }
            }
        }
        for (s, _) in block.term.uses().iter().filter_map(index) {
            layouts[s].escaped = true;
        }
    }
    let mut pending: BTreeSet<_> = (0..layouts.len())
        .filter(|&i| !layouts[i].links.is_empty())
        .collect();
    while let Some(s) = pending.pop_first() {
        for edge in 0..layouts[s].links.len() {
            let (from, target, to, size) = layouts[s].links[edge];
            for j in 0..size {
                let lane = layouts[s].lanes[from + j];
                if layouts[target].lanes[to + j].merge(lane) {
                    pending.insert(target);
                }
            }
        }
    }
    layouts
}

fn split_transfer(
    inst: &Inst,
    addresses: &BTreeMap<ValueId, Address>,
    layouts: &[Layout],
    types: &mut Vec<IrType>,
    out: &mut Vec<Inst>,
) -> Option<()> {
    let (dst, src, size) = match *inst {
        Inst::MemCopy { dst, src, size } => (dst, Some(src), size),
        Inst::MemZero { dst, size } => (dst, None, size),
        _ => return None,
    };
    let endpoint = |v: ValueId| {
        if let Some(&a) = addresses.get(&v) {
            let layout = &layouts[a.slot.0 as usize];
            if a.offset.checked_add(size)? as usize > layout.lanes.len() {
                return None;
            }
            Some((a.base, a.offset, (!layout.escaped).then_some(layout)))
        } else {
            Some((v, 0, None))
        }
    };
    let (to, write, dest) = endpoint(dst)?;
    let (from, read, source) = endpoint(src.unwrap_or(dst))?;
    let parts = if let Some(layout) = dest {
        layout.parts(write, size)?
    } else {
        source?.parts(read, size)?
    };
    let mut stores = Vec::with_capacity(parts.len());
    for (delta, Access { ty, width }) in parts {
        let val = fresh(types, ty);
        out.push(if src.is_some() {
            Inst::Load {
                dst: val,
                addr: from,
                offset: read + delta,
                width,
            }
        } else if ty.is_float() {
            Inst::ConstFloat {
                dst: val,
                bits: 0,
                ty,
            }
        } else {
            Inst::ConstInt {
                dst: val,
                val: 0,
                ty,
            }
        });
        stores.push(Inst::Store {
            addr: to,
            offset: write + delta,
            val,
            width,
        });
    }
    out.extend(stores);
    Some(())
}

fn forward_return_copy(func: &mut IrFunc) -> bool {
    let (IrRetTy::SRet(size), [block]) = (func.ret_ty, func.blocks.as_slice()) else {
        return false;
    };
    if !(65..=MAX_TRANSFER).contains(&size) {
        return false;
    }
    let [prefix @ .., Inst::MemCopy {
        dst: tmp,
        src,
        size: first,
    }, Inst::MemCopy {
        dst,
        src: from,
        size: second,
    }] = block.insts.as_slice()
    else {
        return false;
    };
    let Some(temporary) = prefix.iter().find_map(|inst| match inst {
        Inst::SlotAddr { dst, slot } if dst == tmp => Some(*slot),
        _ => None,
    }) else {
        return false;
    };
    if tmp != from
        || *first != size
        || *second != size
        || func.slots[temporary.0 as usize].size != size
        || func.use_counts()[tmp.0 as usize] != 2
        || super::analyze_slots(func).pins_frame()
        || !prefix
            .iter()
            .any(|i| matches!(i, Inst::SRetAddr { dst: result } if result == dst))
        || prefix
            .iter()
            .any(|i| matches!(i, Inst::SlotAddr { dst, slot } if *slot == temporary && dst != tmp))
    {
        return false;
    }
    let transfer = Inst::MemCopy {
        dst: *dst,
        src: *src,
        size,
    };
    let keep = prefix.len();
    let insts = &mut func.blocks[0].insts;
    insts.truncate(keep);
    insts.push(transfer);
    true
}

pub(super) fn fold_addresses(func: &mut IrFunc, cfg: &ControlFlow, split: bool) -> bool {
    if split && forward_return_copy(func) {
        return true;
    }
    let mut constants = None;
    let mut bulk = false;
    let mut addresses = BTreeMap::new();
    let mut derived = Vec::new();
    for &b in &cfg.rpo {
        for inst in &func.blocks[b].insts {
            match *inst {
                Inst::SlotAddr { dst, slot } => {
                    addresses.insert(
                        dst,
                        Address {
                            base: dst,
                            slot,
                            offset: 0,
                        },
                    );
                }
                Inst::BinOp {
                    dst,
                    op: IrBinOp::Add | IrBinOp::WrappingAdd,
                    lhs,
                    rhs,
                } if func.value_types[dst.0 as usize] == IrType::Ptr => {
                    let (parent, displacement) = if addresses.contains_key(&lhs) {
                        (lhs, rhs)
                    } else {
                        (rhs, lhs)
                    };
                    let Some(&address) = addresses.get(&parent) else {
                        continue;
                    };
                    let Some(&delta) = constants
                        .get_or_insert_with(|| super::collect_consts(func))
                        .get(&displacement)
                    else {
                        continue;
                    };
                    let size = func.slots[address.slot.0 as usize].size;
                    if (-i64::from(address.offset)..i64::from(size - address.offset))
                        .contains(&delta)
                    {
                        addresses.insert(
                            dst,
                            Address {
                                offset: address.offset + delta as i32,
                                ..address
                            },
                        );
                        derived.push((dst, parent));
                    }
                }
                Inst::MemZero { size, .. } | Inst::MemCopy { size, .. }
                    if split && (1..=MAX_TRANSFER).contains(&size) =>
                {
                    bulk = true
                }
                _ => {}
            }
        }
    }
    if derived.is_empty() && !bulk {
        return false;
    }
    let layouts = bulk.then(|| layouts(func, &addresses));
    let mut changed = false;
    for block in &mut func.blocks {
        let old = std::mem::take(&mut block.insts);
        block.insts.reserve(old.len());
        for mut inst in old {
            match &mut inst {
                Inst::Load { addr, offset, .. } | Inst::Store { addr, offset, .. } => {
                    if let Some(&Address {
                        base,
                        offset: delta,
                        ..
                    }) = addresses.get(addr)
                    {
                        if base != *addr {
                            if let Some(sum) = delta.checked_add(*offset) {
                                *addr = base;
                                *offset = sum;
                                changed = true;
                            }
                        }
                    }
                }
                Inst::MemCopy { .. } | Inst::MemZero { .. } => {
                    if let Some(layouts) = &layouts {
                        if split_transfer(
                            &inst,
                            &addresses,
                            layouts,
                            &mut func.value_types,
                            &mut block.insts,
                        )
                        .is_some()
                        {
                            changed = true;
                            continue;
                        }
                    }
                }
                _ => {}
            }
            block.insts.push(inst);
        }
    }
    if !derived.is_empty() {
        let mut uses = func.use_counts();
        let mut dead = BTreeSet::new();
        for (dst, lhs) in derived.into_iter().rev() {
            if uses[dst.0 as usize] == 0 {
                dead.insert(dst);
                uses[lhs.0 as usize] -= 1;
            }
        }
        if !dead.is_empty() {
            for block in &mut func.blocks {
                block
                    .insts
                    .retain(|i| !matches!(i, Inst::BinOp { dst, .. } if dead.contains(dst)));
            }
            changed = true;
        }
    }
    changed
}

fn candidates(
    func: &IrFunc,
    analysis: SlotAnalysis,
) -> (BTreeMap<ValueId, SlotId>, BTreeMap<Field, Local>) {
    let addresses = analysis.val_to_slot;
    let mut excluded = analysis.escaped;
    let mut locals = BTreeMap::<Field, Local>::new();
    let mut accesses = vec![0; func.slots.len()];
    for (b, block) in func.blocks.iter().enumerate() {
        for inst in &block.insts {
            let (addr, offset, value, width, store) = match *inst {
                Inst::Load {
                    addr,
                    offset,
                    dst,
                    width,
                } => (addr, offset, dst, width, false),
                Inst::Store {
                    addr,
                    offset,
                    val,
                    width,
                } => (addr, offset, val, width, true),
                _ => continue,
            };
            let Some(&slot) = addresses.get(&addr) else {
                continue;
            };
            if excluded.contains(&slot) {
                continue;
            }
            let layout = func.slots[slot.0 as usize];
            let bytes = width.bytes() as i32;
            let Some(Access { ty, .. }) =
                Access::new(func.value_types[value.0 as usize], width, store)
            else {
                excluded.insert(slot);
                continue;
            };
            let local = locals.entry(Field(slot, offset)).or_default();
            if offset < 0
                || offset > layout.size - bytes
                || offset % bytes != 0
                || layout.align < bytes
                || func.value_types[addr.0 as usize] != IrType::Ptr
                || local.ty.is_some_and(|prev| prev != ty)
            {
                excluded.insert(slot);
                continue;
            }
            local.end = offset + bytes;
            local.ty = Some(ty);
            accesses[slot.0 as usize] += 1;
            if store {
                local.defs.insert(b);
            } else if !local.defs.contains(&b) {
                local.live_in.insert(b);
            }
        }
    }
    let mut previous = None;
    for (&Field(s, offset), local) in &locals {
        if previous.is_some_and(|(slot, end)| s == slot && offset < end) {
            excluded.insert(s);
        }
        previous = Some((s, local.end));
    }
    locals.retain(|&Field(s, _), local| {
        !excluded.contains(&s)
            && (func.slots[s.0 as usize].size <= 8
                || accesses[s.0 as usize] > 2
                || !local.live_in.is_empty())
    });
    (addresses, locals)
}

fn frontiers(cfg: &ControlFlow) -> Vec<BTreeSet<usize>> {
    let mut result = vec![BTreeSet::new(); cfg.preds.len()];
    for &join in &cfg.rpo {
        if cfg.preds[join].len() < 2 || join == 0 {
            continue;
        }
        for &pred in &cfg.preds[join] {
            let mut runner = pred;
            while Some(runner) != cfg.idom[join] {
                result[runner].insert(join);
                runner = cfg.idom[runner].expect("join dominator");
            }
        }
    }
    result
}

fn inactive_edges(
    func: &IrFunc,
    cfg: &ControlFlow,
    addresses: &BTreeMap<ValueId, SlotId>,
    constants: &BTreeMap<ValueId, i64>,
    field: Field,
    local: &Local,
) -> Option<Vec<(usize, ValueId)>> {
    if local.ty != Some(IrType::I64) || local.live_in.len() != 1 {
        return None;
    }
    let read = *local.live_in.first()?;
    let &[join] = cfg.preds[read].as_slice() else {
        return None;
    };
    let guard = &func.blocks[join];
    let Terminator::Branch {
        cond,
        then_bb,
        else_bb,
        ..
    } = guard.term
    else {
        return None;
    };
    if read == 0 || join == 0 || then_bb == else_bb || local.defs.contains(&join) {
        return None;
    }
    let &Inst::BinOp {
        op: op @ (IrBinOp::Eq | IrBinOp::Ne),
        lhs,
        rhs,
        ..
    } = guard
        .insts
        .iter()
        .find(|i| matches!(i, Inst::BinOp { dst, .. } if *dst == cond))?
    else {
        return None;
    };
    let (tag, expected) = if let Some(&n) = constants.get(&rhs) {
        (lhs, n)
    } else {
        (rhs, *constants.get(&lhs)?)
    };
    let guard_offset = guard.insts.iter().find_map(|i| match *i {
        Inst::Load {
            dst,
            addr,
            offset,
            width: MemWidth::I64,
        } if dst == tag && offset != field.1 && addresses.get(&addr) == Some(&field.0) => {
            Some(offset)
        }
        _ => None,
    })?;
    let tag_store = |i: &Inst| match *i {
        Inst::Store {
            addr, offset, val, ..
        } if offset == guard_offset && addresses.get(&addr) == Some(&field.0) => Some(val),
        _ => None,
    };
    if guard.insts.iter().any(|i| tag_store(i).is_some()) {
        return None;
    }
    let on_equal = (then_bb.0 as usize == read) == (op == IrBinOp::Eq);
    let mut inactive = Vec::new();
    for &p in &cfg.preds[join] {
        if local.defs.contains(&p) {
            continue;
        }
        let pred = &func.blocks[p];
        let val = pred.insts.iter().rev().find_map(tag_store)?;
        if !matches!(pred.term, Terminator::Jump { .. })
            || func.value_types[val.0 as usize] != IrType::I64
            || (*constants.get(&val)? == expected) == on_equal
        {
            return None;
        }
        inactive.push((p, val));
    }
    Some(inactive)
}

impl Local {
    fn initialized(&mut self, cfg: &ControlFlow) -> bool {
        let mut pending: Vec<_> = self.live_in.iter().copied().collect();
        while let Some(b) = pending.pop() {
            if b == 0 {
                return false;
            }
            for &p in &cfg.preds[b] {
                if !self.defs.contains(&p) && self.live_in.insert(p) {
                    pending.push(p);
                }
            }
        }
        self.ty.is_some()
    }

    fn joins(&self, df: &[BTreeSet<usize>]) -> BTreeSet<usize> {
        let mut pending: Vec<_> = self.defs.iter().copied().collect();
        let mut joins = BTreeSet::new();
        while let Some(b) = pending.pop() {
            for &join in &df[b] {
                if self.live_in.contains(&join) && joins.insert(join) {
                    pending.push(join);
                }
            }
        }
        joins
    }
}

fn fresh(types: &mut Vec<IrType>, ty: IrType) -> ValueId {
    let value = ValueId(types.len() as u32);
    types.push(ty);
    value
}

pub(super) fn run(func: &mut IrFunc, cfg: &ControlFlow, slots: SlotAnalysis) -> bool {
    let (addresses, mut locals) = candidates(func, slots);
    let mut inactive = BTreeMap::<usize, Vec<_>>::new();
    let mut constants = None;
    for (&field, local) in &mut locals {
        if local.live_in.len() != 1 {
            continue;
        }
        if let Some(edges) = inactive_edges(
            func,
            cfg,
            &addresses,
            constants.get_or_insert_with(|| super::collect_consts(func)),
            field,
            local,
        ) {
            for (p, val) in edges {
                local.defs.insert(p);
                inactive.entry(p).or_default().push((field, val));
            }
        }
    }
    let mut uninitialized = BTreeSet::new();
    locals.retain(|&field, local| {
        let initialized = local.initialized(cfg);
        if !initialized {
            uninitialized.insert(field);
        }
        initialized
    });
    let mut removed = false;
    if !uninitialized.is_empty() {
        let uses = func.use_counts();
        for block in &mut func.blocks {
            block.insts.retain(|inst| {
                let dead = matches!(inst, Inst::Load { addr, offset, dst, .. }
                    if uses[dst.0 as usize] == 0 && addresses.get(addr)
                        .is_some_and(|s| uninitialized.contains(&Field(*s, *offset))));
                removed |= dead;
                !dead
            });
        }
    }
    if locals.is_empty() {
        return removed;
    }

    let df = frontiers(cfg);
    let mut joins = vec![Vec::new(); func.blocks.len()];
    for (&slot, local) in &locals {
        let ty = local.ty.expect("initialized local");
        for b in local.joins(&df) {
            let param = fresh(&mut func.value_types, ty);
            func.blocks[b].params.push((param, ty));
            joins[b].push((slot, param));
        }
    }

    let promoted = |addr: &ValueId, offset| {
        addresses
            .get(addr)
            .is_some_and(|s| locals.contains_key(&Field(*s, offset)))
    };
    let mut canonical = vec![false; func.value_types.len()];
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        match *inst {
            Inst::Load { dst, width, .. } => {
                canonical[dst.0 as usize] = width_matches(width, func.value_types[dst.0 as usize]);
            }
            Inst::Cast { dst, .. } => canonical[dst.0 as usize] = true,
            _ => {}
        }
    }
    let mut current = BTreeMap::new();
    let mut undo = Vec::new();
    let mut alias = BTreeMap::new();
    let mut stack = vec![(0usize, None)];
    while let Some((b, checkpoint)) = stack.pop() {
        if let Some(mark) = checkpoint {
            while undo.len() > mark {
                let (slot, old) = undo.pop().expect("saved definition");
                if let Some(val) = old {
                    current.insert(slot, val);
                } else {
                    current.remove(&slot);
                }
            }
            continue;
        }
        stack.push((b, Some(undo.len())));
        for &(slot, param) in &joins[b] {
            undo.push((slot, current.insert(slot, param)));
        }
        let block = &mut func.blocks[b];
        for inst in std::mem::take(&mut block.insts) {
            match inst {
                Inst::Store {
                    addr,
                    mut val,
                    width,
                    offset,
                } if promoted(&addr, offset) => {
                    let slot = Field(addresses[&addr], offset);
                    let ty = func.value_types[val.0 as usize];
                    let to = locals[&slot].ty.expect("promoted field");
                    if ty != to
                        || (width.bytes() < 8
                            && width != MemWidth::F32
                            && !canonical[val.0 as usize])
                    {
                        let dst = fresh(&mut func.value_types, to);
                        block.insts.push(Inst::Cast {
                            dst,
                            val,
                            from: ty,
                            to,
                        });
                        val = dst;
                    }
                    undo.push((slot, current.insert(slot, val)));
                }
                Inst::Load {
                    addr, offset, dst, ..
                } if promoted(&addr, offset) => {
                    let field = Field(addresses[&addr], offset);
                    alias.insert(dst, current[&field]);
                }
                _ => block.insts.push(inst),
            }
        }
        if let Some(edges) = inactive.get(&b) {
            for &(field, val) in edges {
                undo.push((field, current.insert(field, val)));
            }
        }
        for_edges(&mut block.term, |target, args| {
            args.extend(joins[target.0 as usize].iter().map(|&(s, _)| current[&s]));
        });
        stack.extend(cfg.children[b].iter().rev().map(|&child| (child, None)));
    }
    rewrite_func_aliases(func, &alias);
    true
}

pub(super) fn compact_slots(func: &mut IrFunc) {
    if func.slots.is_empty() {
        return;
    }
    let mut ids = vec![None; func.slots.len()];
    for inst in func.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::SlotAddr { slot, .. } = inst {
            ids[slot.0 as usize] = Some(*slot);
        }
    }
    if ids.iter().all(Option::is_some) {
        return;
    }
    for mut slot in std::mem::take(&mut func.slots) {
        if let Some(id) = &mut ids[slot.id.0 as usize] {
            slot.id = SlotId(func.slots.len() as u32);
            *id = slot.id;
            func.slots.push(slot);
        }
    }
    for inst in func.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Inst::SlotAddr { slot, .. } = inst {
            *slot = ids[slot.0 as usize].expect("live slot");
        }
    }
}
