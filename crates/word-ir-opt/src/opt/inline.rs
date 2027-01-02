use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use word_ir::cfg::{loop_depths, recursive_functions};
use word_ir::{
    BasicBlock, BlockId, Inst, IrFunc, IrModule, IrParam, IrRetTy, IrType, MemWidth, SlotId,
    Terminator, ValueId,
};

use super::{analyze_slots, visit_inst_uses, visit_term_uses};

const TINY_LEAF: usize = 16;
const SMALL_BODY: usize = 8;
const MAX_BODY: usize = 40;
const MAX_HOT_BODY: usize = 64;
const MAX_EXPANSION: usize = 160;
const MAX_VALUES: usize = 512;
const MAX_SLOTS: usize = 16;
const MAX_FRAME_GROWTH: usize = 1024;

#[derive(Default)]
struct Growth {
    code: usize,
    values: usize,
    slots: usize,
    bytes: usize,
}

impl Growth {
    fn reserve(&mut self, body: &Body) -> bool {
        let next = Self {
            code: self.code + body.cost,
            values: self.values + body.func.value_types.len(),
            slots: self.slots + body.func.slots.len(),
            bytes: self.bytes + body.bytes,
        };
        if next.code > MAX_EXPANSION
            || next.values > MAX_VALUES
            || next.slots > MAX_SLOTS
            || next.bytes > MAX_FRAME_GROWTH
        {
            return false;
        }
        *self = next;
        true
    }
}

fn reusable_slots(func: &IrFunc) -> bool {
    let analysis = analyze_slots(func);
    if analysis.pins_frame() || !analysis.escaped.is_empty() {
        return false;
    }
    let mut entry = BTreeSet::new();
    for block in &func.blocks {
        let mut written = entry.clone();
        for inst in &block.insts {
            let (addr, offset, width, store) = match *inst {
                Inst::Load {
                    addr,
                    offset,
                    width,
                    ..
                } => (addr, offset, width, false),
                Inst::Store {
                    addr,
                    offset,
                    width,
                    ..
                } => (addr, offset, width, true),
                _ => continue,
            };
            let Some(&slot) = analysis.val_to_slot.get(&addr) else {
                continue;
            };
            let end = i64::from(offset) + width.bytes() as i64;
            let location = (slot, offset, end);
            if store {
                written.insert(location);
            } else if !written.contains(&location) {
                return false;
            }
        }
        if block.id == BlockId(0) {
            entry = written;
        }
    }
    true
}

struct Body {
    func: IrFunc,
    params: Vec<(ValueId, IrType, bool)>,
    results: Vec<IrType>,
    sret_addrs: Vec<ValueId>,
    cost: usize,
    hot_only: bool,
    tiny: bool,
    depths: Vec<usize>,
    bytes: usize,
    scalar_refs: BTreeSet<ValueId>,
}

fn scalar_ref(func: &IrFunc, ptr: ValueId) -> bool {
    let mut read = false;
    let mut written = false;
    for block in &func.blocks {
        if block.term.uses().contains(&ptr) {
            return false;
        }
        for inst in &block.insts {
            match *inst {
                Inst::Load {
                    addr,
                    offset: 0,
                    width: MemWidth::I64,
                    dst,
                } if addr == ptr && func.value_types[dst.0 as usize] == IrType::I64 => read = true,
                Inst::Store {
                    addr,
                    offset: 0,
                    width: MemWidth::I64,
                    val,
                } if addr == ptr && func.value_types[val.0 as usize] == IrType::I64 => {
                    written = true
                }
                _ if inst.uses().contains(&ptr) => return false,
                _ => {}
            }
        }
    }
    read && written
}

fn leaf_cost(func: &IrFunc) -> usize {
    let mut cost = func.blocks.len().saturating_sub(1);
    for block in &func.blocks {
        let mut next = None;
        let mut bytes = 0;
        for inst in &block.insts {
            match *inst {
                Inst::Load {
                    addr,
                    offset,
                    width,
                    ..
                }
                | Inst::Store {
                    addr,
                    offset,
                    width,
                    ..
                } => {
                    let store = matches!(inst, Inst::Store { .. });
                    let size = width.bytes() as i32;
                    if next != Some((addr, store, offset))
                        || bytes + size > super::promote::MAX_TRANSFER
                    {
                        cost += 1;
                        bytes = 0;
                    }
                    bytes += size;
                    next = offset.checked_add(size).map(|end| (addr, store, end));
                }
                _ => {
                    next = None;
                    cost += 1;
                }
            }
            if cost > TINY_LEAF {
                return cost;
            }
        }
    }
    cost
}

impl Body {
    fn new(func: &IrFunc, shared: bool) -> Option<Self> {
        let size: usize = func.blocks.iter().map(|b| b.insts.len() + 1).sum();
        let compact =
            func.slots.is_empty() && (size <= TINY_LEAF + 1 || leaf_cost(func) <= TINY_LEAF);
        if func.is_extern_c
            || (size > MAX_HOT_BODY && !compact)
            || !func.blocks.first()?.params.is_empty()
            || func.slots.len() > MAX_SLOTS
        {
            return None;
        }
        let results = match func.ret_ty {
            IrRetTy::Unit | IrRetTy::SRet(_) => vec![],
            IrRetTy::Scalar(ty) => vec![ty],
            IrRetTy::Slice => vec![IrType::Ptr, IrType::I64],
        };
        let mut sret_addrs = Vec::new();
        let mut calls = 0;
        let mut external = false;
        for block in &func.blocks {
            if let Terminator::Return { .. } = block.term {
                let types = block
                    .term
                    .uses()
                    .into_iter()
                    .map(|v| func.value_types[v.0 as usize]);
                if !types.eq(results.iter().copied()) {
                    return None;
                }
            }
            for inst in &block.insts {
                if !inst.callees().is_empty() {
                    calls += 1;
                } else if matches!(inst, Inst::ExternCall { .. }) {
                    external = true;
                } else if let Inst::SRetAddr { dst } = *inst {
                    if !matches!(func.ret_ty, IrRetTy::SRet(_))
                        || func.value_types[dst.0 as usize] != IrType::Ptr
                    {
                        return None;
                    }
                    sret_addrs.push(dst);
                }
            }
        }
        let bytes = func
            .slots
            .iter()
            .map(|s| s.size as usize + s.align as usize - 1)
            .sum();
        if bytes > MAX_FRAME_GROWTH || !reusable_slots(func) {
            return None;
        }
        let mut params = Vec::new();
        for p in &func.params {
            match *p {
                IrParam::Scalar { val, ty, .. } => params.push((val, ty, false)),
                IrParam::AggPtr { ptr, .. } => params.push((ptr, IrType::Ptr, true)),
                IrParam::Slice { ptr, len, .. } => {
                    params.push((ptr, IrType::Ptr, false));
                    params.push((len, IrType::I64, false));
                }
            }
        }
        if params
            .iter()
            .any(|&(v, ty, _)| func.value_types[v.0 as usize] != ty)
        {
            return None;
        }
        let read_only = func
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .all(|i| i.is_pure() || matches!(i, Inst::Load { .. }));
        let leaf = func.blocks.len() == 1 && read_only;
        let large_expansion = !shared && size + SMALL_BODY * calls > MAX_HOT_BODY;
        let depths = loop_depths(func);
        let has_loop = depths.iter().any(|&depth| depth != 0);
        let tiny = compact && !has_loop && calls == 0 && !external;
        if (has_loop && large_expansion)
            || (!tiny && (size > MAX_HOT_BODY || func.value_types.len() > MAX_VALUES))
        {
            return None;
        }
        let hot_only = size > MAX_BODY || shared && has_loop && !read_only;
        let cursor = has_loop
            || func
                .params
                .iter()
                .any(|p| matches!(p, IrParam::Slice { .. }));
        let scalar_refs = func
            .params
            .iter()
            .filter_map(|param| match *param {
                IrParam::Scalar {
                    val,
                    ty: IrType::Ptr,
                    ..
                } if cursor && scalar_ref(func, val) => Some(val),
                _ => None,
            })
            .collect();
        Some(Self {
            func: func.clone(),
            params,
            results,
            sret_addrs,
            cost: if leaf { (size - 1).max(1) } else { size + 1 },
            hot_only,
            tiny,
            depths,
            bytes,
            scalar_refs,
        })
    }

    fn accepts(&self, caller: &IrFunc, call: &Inst, storage: &BTreeMap<ValueId, i32>) -> bool {
        let Inst::Call {
            args,
            dst,
            dst_len,
            sret,
            ..
        } = call
        else {
            return false;
        };
        match (self.func.ret_ty, sret) {
            (IrRetTy::SRet(size), Some(out)) => {
                if size < 0 || caller.value_types[out.0 as usize] != IrType::Ptr {
                    return false;
                }
                if storage.get(out).is_none_or(|&capacity| capacity < size) {
                    return false;
                }
            }
            (IrRetTy::SRet(_), None) | (_, Some(_)) => return false,
            _ => {}
        }
        args.len() == self.params.len()
            && args
                .iter()
                .zip(&self.params)
                .all(|(&a, &(param, ty, aggregate))| {
                    caller.value_types[a.0 as usize] == ty
                        && (aggregate
                            || storage
                                .get(&a)
                                .is_none_or(|&size| size == 8 && self.scalar_refs.contains(&param)))
                })
            && dst
                .iter()
                .chain(dst_len)
                .map(|v| caller.value_types[v.0 as usize])
                .eq(self.results.iter().copied())
    }

    fn expand(&self, caller: &mut IrFunc, b: usize, pos: usize) {
        let base = caller.blocks.len() as u32;
        let continuation = BlockId(base + self.func.blocks.len() as u32);
        let block = &mut caller.blocks[b];
        let mut tail = block.insts.split_off(pos + 1);
        let Some(Inst::Call {
            args,
            dst,
            dst_len,
            sret,
            ..
        }) = block.insts.pop()
        else {
            unreachable!()
        };
        let term = std::mem::replace(
            &mut block.term,
            Terminator::Jump {
                target: BlockId(base),
                args: Vec::new(),
            },
        );

        use word_ir::debug::{DebugEvent, InlineSite};
        let mut scope = Vec::new();
        if let Some(Inst::SourceLine(call)) = block.insts.last() {
            scope = block
                .insts
                .iter()
                .rev()
                .find_map(|inst| match inst {
                    Inst::Debug(event) => match event.as_ref() {
                        DebugEvent::Scope(stack) => Some(stack.clone()),
                        _ => None,
                    },
                    _ => None,
                })
                .unwrap_or_default();
            tail.insert(0, Inst::Debug(Box::new(DebugEvent::Scope(scope.clone()))));
            scope.push(InlineSite {
                name: self.func.name.clone(),
                call: *call,
                instance: base,
            });
        }
        let slot_base = caller.slots.len() as u32;
        for mut slot in self.func.slots.iter().copied() {
            slot.id = SlotId(slot.id.0 + slot_base);
            caller.slots.push(slot);
        }
        let mut values = BTreeMap::new();
        for (&(param, _, _), arg) in self.params.iter().zip(args) {
            values.insert(param, arg);
        }
        if let Some(out) = sret {
            for &addr in &self.sret_addrs {
                values.insert(addr, out);
            }
        }
        for block in &self.func.blocks {
            let defs = block
                .params
                .iter()
                .map(|p| p.0)
                .chain(block.insts.iter().flat_map(Inst::defs));
            for v in defs {
                values.entry(v).or_insert_with(|| {
                    let new = ValueId(caller.value_types.len() as u32);
                    caller.value_types.push(self.func.value_types[v.0 as usize]);
                    new
                });
            }
        }
        let remap = |v: &mut ValueId| *v = values[v];
        for mut cloned in self.func.blocks.iter().cloned() {
            cloned.id.0 += base;
            for (param, _) in &mut cloned.params {
                remap(param);
            }
            cloned.insts.retain(|i| !matches!(i, Inst::SRetAddr { .. }));
            for inst in &mut cloned.insts {
                visit_inst_uses(inst, remap);
                remap_defs(inst, remap);
                match inst {
                    Inst::SlotAddr { slot, .. } => slot.0 += slot_base,
                    Inst::Debug(event) => match event.as_mut() {
                        DebugEvent::Local(local) => local.slot.0 += slot_base,
                        DebugEvent::Scope(stack) => drop(stack.splice(..0, scope.iter().cloned())),
                    },
                    _ => {}
                }
            }
            if !scope.is_empty() && cloned.id.0 == base {
                if let Some(Inst::SourceLine(first)) = cloned
                    .insts
                    .iter()
                    .find(|i| matches!(i, Inst::SourceLine(_)))
                {
                    cloned.insts.insert(0, Inst::SourceLine(*first));
                }
            }
            visit_term_uses(&mut cloned.term, remap);
            match &mut cloned.term {
                Terminator::Jump { target, .. } => target.0 += base,
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => {
                    then_bb.0 += base;
                    else_bb.0 += base;
                }
                Terminator::Return { .. } => {
                    cloned.term = Terminator::Jump {
                        target: continuation,
                        args: cloned.term.uses(),
                    };
                }
                Terminator::Unreachable => {}
            }
            caller.blocks.push(cloned);
        }
        caller.blocks.push(BasicBlock {
            id: continuation,
            params: dst
                .into_iter()
                .chain(dst_len)
                .zip(self.results.iter().copied())
                .collect(),
            insts: tail,
            term,
        });
    }
}

pub(super) fn remap_defs(inst: &mut Inst, mut remap: impl FnMut(&mut ValueId)) {
    match inst {
        Inst::ConstInt { dst, .. }
        | Inst::StrPtr { dst, .. }
        | Inst::BinOp { dst, .. }
        | Inst::UnOp { dst, .. }
        | Inst::MaskU8 { dst, .. }
        | Inst::ConstFloat { dst, .. }
        | Inst::Cast { dst, .. }
        | Inst::SlotAddr { dst, .. }
        | Inst::SRetAddr { dst }
        | Inst::Load { dst, .. }
        | Inst::FuncAddr { dst, .. } => remap(dst),
        Inst::ExternCall { dst, .. } => dst.iter_mut().for_each(remap),
        Inst::Call { dst, dst_len, .. }
        | Inst::CallTable { dst, dst_len, .. }
        | Inst::Intrinsic { dst, dst_len, .. } => {
            dst.iter_mut().chain(dst_len).for_each(remap);
        }
        Inst::Debug(_)
        | Inst::SourceLine(_)
        | Inst::Store { .. }
        | Inst::MemCopy { .. }
        | Inst::MemZero { .. } => {}
    }
}

fn callee_order(module: &IrModule) -> Vec<usize> {
    let mut order = Vec::new();
    let mut seen = vec![false; module.functions.len()];
    let mut pending = Vec::new();
    for root in 0..module.functions.len() {
        pending.push((root, false));
        while let Some((id, visited)) = pending.pop() {
            if visited {
                order.push(id);
            } else if !seen[id] {
                seen[id] = true;
                pending.push((id, true));
                for inst in module.functions[id].blocks.iter().flat_map(|b| &b.insts) {
                    for callee in inst.callees() {
                        pending.push((callee.0 as usize, false));
                    }
                }
            }
        }
    }
    order
}

pub(super) struct Order {
    recursive: Vec<bool>,
    calls: Vec<usize>,
    traversal: Vec<usize>,
}

pub(super) fn order(module: &IrModule) -> Order {
    let recursive = recursive_functions(module);
    let mut calls = vec![0; module.functions.len()];
    for inst in module
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
    {
        for callee in inst.callees() {
            calls[callee.0 as usize] += 1;
        }
    }
    Order {
        recursive,
        calls,
        traversal: callee_order(module),
    }
}

pub(super) fn run(module: &mut IrModule, stable: bool) {
    let plan = order(module);
    expand(&mut module.functions, stable, plan, None);
}

enum Candidate {
    Deferred(IrFunc, bool),
    Ready(Option<Body>),
}

impl Candidate {
    fn body(&mut self) -> Option<&Body> {
        if let Self::Deferred(input, shared) = self {
            *self = Self::Ready(Body::new(input, *shared));
        }
        match self {
            Self::Ready(body) => body.as_ref(),
            Self::Deferred(..) => unreachable!(),
        }
    }
}

fn storage(caller: &IrFunc) -> (bool, BTreeMap<ValueId, i32>) {
    let slots = analyze_slots(caller);
    let pinned = slots.pins_frame();
    let mut storage: BTreeMap<_, _> = slots
        .val_to_slot
        .into_iter()
        .map(|(v, slot)| (v, caller.slots[slot.0 as usize].size))
        .collect();
    if let IrRetTy::SRet(size) = caller.ret_ty {
        for inst in caller.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::SRetAddr { dst } = *inst {
                storage.insert(dst, size);
            }
        }
    }
    (pinned, storage)
}

fn valid_site(block: &BasicBlock, pos: usize) -> bool {
    !matches!(block.insts.first(), Some(Inst::Debug(_)))
        || matches!(block.insts[..pos].last(), Some(Inst::SourceLine(_)))
}

fn expand_leaves(
    id: usize,
    caller: &mut IrFunc,
    bodies: &mut [Candidate],
    cache: &mut Option<&mut super::cache::Pass>,
) -> bool {
    let mut locations = None;
    let mut changed = false;
    for b in 0..caller.blocks.len() {
        for pos in (0..caller.blocks[b].insts.len()).rev() {
            let inst = &caller.blocks[b].insts[pos];
            let Inst::Call { callee, .. } = inst else {
                continue;
            };
            let target = callee.0 as usize;
            let body = bodies[target].body().filter(|body| {
                body.tiny
                    && valid_site(&caller.blocks[b], pos)
                    && body.accepts(
                        caller,
                        inst,
                        locations.get_or_insert_with(|| storage(caller).1),
                    )
            });
            if let Some(pass) = cache {
                pass.decision(id, target, body.is_some());
            }
            if let Some(body) = body {
                body.expand(caller, b, pos);
                changed = true;
            }
        }
    }
    if changed && super::merge_single_pred_blocks(caller) {
        super::prune_unreachable_blocks(caller);
    }
    changed
}

pub(super) fn expand(
    functions: &mut [IrFunc],
    stable: bool,
    plan: Order,
    mut cache: Option<&mut super::cache::Pass>,
) {
    let Order {
        recursive,
        calls,
        traversal,
    } = plan;
    if let Some(pass) = &mut cache {
        pass.classify(functions, &recursive, &calls);
    }
    let mut bodies: Vec<_> = (0..functions.len())
        .map(|_| Candidate::Ready(None))
        .collect();
    for id in traversal {
        let caller = &mut functions[id];
        let shared = calls[id] > 1;
        let candidate = !recursive[id] && calls[id] != 0;
        if let Some(before) = cache
            .as_mut()
            .and_then(|pass| pass.replay(id, stable, caller))
        {
            if candidate {
                bodies[id] = Candidate::Deferred(before, shared);
            }
            continue;
        }
        if caller.is_extern_c {
            continue;
        }
        let expanded = expand_leaves(id, caller, &mut bodies, &mut cache);
        if candidate {
            if expanded {
                super::optimize_func(caller, stable);
                if let Some(pass) = &mut cache {
                    pass.retry(id, caller);
                }
            }
            bodies[id] = Candidate::Ready(Body::new(caller, shared));
        }
        let mut expanded_sret = false;
        let sites: Vec<_> = caller
            .blocks
            .iter()
            .filter(|block| block.insts.iter().any(|i| matches!(i, Inst::Call { .. })))
            .map(|block| block.id.0 as usize)
            .collect();
        if sites.is_empty() {
            continue;
        }
        let (pinned, mut storage) = storage(caller);
        let mut growth = Growth::default();
        let depths = loop_depths(caller);
        let mut pending: BinaryHeap<_> = sites
            .into_iter()
            .map(|b| (depths[b], depths[b] > 0, Reverse(b)))
            .collect();
        while let Some((depth, small_first, Reverse(b))) = pending.pop() {
            let mut deferred = false;
            for (pos, inst) in caller.blocks[b].insts.iter().enumerate() {
                let Inst::Call { callee, .. } = inst else {
                    continue;
                };
                let target = callee.0 as usize;
                let candidate = bodies[target].body();
                if small_first
                    && candidate
                        .is_some_and(|body| body.cost > SMALL_BODY || !body.func.slots.is_empty())
                {
                    deferred = true;
                    continue;
                }
                let body = candidate.filter(|body| {
                    valid_site(&caller.blocks[b], pos)
                        && (!pinned || (depth > 0 && body.func.slots.is_empty()))
                        && (!body.hot_only || depth > 0)
                        && body.accepts(caller, inst, &storage)
                        && growth.reserve(body)
                });
                if let Some(pass) = &mut cache {
                    pass.decision(id, target, body.is_some());
                }
                if let Some(body) = body {
                    expanded_sret |= matches!(body.func.ret_ty, IrRetTy::SRet(_));
                    let first = caller.blocks.len();
                    body.expand(caller, b, pos);
                    if !body.func.slots.is_empty() {
                        for inst in caller.blocks[first..].iter().flat_map(|block| &block.insts) {
                            if let Inst::SlotAddr { dst, slot } = *inst {
                                storage.insert(dst, caller.slots[slot.0 as usize].size);
                            }
                        }
                    }
                    let continuation = caller.blocks.len() - 1;
                    pending.extend(
                        (first..continuation)
                            .zip(&body.depths)
                            .map(|(next, inner)| {
                                let nested = depth + inner;
                                (nested, nested > 0, Reverse(next))
                            }),
                    );
                    pending.push((depth, small_first, Reverse(continuation)));
                    break;
                }
            }
            if deferred {
                pending.push((depth, false, Reverse(b)));
            }
        }
        if growth.code != 0 && super::merge_single_pred_blocks(caller) {
            super::prune_unreachable_blocks(caller);
        }
        if candidate && expanded_sret && bodies[id].body().is_none() {
            super::optimize_func(caller, stable);
            if let Some(pass) = &mut cache {
                pass.retry(id, caller);
            }
            bodies[id] = Candidate::Ready(Body::new(caller, shared));
        }
    }
}
