use super::*;
use crate::closures::lengths::affine_measure;
use crate::keys::{ProofGroup, ProofKey};
use word_hir::{
    HirCallTarget, HirExpr, HirExprId, HirExprKind, HirNodeIndex, HirStmtKind, HirTy, HirVarRef,
    RuntimeCheck, RuntimeChecks,
};
use word_smt::LinExpr;

const STACK_WARN_BYTES: u64 = 64 * 1024;
const STACK_LIMIT_BYTES: u64 = 7 * 1024 * 1024;

pub trait UnitScheduler {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T>;
}

struct Serial;

impl UnitScheduler for Serial {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T> {
        (0..weights.len()).map(run).collect()
    }
}

enum Cache<'c> {
    File(Option<&'c ProofCache>),
    Crate(&'c CrateProofCache),
    Capture(&'c mut BTreeMap<String, ProofBundle>),
}

use word_hash::record::{digest, ProofBundle, Store};

impl Cache<'_> {
    fn store(
        &self,
        frozen: &Frozen<'_>,
        options: &ProofOptions,
        modular: bool,
        count: usize,
    ) -> Option<Store> {
        let (root, owner, fallback) = match self {
            Self::File(c) => (c.as_ref()?.record_root(), "", None),
            Self::Crate(c) => (c.record_root()?, c.crate_name(), c.fallback()),
            Self::Capture(_) => return None,
        };
        let owners: BTreeSet<_> = frozen
            .program
            .functions
            .iter()
            .map(|f| f.crate_name.as_bytes())
            .collect();
        let scope = digest(
            "WORD_PROOF_SCOPE_3",
            &[
                frozen.target.as_bytes(),
                options.solver_identity()?.as_bytes(),
                owner.as_bytes(),
                &[modular as u8, options.runtime_checks as u8],
                digest("WORD_OWNERS_3", &owners.into_iter().collect::<Vec<_>>()).as_bytes(),
            ],
        );
        Some(Store::new(root, word_hash::DOMAIN_PROOF, &scope, count).with_fallback(fallback))
    }
}

#[derive(Clone, Copy)]
enum UnitSelection<'a> {
    File(&'a str),
    Crate(&'a str),
    Modular(&'a str),
}

#[derive(Clone, Copy)]
pub(super) enum UnitId {
    Function(usize),
    Drop { index: usize, instance: bool },
    Modular(usize),
}

impl UnitId {
    pub(super) fn declaration<'s>(self, frozen: &'s Frozen<'_>) -> &'s FnDecl {
        match self {
            Self::Function(i) | Self::Modular(i) => &frozen.program.functions[i],
            Self::Drop { index, .. } => &frozen.items.units[index].function,
        }
    }
}

impl UnitSelection<'_> {
    fn select(self, cx: &mut UnitCx<'_, '_>) -> Vec<UnitId> {
        let mut units = Vec::new();
        let local = |root: &str, f: &FnDecl| {
            root.is_empty() || f.crate_name.is_empty() || root == f.crate_name
        };
        for (i, f) in cx.frozen.program.functions.iter().enumerate() {
            match self {
                Self::Modular(root) => {
                    if !f.type_params.is_empty() && local(root, f) {
                        if cx.can_verify_generic_modular(f) {
                            units.push(UnitId::Modular(i));
                        } else {
                            cx.check_transitive_budget(f);
                        }
                    }
                }
                Self::Crate(root) if !local(root, f) && f.mono_origin.is_none() => {}
                _ => units.push(UnitId::Function(i)),
            }
        }
        if matches!(self, Self::Modular(_)) {
            return units;
        }
        for (index, u) in cx.items.units.iter().enumerate() {
            let f = &u.function;
            let instance = matches!(self, Self::Crate(_))
                && cx.program.drops.iter().any(|d| {
                    d.mono_origin.is_some()
                        && d.type_name == u.type_name
                        && d.crate_name == f.crate_name
                });
            match self {
                Self::File(root) if f.body.is_empty() && !local(root, f) => continue,
                Self::Crate(root) if !local(root, f) && !instance && f.mono_origin.is_none() => {
                    continue
                }
                _ => units.push(UnitId::Drop { index, instance }),
            }
        }
        units
    }
}

struct Outcome {
    runtime_checks: word_hir::RuntimeChecks,
    key: ProofKey,
    cached: bool,
    counts: [usize; 3],
    fresh_queries: usize,
    diagnostics: Vec<Diagnostic>,
    fallbacks: usize,
    plan: Option<String>,
}

struct CachedPlan {
    checks: RuntimeChecks,
    used_z3: bool,
}

struct ProofMode {
    options: ProofOptions,
    environment: String,
    store: Option<Store>,
    capture: bool,
}

#[derive(Default)]
struct StackComponent {
    sum_frame: u64,
    max_frame: u64,
    size: u64,
    depth: u64,
    has_self_loop: bool,
    branching: bool,
    callees: BTreeMap<usize, u64>,
}

impl StackComponent {
    fn cost(&self, depth: u64) -> u64 {
        let recursive = if self.size > 1 && !self.has_self_loop && !self.branching {
            (depth / self.size)
                .saturating_mul(self.sum_frame)
                .saturating_add((depth % self.size).saturating_mul(self.max_frame))
        } else {
            self.max_frame.saturating_mul(depth)
        };
        self.sum_frame.max(recursive)
    }
}

fn measure_depth(upper: i128) -> Option<u64> {
    (upper >= 0).then(|| u64::try_from(upper).unwrap_or(u64::MAX).saturating_add(1))
}

#[derive(Default)]
struct StackConstants {
    bindings: HashMap<*const Expr, HirVarRef>,
    values: HashMap<HirVarRef, i128>,
}

impl StackConstants {
    fn evaluate(&self, expr: &Expr) -> Option<LinExpr> {
        affine_measure(expr, |e| {
            let n = e.pattern_integer().or_else(|| {
                let binding = self.bindings.get(&std::ptr::from_ref(e))?;
                self.values.get(binding).copied()
            })?;
            Some(LinExpr::constant(n))
        })
    }
}

fn place_binding(mut expr: &HirExpr) -> Option<HirVarRef> {
    loop {
        match &expr.kind {
            HirExprKind::Var { res, .. } => return Some(*res),
            HirExprKind::FieldAccess(base, _)
            | HirExprKind::ElemLoad {
                container: base, ..
            } => {
                expr = base;
            }
            _ => return None,
        }
    }
}

impl UnitCx<'_, '_> {
    fn stack_constants(&self, nodes: &HirNodeIndex<'_>) -> StackConstants {
        let hir = &self.frozen.view.program;
        let mut constants = StackConstants::default();
        let mut written = HashSet::new();
        for (expr, node) in nodes.expressions() {
            let (target, receiver, args) = match &node.kind {
                HirExprKind::Var { res, .. } => {
                    constants.bindings.insert(std::ptr::from_ref(expr), *res);
                    if let HirVarRef::Const(def) = res {
                        let c = hir.defs.get(*def);
                        if let Some(ConstVal::Int(n)) = self.const_value(&c.crate_name, &c.name) {
                            constants.values.insert(*res, n);
                        }
                    }
                    continue;
                }
                HirExprKind::Call { target, args } => (target, None, args),
                HirExprKind::MethodCall {
                    target,
                    receiver,
                    args,
                    ..
                } => (target, Some(receiver.as_ref()), args),
                _ => continue,
            };
            let params = match target {
                HirCallTarget::Direct(id, _) => hir
                    .fn_by_def(*id)
                    .map(|f| &f.params)
                    .or_else(|| hir.extern_by_def(*id).map(|f| &f.params)),
                HirCallTarget::Iface {
                    iface, method_name, ..
                } => hir
                    .ifaces
                    .iter()
                    .find(|i| i.def == *iface)
                    .and_then(|i| i.methods.iter().find(|m| m.name == *method_name))
                    .map(|m| &m.params),
                HirCallTarget::Intrinsic(..) => continue,
                _ => None,
            };
            for (i, arg) in receiver.into_iter().chain(args).enumerate() {
                if params
                    .and_then(|p| p.get(i))
                    .is_none_or(|p| p.ownership == Ownership::Inout)
                {
                    written.extend(place_binding(arg));
                }
            }
        }
        for (_, stmt) in nodes.statements() {
            match &stmt.kind {
                HirStmtKind::Assign { target: root, .. }
                | HirStmtKind::FieldAssign { root, .. }
                | HirStmtKind::ElemStore { root, .. } => {
                    written.insert(*root);
                }
                HirStmtKind::PlaceAssign { target, .. }
                | HirStmtKind::Let {
                    ownership: Ownership::Inout,
                    value: target,
                    ..
                } => {
                    written.extend(place_binding(target));
                }
                _ => {}
            }
        }
        for (stmt, node) in nodes.statements() {
            let (StmtKind::Let { value, .. }, HirStmtKind::Let { local, .. }) =
                (&stmt.kind, &node.kind)
            else {
                continue;
            };
            let binding = HirVarRef::Local(*local);
            if !written.contains(&binding) {
                if let Some(n) = constants.evaluate(value).and_then(|v| v.as_const()) {
                    constants.values.insert(binding, n);
                }
            }
        }
        constants
    }

    fn literal_recursion_depth(
        &self,
        callee: &FnDecl,
        args: &[Expr],
        constants: &StackConstants,
    ) -> Option<u64> {
        let value = affine_measure(callee.decreases.as_ref()?, |e| {
            let ExprKind::Var(name) = &e.kind else {
                return Some(LinExpr::constant(e.pattern_integer()?));
            };
            if let Some(i) = callee.params.iter().position(|p| p.name == *name) {
                return constants.evaluate(args.get(i)?);
            }
            let ConstVal::Int(n) = self.const_value(&callee.crate_name, name)? else {
                return None;
            };
            Some(LinExpr::constant(n))
        })?;
        measure_depth(value.as_const()?)
    }
}

impl Frozen<'_> {
    fn stack_bytes(&self, mut ty: &HirTy, ownership: Ownership) -> u64 {
        if matches!(ty, HirTy::Slice(_)) {
            return 16;
        }
        if ty.is_scalar() || matches!(ownership, Ownership::View | Ownership::Inout) {
            return 8;
        }
        let mut elements = 1u64;
        while let HirTy::Array(element, count) = ty {
            elements = elements.saturating_mul(*count as u64);
            ty = element;
        }
        let ty = ty.to_ast(&self.view.program.defs);
        let stride = self
            .layouts
            .as_ref()
            .and_then(|l| l.type_size(&ty).ok())
            .map_or(8, |size| size as u64);
        elements.saturating_mul(stride)
    }

    fn body_stack_bytes(&self, nodes: &HirNodeIndex<'_>) -> u64 {
        let mut bytes = 0u64;
        let mut placed = HashSet::new();
        for (_, stmt) in nodes.statements() {
            match &stmt.kind {
                HirStmtKind::Let {
                    ty,
                    ownership,
                    value,
                    ..
                } => {
                    bytes = bytes.saturating_add(self.stack_bytes(ty, *ownership));
                    if !ty.is_scalar() && !matches!(ownership, Ownership::View | Ownership::Inout) {
                        placed.insert(std::ptr::from_ref(value));
                    }
                }
                HirStmtKind::LetMatch { ty, ownership, .. } => {
                    bytes = bytes.saturating_add(self.stack_bytes(ty, *ownership));
                }
                HirStmtKind::GhostLet { value, .. } => {
                    placed.insert(std::ptr::from_ref(value));
                }
                _ => {}
            }
        }
        for (_, expr) in nodes.expressions() {
            match &expr.kind {
                HirExprKind::ArrayRepeat(value, _)
                | HirExprKind::ArrayRepeatConst { value, .. } => {
                    placed.insert(std::ptr::from_ref(value.as_ref()));
                }
                HirExprKind::ArrayLit(values) => {
                    placed.extend(values.iter().map(std::ptr::from_ref));
                }
                HirExprKind::StructLit { fields, name, .. }
                    if self
                        .layouts
                        .as_ref()
                        .is_some_and(|l| l.structs.contains_key(name)) =>
                {
                    placed.extend(fields.iter().map(|(_, v)| std::ptr::from_ref(v)));
                }
                HirExprKind::EnumVariant {
                    payload, enum_name, ..
                } if self
                    .layouts
                    .as_ref()
                    .is_some_and(|l| l.enums.contains_key(enum_name)) =>
                {
                    placed.extend(payload.as_deref().map(std::ptr::from_ref));
                }
                HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. }
                    if matches!(
                        expr.ty,
                        HirTy::Array(..) | HirTy::Struct(..) | HirTy::Enum(..)
                    ) =>
                {
                    let word_hir::HirCallTarget::Direct(id, _) = target else {
                        continue;
                    };
                    if self.view.program.fn_by_def(*id).is_some_and(|f| {
                        f.is_proof()
                            || matches!(f.ret_ownership, Ownership::View | Ownership::Inout)
                    }) {
                        continue;
                    }
                }
                _ => continue,
            }
            if !placed.contains(&std::ptr::from_ref(expr)) {
                bytes = bytes.saturating_add(self.stack_bytes(&expr.ty, Ownership::Copy));
            }
        }
        bytes
    }

    fn recursion_frames(&self, f: &FnDecl) -> Option<u64> {
        use crate::closures::lengths::entry_bounds;
        let mut measure = f.decreases.clone()?;
        if f.requires.is_empty() && f.params.iter().all(|p| p.refinement.is_none()) {
            return None;
        }
        let mut signature = f.clone();
        let cx = UnitCx::new(self);
        let mut pending: Vec<_> = signature.requires.iter_mut().collect();
        pending.push(&mut measure);
        while let Some(expr) = pending.pop() {
            if let ExprKind::Var(name) = &expr.kind {
                if !f.params.iter().any(|p| p.name == *name) {
                    if let Some(ConstVal::Int(n)) = cx.const_value(&f.crate_name, name) {
                        expr.kind = ExprKind::SpecInt(BoundLit(n));
                    }
                }
                continue;
            }
            match &mut expr.kind {
                ExprKind::BinOp(_, left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                ExprKind::UnOp(_, inner) => pending.push(inner),
                _ => {}
            }
        }
        let (_, upper) = entry_bounds(self.program, &signature, &measure)?;
        signature.requires.clear();
        for param in &mut signature.params {
            param.refinement = None;
        }
        if entry_bounds(self.program, &signature, &measure).is_some_and(|(_, hi)| upper >= hi) {
            return None;
        }
        measure_depth(upper)
    }

    fn stack_bounds(&self) -> Vec<u64> {
        let graph = &self.call_graph;
        let hir = &self.view.program;
        let mut components: Vec<_> = (0..graph.fn_scc_id.len())
            .map(|_| StackComponent::default())
            .collect();
        let cx = UnitCx::new(self);
        let mut add = |f: &FnDecl, params: u64, nodes: Option<HirNodeIndex<'_>>| {
            let key = fn_canonical_key(f);
            let Some(&id) = graph.fn_scc_id.get(&key) else {
                return;
            };
            let component = &mut components[id];
            let mut bytes =
                params.saturating_add(nodes.as_ref().map_or(0, |n| self.body_stack_bytes(n)));
            if graph.recursive_sccs.contains(&id) {
                bytes = bytes.max(8);
                component.depth = component.depth.max(self.recursion_frames(f).unwrap_or(0));
                component.has_self_loop |= graph.edges[&key].contains(&key);
            }
            component.size += 1;
            component.sum_frame = component.sum_frame.saturating_add(bytes);
            component.max_frame = component.max_frame.max(bytes);
            let mut internal = 0;
            for target in &graph.edges[&key] {
                if let Some(&child) = graph.fn_scc_id.get(target) {
                    if child == id {
                        internal += 1;
                    } else {
                        debug_assert!(child < id);
                        component.callees.entry(child).or_default();
                    }
                }
            }
            component.branching |= internal != 1;
            let Some(nodes) = nodes.filter(|_| {
                component
                    .callees
                    .keys()
                    .any(|c| graph.recursive_sccs.contains(c))
            }) else {
                return;
            };
            let constants = cx.stack_constants(&nodes);
            for (expr, node) in nodes.expressions() {
                let (
                    ExprKind::Call { args, .. },
                    HirExprKind::Call {
                        target: word_hir::HirCallTarget::Direct(def, _),
                        ..
                    },
                ) = (&expr.kind, &node.kind)
                else {
                    continue;
                };
                let entry = hir.defs.get(*def);
                let target = word_hir::canonical_key(&entry.crate_name, &entry.name);
                let Some(&child) = graph.fn_scc_id.get(&target) else {
                    continue;
                };
                if !graph.recursive_sccs.contains(&child) {
                    continue;
                }
                let Some(depth) = component.callees.get_mut(&child) else {
                    continue;
                };
                let Some(callee) = self
                    .view
                    .contracts()
                    .function(&entry.crate_name, &entry.name)
                else {
                    continue;
                };
                if let Some(k) = cx.literal_recursion_depth(callee, args, &constants) {
                    *depth = (*depth).max(k);
                }
            }
        };
        for (f, typed) in self.program.functions.iter().zip(&hir.fns) {
            if f.is_proof() {
                continue;
            }
            let params = typed.params.iter().fold(0u64, |sum, p| {
                sum.saturating_add(self.stack_bytes(&p.ty, p.ownership))
            });
            add(f, params, HirNodeIndex::for_fn(f, typed).ok());
        }
        for unit in &self.items.units {
            let body = self
                .program
                .drops
                .iter()
                .zip(&hir.drops)
                .find(|(d, _)| {
                    d.type_name == unit.type_name && d.crate_name == unit.function.crate_name
                })
                .and_then(|(d, typed)| HirNodeIndex::for_drop(d, typed).ok());
            add(&unit.function, 8, body);
        }
        let mut peaks = vec![0u64; components.len()];
        for (id, component) in components.iter().enumerate() {
            let peak = component
                .callees
                .iter()
                .map(|(&child, &depth)| {
                    let callee = &components[child];
                    callee
                        .cost(callee.depth.max(depth))
                        .saturating_add(peaks[child])
                })
                .max()
                .unwrap_or(0);
            peaks[id] = peak;
        }
        components
            .iter()
            .zip(peaks)
            .map(|(scc, peak)| scc.cost(scc.depth).saturating_add(peak))
            .collect()
    }

    fn encode_plan(
        &self,
        unit: UnitId,
        mut plan: String,
        checks: &RuntimeChecks,
        used_z3: bool,
    ) -> Option<String> {
        use std::fmt::Write;
        if self.options.z3_enabled() {
            write!(plan, " {}", u8::from(used_z3)).ok()?;
        }
        if !self.options.runtime_checks {
            return checks.is_empty().then_some(plan);
        }
        write!(plan, " {}", checks.len()).ok()?;
        for &(owner, id, check) in checks.keys() {
            let UnitId::Function(i) = unit else {
                return None;
            };
            if self.view.program.fns.get(i)?.def_id != owner {
                return None;
            }
            write!(plan, "\n{} ", id.0).ok()?;
            match check {
                RuntimeCheck::Arithmetic => plan.push('a'),
                RuntimeCheck::Index => plan.push('i'),
                RuntimeCheck::VecIndex => plan.push('v'),
                RuntimeCheck::SliceRange => plan.push('s'),
                RuntimeCheck::Narrow { min, max } => write!(plan, "n {min} {max}").ok()?,
            }
        }
        Some(plan)
    }

    fn decode_plan(
        &self,
        options: &ProofOptions,
        unit: UnitId,
        payload: &[u8],
    ) -> Option<CachedPlan> {
        let mut checks = RuntimeChecks::new();
        let mut lines = std::str::from_utf8(payload).ok()?.split('\n');
        let mut header = lines.next()?.split(' ');
        let hash = header.next()?;
        if hash.len() != 64 || !hash.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let used_z3 = if options.z3_enabled() {
            match header.next()? {
                "0" => false,
                "1" => true,
                _ => return None,
            }
        } else {
            false
        };
        let count = if options.runtime_checks {
            header.next()?.parse::<usize>().ok()?
        } else {
            0
        };
        if header.next().is_some() || lines.clone().count() != count {
            return None;
        }
        if count == 0 {
            return Some(CachedPlan { checks, used_z3 });
        }
        let UnitId::Function(i) = unit else {
            return None;
        };
        let typed = self.view.program.fns.get(i)?;
        let index = HirNodeIndex::for_fn(unit.declaration(self), typed).ok()?;
        for line in lines {
            let mut parts = line.split(' ');
            let id = HirExprId(parts.next()?.parse().ok()?);
            let expr = index.expr(id)?;
            let check = match parts.next()? {
                "a" => RuntimeCheck::Arithmetic,
                "i" => RuntimeCheck::Index,
                "v" => RuntimeCheck::VecIndex,
                "s" => RuntimeCheck::SliceRange,
                "n" => RuntimeCheck::Narrow {
                    min: parts.next()?.parse().ok()?,
                    max: parts.next()?.parse().ok()?,
                },
                _ => return None,
            };
            if parts.next().is_some()
                || checks
                    .insert(
                        (typed.def_id, id, check),
                        self.check_file(expr.span.file_id),
                    )
                    .is_some()
            {
                return None;
            }
        }
        Some(CachedPlan { checks, used_z3 })
    }

    fn verify_group(
        &self,
        group: &ProofGroup<'_>,
        mode: &ProofMode,
        strict: Option<&ProofMode>,
    ) -> Vec<Outcome> {
        let lookup = |source: &ProofMode, keys: &[ProofKey]| {
            let store = source.store.as_ref().filter(|_| group.reusable)?;
            keys.iter()
                .map(|key| {
                    let deps = key.dependencies.as_bytes();
                    let entry = store.get(&key.digest, deps).or_else(|| {
                        if !source.options.is_default() {
                            return None;
                        }
                        let owner = &key.unit.declaration(self).crate_name;
                        self.options.libraries.get(owner)?.get(&key.digest, deps)
                    })?;
                    let plan = self.decode_plan(&source.options, key.unit, &entry.payload)?;
                    Some((entry.counts, plan))
                })
                .collect::<Option<Vec<_>>>()
        };
        let (keys, mut hits) = strict
            .filter(|_| group.reusable)
            .and_then(|source| {
                let keys = group.keys(&source.environment);
                let hits = lookup(source, &keys)?;
                Some((keys, Some(hits)))
            })
            .unwrap_or_else(|| {
                let keys = group.keys(&mode.environment);
                let hits = lookup(mode, &keys);
                (keys, hits)
            });
        let reusable = (mode.store.is_some() || mode.capture) && group.reusable;
        keys.into_iter()
            .enumerate()
            .map(|(i, key)| {
                let mut cx = UnitCx::new(self);
                if let UnitId::Drop {
                    index,
                    instance: true,
                } = key.unit
                {
                    cx.instance_drop = Some(&self.items.units[index].type_name);
                }
                let counts = if let Some(hits) = &mut hits {
                    if hits[i].1.used_z3 {
                        self.options.reuse_z3_proof();
                    }
                    cx.runtime_checks = std::mem::take(&mut hits[i].1.checks);
                    hits[i].0
                } else {
                    cx.written_first = !crate::loop_replay::enabled();
                    let mut result = cx.verify_with_aliases(key.unit, key.aliases.clone());
                    if cx.work.exhausted().is_none()
                        && cx.deferred_discovery
                        && (!cx.diagnostics.is_empty()
                            || !cx.runtime_checks.is_empty()
                            || cx.unmodeled_assumption)
                    {
                        cx = UnitCx {
                            work: cx.work,
                            fresh_queries: cx.fresh_queries,
                            used_z3: cx.used_z3,
                            instance_drop: cx.instance_drop,
                            ..UnitCx::new(self)
                        };
                        result = cx.verify_with_aliases(key.unit, key.aliases.clone());
                    }
                    let (obligations, bounds, divisions) = result;
                    [obligations, bounds, divisions]
                };
                let plan = if reusable && hits.is_none() && cx.diagnostics.is_empty() {
                    let mut h = word_hash::DomainHasher::new("WORD_SYNTHESIS_3");
                    h.write_u64(cx.accepted_plans.len() as u64);
                    for plan in cx.accepted_plans {
                        h.write_str(&plan);
                    }
                    self.encode_plan(
                        key.unit,
                        h.finish_hex(),
                        &cx.runtime_checks,
                        cx.used_z3.get(),
                    )
                } else {
                    None
                };
                Outcome {
                    runtime_checks: cx.runtime_checks,
                    key,
                    cached: hits.is_some(),
                    counts,
                    fresh_queries: cx.fresh_queries.get(),
                    diagnostics: cx.diagnostics,
                    fallbacks: cx.fallbacks,
                    plan,
                }
            })
            .collect()
    }
}

impl Verifier<'_> {
    pub fn stack_bound_functions(&self) -> BTreeSet<String> {
        let bounds = self.frozen.stack_bounds();
        let graph = &self.frozen.call_graph;
        self.frozen
            .items
            .functions()
            .filter(|(f, _)| !f.is_proof())
            .map(|(f, _)| fn_canonical_key(f))
            .filter(|key| {
                graph.is_recursive(key)
                    || graph
                        .fn_scc_id
                        .get(key)
                        .is_some_and(|&id| bounds[id] > STACK_WARN_BYTES)
            })
            .collect()
    }

    pub fn verify_library(
        &mut self,
        bundles: &mut BTreeMap<String, ProofBundle>,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(Cache::Capture(bundles), true, false, scheduler)
            .1
    }

    pub fn verify_scheduled(
        &mut self,
        cache: Option<&mut ProofCache>,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(
            Cache::File(cache.as_deref()),
            cache.is_some(),
            false,
            scheduler,
        )
        .1
    }

    pub fn verify_crate_scheduled(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
        scheduler: &impl UnitScheduler,
    ) -> VerifyReport {
        self.verify_selected(Cache::Crate(cache), use_cache, false, scheduler)
            .1
    }

    pub fn verify_uncached(&mut self) -> VerifyReport {
        self.verify_scheduled(None, &Serial)
    }

    pub fn verify_modular_generics_uncached(&mut self) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(None), false, true, &Serial)
    }

    pub fn verify_program(&mut self, cache: &mut ProofCache, use_cache: bool) -> VerifyReport {
        self.verify_scheduled(use_cache.then_some(cache), &Serial)
    }

    pub fn verify_program_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> VerifyReport {
        self.verify_crate_scheduled(cache, use_cache, &Serial)
    }

    pub fn verify_modular_generics(
        &mut self,
        cache: &mut ProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::File(Some(cache)), use_cache, true, &Serial)
    }

    pub fn verify_modular_generics_with_crate_cache(
        &mut self,
        cache: &CrateProofCache,
        use_cache: bool,
    ) -> (Vec<String>, VerifyReport) {
        self.verify_selected(Cache::Crate(cache), use_cache, true, &Serial)
    }

    fn verify_selected(
        &mut self,
        mut cache: Cache<'_>,
        use_cache: bool,
        modular: bool,
        scheduler: &impl UnitScheduler,
    ) -> (Vec<String>, VerifyReport) {
        let view = &self.frozen.view;
        let mut errors = view
            .program
            .errors
            .iter()
            .filter(|e| e.code == "E_OPAQUE_FIELD_IN_CONTRACT")
            .chain(view.contracts.as_ref().err())
            .peekable();
        if errors.peek().is_some() {
            let mut cx = UnitCx::new(&self.frozen);
            for error in errors {
                let owner = Owner {
                    function: &error.function,
                    crate_hint: &error.owner_crate,
                };
                let hint = match error.code {
                    "E_OPAQUE_FIELD_IN_CONTRACT" => {
                        "expose a `model` property on the opaque struct instead of accessing private fields"
                    }
                    "E_OLD_POSITION" => "use old on a parameter value in a postcondition",
                    "E_CONTRACT_UNDECIDABLE" => "use a defined, well-typed specification expression",
                    "E_POSTCOND_UNPROVEN" => "use ret and the function's parameters in postconditions",
                    "E_TYPE_MISMATCH" => "use operands of compatible types",
                    "E_PROOF_PURITY" => {
                        let mut inline_if = false;
                        if let Some(f) = view.program.fn_by_name(&error.owner_crate, &error.function) {
                            f.visit_proof_expressions(|expr| {
                                inline_if |= expr.span == error.span && matches!(expr.kind, HirExprKind::If { .. });
                            });
                        }
                        if inline_if {
                            "rewrite the inline `if` as boolean implications `(cond ==> a) && (!cond ==> b)` or mark helper as `ghost fn`"
                        } else if error.message.starts_with("proof depends on impure function ")
                            || error.message == "proof calls require a statically known pure function"
                        {
                            "bind the result before asserting: `let r = f(...); assert(...)`, or mark pure helper as `ghost fn`"
                        } else {
                            "use a pure non-recursive single-return function or mark helper as `ghost fn`"
                        }
                    }
                    code if code.starts_with("E_PROOF") => {
                        "keep proof expressions pure and separate from runtime code"
                    }
                    code if code.starts_with("E_RANGE_") => {
                        "use a fixed-width integer and bounds visible before the binding"
                    }
                    _ => {
                        cx.report_hir_disagreement(owner, &error.span, error.message.clone());
                        continue;
                    }
                };
                cx.emit_diag(
                    error.code,
                    owner,
                    &error.span,
                    error.message.clone(),
                    None,
                    hint.into(),
                );
            }
            return (
                Vec::new(),
                VerifyReport {
                    diagnostics: cx.diagnostics,
                    ..VerifyReport::default()
                },
            );
        }
        self.prepare();
        let root = &self.frozen.cap_policy.crate_name;
        let filter = match &cache {
            Cache::File(_) if !modular => "",
            Cache::File(_) => root,
            Cache::Crate(c) => c.crate_name(),
            Cache::Capture(_) => root,
        };
        let selection = match (&cache, modular) {
            (_, true) => UnitSelection::Modular(filter),
            (Cache::File(_), _) => UnitSelection::File(root),
            (Cache::Crate(_), _) => UnitSelection::Crate(filter),
            (Cache::Capture(_), _) if root.is_empty() => UnitSelection::File(root),
            (Cache::Capture(_), _) => UnitSelection::Crate(root),
        };
        let frozen = &self.frozen;
        let reusable = use_cache
            && matches!(frozen.view.program, Cow::Owned(_))
            && !crate::loop_replay::enabled();
        let mut declarations = (reusable
            && (!frozen.program.ifaces.is_empty()
                || !frozen.program.iface_impls.is_empty()
                || frozen
                    .program
                    .structs
                    .iter()
                    .any(|s| !s.invariants.is_empty())
                || !frozen.program.extern_fns.is_empty()))
        .then(|| cache.store(frozen, &frozen.options, modular, 1))
        .flatten()
        .map(|store| {
            let (key, context) = frozen.declaration_key(filter, modular);
            (store, key, context)
        });
        let mut cx = UnitCx::new(&self.frozen);
        cx.diagnostics = self.preparation_diags.clone();
        let hit = declarations.as_ref().is_some_and(|(store, key, context)| {
            store
                .get(key, context.as_bytes())
                .is_some_and(|entry| entry.payload == b"checked-items")
        });
        if !hit || !frozen.item_diags.is_empty() || !frozen.pal_violations.is_empty() {
            cx.emit_item_diags(filter);
        }
        let units = if cx.diagnostics.iter().any(|d| {
            matches!(
                d.code,
                "E_RECURSIVE_TYPE" | "E_HIR_DISAGREE" | "E_VERIFY_BUDGET"
            )
        }) {
            Vec::new()
        } else {
            if modular {
                cx.check_callback_effects(filter);
            }
            if !hit {
                cx.verify_iface_decls_and_bounds(filter);
                cx.verify_iface_impls_inner(filter, modular);
                cx.verify_extern_contracts(filter);
                if cx.diagnostics.is_empty()
                    && cx.warnings.is_empty()
                    && !frozen.options.used_z3()
                    && cx.fresh_queries.get() > 0
                {
                    if let Some((store, key, context)) = &mut declarations {
                        store.put(key, context.as_bytes(), [0; 3], b"checked-items");
                        store.commit();
                    }
                }
            }
            selection.select(&mut cx)
        };
        if !units.is_empty() {
            let bounds = frozen.stack_bounds();
            for unit in &units {
                let f = unit.declaration(frozen);
                let Some(&id) = frozen.call_graph.fn_scc_id.get(&fn_canonical_key(f)) else {
                    continue;
                };
                let bytes = bounds[id];
                let (code, limit) = if bytes > STACK_LIMIT_BYTES {
                    ("E_STACK_FRAME_LIMIT", "portable 7 MiB stack limit")
                } else if bytes > STACK_WARN_BYTES {
                    ("W_STACK_BOUND", "64 KiB stack warning threshold")
                } else {
                    continue;
                };
                let (usage, hint) = if frozen.call_graph.recursive_sccs.contains(&id) {
                    (
                        "estimated recursive stack usage",
                        "reduce the decreasing measure's upper bound or use iteration",
                    )
                } else {
                    (
                        "static stack frame",
                        "allocate large buffers on the heap with Vec or reduce fixed array size",
                    )
                };
                cx.emit_fn_diag(
                    f,
                    code,
                    &f.span,
                    format!("{usage} of `{}` (~{bytes} bytes) exceeds {limit}", f.name),
                    None,
                    hint.into(),
                );
            }
        }
        if !frozen.call_graph.recursive_sccs.is_empty() {
            let unbounded = frozen.call_graph.stack_assumptions(&frozen.items);
            for unit in &units {
                let f = unit.declaration(frozen);
                if unbounded.contains(&fn_canonical_key(f)) {
                    cx.emit_fn_diag(
                        f,
                        "W_STACK_BOUND",
                        &f.span,
                        format!(
                            "recursion in `{}` relies on the runtime stack bound",
                            f.name
                        ),
                        None,
                        "bound the decreasing measure to 256 or less, or use iteration".into(),
                    );
                }
            }
        }
        let mut names = Vec::new();
        let mut report = VerifyReport {
            total_functions: units.len(),
            fresh_queries: cx.fresh_queries.get(),
            diagnostics: cx.diagnostics,
            warnings: cx.warnings,
            ..VerifyReport::default()
        };
        let mode = |options: ProofOptions| ProofMode {
            store: reusable
                .then(|| cache.store(frozen, &options, modular, units.len()))
                .flatten(),
            environment: frozen.environment(&options),
            capture: reusable && matches!(cache, Cache::Capture(_)) && options.is_default(),
            options,
        };
        let strict =
            (reusable && !frozen.options.is_default()).then(|| mode(ProofOptions::default()));
        let mut requested = mode(frozen.options.clone());
        let groups = frozen.proof_groups(units);
        let weights: Vec<_> = groups.iter().map(|group| group.weight).collect();
        let mut outcomes: Vec<_> = scheduler
            .map(&weights, |i| {
                frozen.verify_group(&groups[i], &requested, strict.as_ref())
            })
            .into_iter()
            .flatten()
            .collect();
        outcomes.sort_by_key(|outcome| outcome.key.order);
        assert_eq!(outcomes.len(), report.total_functions);
        for (index, outcome) in outcomes.into_iter().enumerate() {
            assert_eq!(index, outcome.key.order);
            let f = outcome.key.unit.declaration(frozen);
            if let (Cache::Capture(bundles), Some(plan)) = (&mut cache, &outcome.plan) {
                bundles.entry(f.crate_name.clone()).or_default().put(
                    &outcome.key.digest,
                    outcome.key.dependencies.as_bytes(),
                    outcome.counts,
                    plan.as_bytes(),
                );
            }
            if let (Some(store), Some(plan)) = (&mut requested.store, &outcome.plan) {
                store.put(
                    &outcome.key.digest,
                    outcome.key.dependencies.as_bytes(),
                    outcome.counts,
                    plan.as_bytes(),
                );
            }
            report
                .proof_hashes
                .insert(fn_canonical_key(f), outcome.key.digest.clone());
            if !modular && !f.crate_name.is_empty() {
                report
                    .proof_hashes
                    .entry(f.name.clone())
                    .or_insert(outcome.key.digest);
            }
            self.fallbacks += outcome.fallbacks;
            report.runtime_checks.extend(outcome.runtime_checks);
            report.proven_obligations += outcome.counts[0];
            report.eliminated_bounds_checks += outcome.counts[1];
            report.eliminated_div_checks += outcome.counts[2];
            report.fresh_queries += outcome.fresh_queries;
            report.cached_hits += usize::from(outcome.cached);
            if modular && outcome.diagnostics.is_empty() {
                names.push(f.name.clone());
            }
            report.diagnostics.extend(outcome.diagnostics);
        }
        if let Some(store) = &mut requested.store {
            store.commit();
            if let Cache::File(Some(file)) = cache {
                let _ = file.save();
            }
        }
        let mut effects = BTreeSet::new();
        let mut seen = BTreeSet::new();
        report.diagnostics.retain(|d| {
            if let Some(effect) = d.effect() {
                return effects.insert((
                    d.owner_crate.clone(),
                    d.function.clone(),
                    effect.to_owned(),
                ));
            }
            d.code != "E_PRECOND_FAIL"
                || seen.insert((
                    d.code,
                    d.owner_crate.clone(),
                    d.function.clone(),
                    d.span.file_id,
                    d.line,
                    d.col,
                    d.message.clone(),
                ))
        });
        (names, report)
    }
}

#[test]
fn frozen_is_sync_and_outcomes_are_send() {
    fn assert_sync<T: Sync>() {}
    fn assert_send<T: Send>() {}
    assert_sync::<Frozen<'_>>();
    assert_send::<Outcome>();
}

#[test]
fn stack_limit_reserves_headroom_and_counts_recursive_frames() {
    use crate::tests_wave314::{error, passes};
    passes("fn f(){let a=[0;917504];}");
    for n in [917505, 1046000] {
        let d = error(&format!("fn f(){{let a=[0;{n}];}}"), "E_STACK_FRAME_LIMIT");
        assert!(d.message.contains("7 MiB"));
    }
    let src = "fn f(n:i64)->i64 req 0<=n && n<=200 dec n {
        let a=[0;10240]; if n==0 {ret a[0];} ret f(n-1);
    }";
    for example in [
        src.to_owned(),
        src.replace("n<=200", "201>n"),
        format!("const K:i64=200; {}", src.replace("n<=200", "n<=K")),
    ] {
        let d = error(&example, "E_STACK_FRAME_LIMIT");
        assert!(d.message.contains(&format!("~{} bytes", 201 * (81920 + 8))));
    }
    passes(&src.replace("n<=200", "n<=88"));
    error(&src.replace("n<=200", "n<=89"), "E_STACK_FRAME_LIMIT");
    passes(&src.replace(" && n<=200", ""));
}
