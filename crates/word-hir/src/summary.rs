use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::{
    DropDecl, DropInfo, Expr, ExprKind, FnDecl, Ownership, Param, Program, Stmt, StmtKind, Type,
};

use crate::alias::SliceAliases;
use crate::flow::{drop_frees_memory, scan_param_frees, FreeFacts, Signatures};
use crate::memory::{MemoryFlow, MemorySource};
use crate::types::TypeTables;

use crate::const_eval::ConstTable;
use crate::ids::{canonical_key, DefTable};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum RoReturn {
    #[default]
    None,
    Whole,
    StructFields(BTreeSet<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum RoWrite {
    #[default]
    None,
    Whole,
    StructFields(BTreeSet<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FnSummary {
    pub canonical_key: String,
    pub ret_ro: RoReturn,
    pub param_ro_writes: BTreeMap<usize, RoWrite>,
    pub frees_params: BTreeSet<usize>,
    pub frees_param_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub explicit_frees: BTreeSet<usize>,
    pub replaces_params: BTreeSet<usize>,
    pub param_stores: BTreeMap<(usize, String), BTreeSet<usize>>,
    pub returns_params: BTreeSet<usize>,
    pub mutates_params: BTreeSet<usize>,
    pub memory: MemoryFlow,
    pub direct_effects: BTreeSet<String>,
    pub transitive_effects: BTreeSet<String>,
    pub in_recursive_scc: bool,
    pub scc_members: BTreeSet<String>,
}

impl FnSummary {
    fn join_facts(&mut self, facts: FreeFacts) {
        self.frees_params.extend(facts.frees);
        for (pi, fields) in &facts.frees_fields {
            merge_freed_fields_entry(&mut self.frees_param_fields, *pi, fields);
        }
        self.explicit_frees.extend(facts.explicit);
        for (dst, srcs) in facts.param_stores {
            self.param_stores.entry(dst).or_default().extend(srcs);
        }
        self.returns_params.extend(facts.ret_params);
        self.memory.join(facts.memory);
    }

    fn join(&mut self, other: FnSummary) {
        merge_ro_return(&mut self.ret_ro, other.ret_ro);
        for (pi, write) in other.param_ro_writes {
            merge_ro_write(self.param_ro_writes.entry(pi).or_default(), write);
        }
        self.join_facts(FreeFacts {
            frees: other.frees_params,
            frees_fields: other.frees_param_fields,
            explicit: other.explicit_frees,
            unreplaced: BTreeSet::new(),
            param_stores: other.param_stores,
            ret_params: other.returns_params,
            memory: other.memory,
        });
        self.mutates_params.extend(other.mutates_params);
        self.direct_effects.extend(other.direct_effects);
        self.transitive_effects.extend(other.transitive_effects);
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let Self {
            canonical_key,
            ret_ro,
            param_ro_writes,
            frees_params,
            frees_param_fields,
            explicit_frees,
            replaces_params,
            param_stores,
            returns_params,
            mutates_params,
            memory,
            direct_effects,
            transitive_effects,
            in_recursive_scc,
            scc_members,
        } = self;
        let mut out = Vec::new();
        push_str(&mut out, canonical_key);
        match ret_ro {
            RoReturn::None => out.push(0),
            RoReturn::Whole => out.push(1),
            RoReturn::StructFields(fs) => {
                out.push(2);
                push_usize(&mut out, fs.len());
                for f in fs {
                    push_str(&mut out, f);
                }
            }
        }
        push_usize(&mut out, param_ro_writes.len());
        for (idx, w) in param_ro_writes {
            push_usize(&mut out, *idx);
            match w {
                RoWrite::None => out.push(0),
                RoWrite::Whole => out.push(1),
                RoWrite::StructFields(fs) => {
                    out.push(2);
                    push_usize(&mut out, fs.len());
                    for f in fs {
                        push_str(&mut out, f);
                    }
                }
            }
        }
        push_usize_set(&mut out, frees_params);
        push_usize(&mut out, frees_param_fields.len());
        for (idx, fs) in frees_param_fields {
            push_usize(&mut out, *idx);
            match fs {
                None => out.push(0),
                Some(set) => {
                    out.push(1);
                    push_str_set(&mut out, set);
                }
            }
        }
        push_usize_set(&mut out, explicit_frees);
        push_usize_set(&mut out, replaces_params);
        push_usize(&mut out, param_stores.len());
        for ((dst, fld), srcs) in param_stores {
            push_usize(&mut out, *dst);
            push_str(&mut out, fld);
            push_usize_set(&mut out, srcs);
        }
        push_usize_set(&mut out, returns_params);
        push_usize_set(&mut out, mutates_params);
        push_memory(&mut out, memory);
        push_str_set(&mut out, direct_effects);
        push_str_set(&mut out, transitive_effects);
        out.push(if *in_recursive_scc { 1 } else { 0 });
        push_str_set(&mut out, scc_members);
        out
    }
}

fn push_usize(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&(v as u64).to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_usize(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn push_usize_set(out: &mut Vec<u8>, set: &BTreeSet<usize>) {
    push_usize(out, set.len());
    for v in set {
        push_usize(out, *v);
    }
}

fn push_sources(out: &mut Vec<u8>, set: &BTreeSet<MemorySource>) {
    push_usize(out, set.len());
    for src in set {
        let (tag, i) = match src {
            MemorySource::Param(i) => (0, i),
            MemorySource::Memory(i) => (1, i),
        };
        out.push(tag);
        push_usize(out, *i);
    }
}

fn push_memory(out: &mut Vec<u8>, memory: &MemoryFlow) {
    let MemoryFlow {
        frees,
        explicit_frees,
        returns,
        result,
        stores,
        loads,
    } = memory;
    push_usize_set(out, frees);
    push_usize_set(out, explicit_frees);
    push_usize_set(out, returns);
    push_sources(out, result);
    push_usize(out, stores.len());
    for (dst, srcs) in stores {
        push_usize(out, *dst);
        push_sources(out, srcs);
    }
    push_usize(out, loads.len());
    for ((dst, fld), srcs) in loads {
        push_usize(out, *dst);
        push_str(out, fld);
        push_usize_set(out, srcs);
    }
}

fn push_str_set(out: &mut Vec<u8>, set: &BTreeSet<String>) {
    push_usize(out, set.len());
    for s in set {
        push_str(out, s);
    }
}

#[derive(Debug, Clone, Default)]
pub struct SummaryStore {
    pub by_key: BTreeMap<String, FnSummary>,
    pub name_to_key: BTreeMap<String, String>,
}

impl SummaryStore {
    pub fn get_for_callee(&self, caller_crate: &str, callee: &str) -> Option<&FnSummary> {
        if !callee.contains("::") && !caller_crate.is_empty() {
            let same = format!("{}::{}", caller_crate, callee);
            if let Some(s) = self.by_key.get(&same) {
                return Some(s);
            }
        }
        if let Some(k) = self.name_to_key.get(callee) {
            return self.by_key.get(k);
        }
        self.by_key.get(callee)
    }

    pub fn compute(program: &Program, _defs: &DefTable, _consts: &ConstTable) -> Self {
        let mut store = Self::default();
        let types = TypeTables::new(program);
        for f in &program.functions {
            let key = canonical_key(&f.crate_name, &f.name);
            store.name_to_key.insert(key.clone(), key.clone());
            store
                .name_to_key
                .entry(f.name.clone())
                .or_insert_with(|| key.clone());
            let mut sum = FnSummary {
                canonical_key: key.clone(),
                ..FnSummary::default()
            };
            for eff in &f.effects {
                sum.direct_effects.insert(eff.clone());
                sum.transitive_effects.insert(eff.clone());
            }
            let is_opaque_stub =
                f.body.is_empty() && (!f.crate_name.is_empty() || !matches!(f.ret_ty, Type::Unit));
            if is_opaque_stub {
                match &f.ret_ty {
                    Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) | Type::Enum(_) => {
                        if types.may_contain_slice(&f.ret_ty) {
                            sum.ret_ro = RoReturn::Whole;
                        }
                    }
                    Type::Struct(sn) | Type::Generic { name: sn, .. }
                        if types.struct_fields.contains_key(sn) =>
                    {
                        match types.struct_slice_paths(sn) {
                            Some(sf) if !sf.is_empty() => {
                                sum.ret_ro = RoReturn::StructFields((*sf).clone())
                            }
                            Some(_) => {}
                            None => sum.ret_ro = RoReturn::Whole,
                        }
                    }
                    Type::Generic { name: en, .. } if types.enum_payloads.contains_key(en) => {
                        if types.may_contain_slice(&f.ret_ty) {
                            sum.ret_ro = RoReturn::Whole;
                        }
                    }
                    Type::Generic { .. } => {
                        sum.ret_ro = RoReturn::Whole;
                    }
                    _ => {}
                }
                for (i, p) in f.params.iter().enumerate() {
                    if p.ownership != Ownership::View {
                        match &p.ty {
                            Type::Struct(sn) | Type::Generic { name: sn, .. }
                                if types.struct_fields.contains_key(sn) =>
                            {
                                match types.struct_slice_paths(sn) {
                                    Some(sf) if !sf.is_empty() => {
                                        sum.param_ro_writes
                                            .insert(i, RoWrite::StructFields((*sf).clone()));
                                    }
                                    Some(_) => {}
                                    None => {
                                        sum.param_ro_writes.insert(i, RoWrite::Whole);
                                    }
                                }
                            }
                            Type::Slice(_) | Type::Array(_, _) | Type::NamedArray(_, _) => {
                                sum.param_ro_writes.insert(i, RoWrite::Whole);
                            }
                            _ => {}
                        }
                    }
                }
                if !f.crate_name.is_empty()
                    && f.effects.iter().any(|e| e == "mem" || e == "raw_mem")
                {
                    sum.memory = opaque_memory(f);
                    for (i, p) in f.params.iter().enumerate() {
                        if matches!(p.ty, Type::I64) {
                            sum.frees_params.insert(i);
                            sum.frees_param_fields.insert(i, None);
                            sum.explicit_frees.insert(i);
                        }
                    }
                }
            }
            match store.by_key.entry(key) {
                Entry::Vacant(slot) => {
                    slot.insert(sum);
                }
                Entry::Occupied(slot) => slot.into_mut().join(sum),
            }
        }

        let mut drops: BTreeMap<String, Vec<&DropDecl>> = BTreeMap::new();
        for d in &program.drops {
            let dkey = drop_node_key(&canonical_key(&d.crate_name, &d.type_name));
            store
                .name_to_key
                .entry(dkey.clone())
                .or_insert_with(|| dkey.clone());
            store
                .by_key
                .entry(dkey.clone())
                .or_insert_with(|| FnSummary {
                    canonical_key: dkey.clone(),
                    ..FnSummary::default()
                });
            drops.entry(dkey).or_default().push(d);
        }

        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (dkey, decls) in &drops {
            for d in decls {
                let mut callees = BTreeSet::new();
                let mut body_effects: BTreeSet<String> = d.effects.iter().cloned().collect();
                CallScope::new(&d.crate_name, &store.name_to_key).block(
                    &d.body,
                    &mut callees,
                    &mut body_effects,
                );
                collect_stmt_drop_nodes(
                    &d.body,
                    &d.crate_name,
                    &types,
                    &mut HashSet::new(),
                    &mut callees,
                );
                if let Some(sum) = store.by_key.get_mut(dkey) {
                    sum.direct_effects.extend(body_effects.iter().cloned());
                    sum.transitive_effects.extend(body_effects);
                }
                adj.entry(dkey.clone()).or_default().extend(callees);
            }
        }
        for f in &program.functions {
            let caller = canonical_key(&f.crate_name, &f.name);
            let mut callees = BTreeSet::new();
            let mut body_effects = BTreeSet::new();
            let mut scope = CallScope::new(&f.crate_name, &store.name_to_key);
            for p in &f.params {
                if let Type::TypeParam(name) = &p.ty {
                    let mut invocation = Invocation::default();
                    for signature in f
                        .type_bounds
                        .iter()
                        .filter(|(n, _)| n == name)
                        .flat_map(|(_, bs)| bs)
                        .filter_map(word_ast::Bound::callable)
                    {
                        invocation
                            .effects
                            .extend(signature.allowed_effects.iter().cloned());
                    }
                    scope.locals.push((&p.name, invocation));
                }
            }
            scope.block(&f.body, &mut callees, &mut body_effects);
            collect_implicit_drop_effects(f, &types.drop_info, &mut body_effects);
            collect_fn_drop_nodes(f, &types, &mut callees);
            if let Some(sum) = store.by_key.get_mut(&caller) {
                sum.direct_effects.extend(body_effects.iter().cloned());
                sum.transitive_effects.extend(body_effects);
            }
            adj.entry(caller).or_default().extend(callees);
        }

        let sccs = compute_sccs(&adj);
        for scc in &sccs {
            let recursive = scc.len() > 1
                || scc
                    .iter()
                    .next()
                    .is_some_and(|n| adj.get(n).is_some_and(|es| es.contains(n)));
            if recursive {
                for n in scc {
                    if let Some(sum) = store.by_key.get_mut(n) {
                        sum.in_recursive_scc = true;
                        sum.scc_members = scc.clone();
                    }
                }
            }
        }

        let mut fn_by_key: HashMap<String, Vec<&FnDecl>> =
            HashMap::with_capacity(program.functions.len());
        let mut fn_ret_tys: HashMap<String, Type> = HashMap::with_capacity(program.functions.len());
        for f in &program.functions {
            let k = canonical_key(&f.crate_name, &f.name);
            fn_by_key.entry(k.clone()).or_default().push(f);
            fn_ret_tys.entry(k).or_insert_with(|| f.ret_ty.clone());
        }
        for e in &program.extern_fns {
            let k = canonical_key(&e.crate_name, &e.name);
            fn_ret_tys.entry(k).or_insert_with(|| e.ret_ty.clone());
        }

        let sigs = Signatures {
            fns: &fn_by_key,
            ret_tys: &fn_ret_tys,
            name_to_key: &store.name_to_key,
        };
        let mut unreplaced: HashMap<&str, BTreeSet<usize>> = HashMap::new();
        for scc in &sccs {
            let mut scc_fns: Vec<(&str, &FnDecl)> = Vec::new();
            let mut scc_keys: Vec<&str> = Vec::new();
            for node in scc {
                scc_keys.push(node.as_str());
                if let Some(fs) = fn_by_key.get(node) {
                    for &f in fs {
                        scc_fns.push((node.as_str(), f));
                    }
                }
            }
            loop {
                let mut changed = false;
                for &node in &scc_keys {
                    if let Some(callees) = adj.get(node) {
                        let mut next_effects = store.by_key[node].transitive_effects.clone();
                        for c in callees {
                            if let Some(csum) = store.by_key.get(c) {
                                next_effects.extend(csum.transitive_effects.iter().cloned());
                            }
                        }
                        if next_effects != store.by_key[node].transitive_effects {
                            store.by_key.get_mut(node).unwrap().transitive_effects = next_effects;
                            changed = true;
                        }
                    }
                }
                for &node in &scc_keys {
                    for d in drops.get(node).into_iter().flatten() {
                        if drop_frees_memory(d, &types, &sigs, &store.by_key) {
                            changed |= store.by_key.get_mut(node).unwrap().memory.frees.insert(0);
                        }
                    }
                }
                for &(caller, f) in &scc_fns {
                    let facts = scan_param_frees(f, &types, &sigs, &store.by_key);
                    let kept = unreplaced.entry(caller).or_default();
                    kept.extend(facts.unreplaced.iter().copied());
                    let mutates = scan_param_mutations(f, sigs.name_to_key, &store.by_key);
                    let by_reference = |i: &usize| {
                        fn_by_key[caller].iter().all(|d| {
                            d.params
                                .get(*i)
                                .is_some_and(|p| p.ownership == Ownership::Inout)
                        })
                    };
                    let entry = store.by_key.get_mut(caller).unwrap();
                    let before = entry.clone();
                    entry.join_facts(facts);
                    entry.mutates_params.extend(mutates);
                    entry.replaces_params = entry
                        .frees_params
                        .iter()
                        .copied()
                        .filter(|i| by_reference(i) && !kept.contains(i))
                        .collect();
                    changed |= *entry != before;

                    let (ret_ro, param_writes) =
                        scan_ro_summary(f, &types, &fn_ret_tys, sigs.name_to_key, &store.by_key);
                    let cur = store.by_key.get_mut(caller).unwrap();
                    if merge_ro_return(&mut cur.ret_ro, ret_ro) {
                        changed = true;
                    }
                    for (pidx, pw) in param_writes {
                        let slot = cur.param_ro_writes.entry(pidx).or_default();
                        if merge_ro_write(slot, pw) {
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        store
    }
}

fn opaque_memory(f: &FnDecl) -> MemoryFlow {
    let all =
        || (0..f.params.len()).flat_map(|i| [MemorySource::Param(i), MemorySource::Memory(i)]);
    let raw = |p: &Param| p.ty == Type::I64;
    MemoryFlow {
        frees: (0..f.params.len()).filter(|&i| raw(&f.params[i])).collect(),
        explicit_frees: (0..f.params.len()).filter(|&i| raw(&f.params[i])).collect(),
        returns: (0..f.params.len()).collect(),
        result: all().collect(),
        stores: (0..f.params.len())
            .filter(|&i| f.params[i].ownership != Ownership::View)
            .map(|i| (i, all().collect()))
            .collect(),
        loads: BTreeMap::new(),
    }
}

fn merge_ro_return(dst: &mut RoReturn, src: RoReturn) -> bool {
    match (dst, src) {
        (_, RoReturn::None) => false,
        (RoReturn::Whole, _) => false,
        (d, RoReturn::Whole) => {
            *d = RoReturn::Whole;
            true
        }
        (d @ RoReturn::None, RoReturn::StructFields(sf)) if !sf.is_empty() => {
            *d = RoReturn::StructFields(sf);
            true
        }
        (d, RoReturn::StructFields(sf)) => {
            let RoReturn::StructFields(df) = d else {
                return false;
            };
            let before = df.len();
            df.extend(sf);
            let grown = df.len() != before;
            if df.len() > MAX_RO_FIELDS {
                *d = RoReturn::Whole;
            }
            grown
        }
    }
}

fn merge_ro_write(dst: &mut RoWrite, src: RoWrite) -> bool {
    match (dst, src) {
        (_, RoWrite::None) => false,
        (RoWrite::Whole, _) => false,
        (d, RoWrite::Whole) => {
            *d = RoWrite::Whole;
            true
        }
        (d @ RoWrite::None, RoWrite::StructFields(sf)) if !sf.is_empty() => {
            *d = RoWrite::StructFields(sf);
            true
        }
        (d, RoWrite::StructFields(sf)) => {
            let RoWrite::StructFields(df) = d else {
                return false;
            };
            let before = df.len();
            df.extend(sf);
            let grown = df.len() != before;
            if df.len() > MAX_RO_FIELDS {
                *d = RoWrite::Whole;
            }
            grown
        }
    }
}

pub(crate) fn resolve_callee_key(
    caller_crate: &str,
    callee: &str,
    name_to_key: &BTreeMap<String, String>,
) -> Option<String> {
    if !callee.contains("::") && !caller_crate.is_empty() {
        let same = format!("{}::{}", caller_crate, callee);
        if name_to_key.contains_key(&same) {
            return Some(same);
        }
    }
    name_to_key.get(callee).cloned()
}

#[derive(Default)]
struct Invocation {
    callees: BTreeSet<String>,
    effects: BTreeSet<String>,
}

struct CallScope<'a> {
    crate_name: &'a str,
    name_to_key: &'a BTreeMap<String, String>,
    locals: Vec<(&'a str, Invocation)>,
}

impl<'a> CallScope<'a> {
    fn new(crate_name: &'a str, name_to_key: &'a BTreeMap<String, String>) -> Self {
        Self {
            crate_name,
            name_to_key,
            locals: Vec::new(),
        }
    }

    fn local(&self, name: &str) -> Option<&Invocation> {
        self.locals
            .iter()
            .rev()
            .find(|(n, _)| *n == name)
            .map(|(_, invocation)| invocation)
    }

    fn closure(
        &mut self,
        c: &'a word_ast::ClosureExpr,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        for p in &c.params {
            self.locals.push((&p.name, Invocation::default()));
        }
        match &c.body {
            word_ast::ClosureBody::Expr(e) => self.expr(e, callees, effects),
            word_ast::ClosureBody::Block(body) => self.block(body, callees, effects),
        }
        self.locals.truncate(mark);
    }

    fn arm(
        &mut self,
        arm: &'a word_ast::MatchArm,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        if let Some(binding) = &arm.binding {
            self.locals.push((binding, Invocation::default()));
        }
        self.block(&arm.body, callees, effects);
        self.locals.truncate(mark);
    }

    fn block(
        &mut self,
        stmts: &'a [Stmt],
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        for s in stmts {
            match &s.kind {
                StmtKind::GhostLet { .. } => {}
                StmtKind::Let { name, value, .. } if matches!(value.kind, ExprKind::Closure(_)) => {
                    let mut invocation = Invocation::default();
                    self.expr(value, &mut invocation.callees, &mut invocation.effects);
                    self.locals.push((name, invocation));
                    continue;
                }
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => {
                    self.expr(value, callees, effects);
                }
                StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index, callees, effects);
                    self.expr(value, callees, effects);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, callees, effects);
                    self.block(then_body, callees, effects);
                    self.block(else_body, callees, effects);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.block(test_prefix, callees, effects);
                    self.expr(cond, callees, effects);
                    self.block(body, callees, effects);
                }
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    self.expr(scrutinee, callees, effects);
                    for a in arms {
                        self.arm(a, callees, effects);
                    }
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
            if let StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } = &s.kind {
                if self.local(name).is_some() {
                    self.locals.push((name, Invocation::default()));
                }
            }
        }
        self.locals.truncate(mark);
    }

    fn expr(
        &mut self,
        e: &'a Expr,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        match &e.kind {
            ExprKind::Closure(c) => self.closure(c, callees, effects),
            ExprKind::Call { callee, args, .. } => {
                if let Some(local) = self.local(callee) {
                    callees.extend(local.callees.iter().cloned());
                    effects.extend(local.effects.iter().cloned());
                } else {
                    collect_intrinsic_effects(callee, effects);
                    if callee == "thread.spawn" {
                        if let Some(Expr {
                            kind: ExprKind::Var(target),
                            ..
                        }) = args.first()
                        {
                            if let Some(k) =
                                resolve_callee_key(self.crate_name, target, self.name_to_key)
                            {
                                callees.insert(k);
                            }
                        }
                    }
                    if let Some(k) = resolve_callee_key(self.crate_name, callee, self.name_to_key) {
                        callees.insert(k);
                    }
                }
                for a in args {
                    if let ExprKind::Var(name) = &a.kind {
                        if let Some(local) = self.local(name) {
                            callees.extend(local.callees.iter().cloned());
                            effects.extend(local.effects.iter().cloned());
                        }
                    }
                    self.expr(a, callees, effects);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver, callees, effects);
                for a in args {
                    self.expr(a, callees, effects);
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(_, l, r) = &cur.kind {
                    rights.push(r.as_ref());
                    cur = l;
                }
                self.expr(cur, callees, effects);
                for r in rights.into_iter().rev() {
                    self.expr(r, callees, effects);
                }
            }
            ExprKind::Index(l, r) => {
                self.expr(l, callees, effects);
                self.expr(r, callees, effects);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.expr(x, callees, effects);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.expr(x, callees, effects);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.expr(v, callees, effects);
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.expr(p, callees, effects);
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond, callees, effects);
                self.block(then_body, callees, effects);
                self.block(else_body, callees, effects);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee, callees, effects);
                for a in arms {
                    self.arm(a, callees, effects);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn collect_intrinsic_effects(callee: &str, effects: &mut BTreeSet<String>) {
    if let Some(required) = word_ast::synchronization_effects(callee) {
        effects.extend(required.iter().map(|e| e.to_string()));
    } else if let Some(effect) = intrinsic_effect(callee) {
        effects.insert(effect.to_owned());
        if callee == "mem.realloc" {
            effects.insert("raw_mem".into());
        }
    }
}

fn intrinsic_effect(callee: &str) -> Option<&'static str> {
    if callee.starts_with("io.") {
        Some("io")
    } else if callee.starts_with("fs.") {
        Some("fs")
    } else if callee.starts_with("net.") {
        Some("net")
    } else if callee.starts_with("os.") {
        Some("os")
    } else if callee.starts_with("hw.") {
        Some("hw")
    } else if matches!(
        callee,
        "mem.alloc" | "mem.realloc" | "mem.free" | "slice.store_u8" | "slice.set"
    ) {
        Some("mem")
    } else if matches!(
        callee,
        "mem.put" | "mem.take" | "mem.copy" | "mem.slice" | "mem.place"
    ) {
        Some("raw_mem")
    } else {
        None
    }
}

fn compute_sccs(adj: &BTreeMap<String, BTreeSet<String>>) -> Vec<BTreeSet<String>> {
    struct Frame {
        v: String,
        neighbors: Vec<String>,
        pos: usize,
    }
    let mut idx = 0usize;
    let mut indices: HashMap<String, usize> = HashMap::new();
    let mut lowlink: HashMap<String, usize> = HashMap::new();
    let mut on_stack: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut out: Vec<BTreeSet<String>> = Vec::new();

    for start in adj.keys() {
        if indices.contains_key(start) {
            continue;
        }
        let mut call_stack: Vec<Frame> = Vec::new();
        let enter = |v: String,
                     adj: &BTreeMap<String, BTreeSet<String>>,
                     idx: &mut usize,
                     indices: &mut HashMap<String, usize>,
                     lowlink: &mut HashMap<String, usize>,
                     on_stack: &mut BTreeSet<String>,
                     stack: &mut Vec<String>,
                     call_stack: &mut Vec<Frame>| {
            let vi = *idx;
            *idx += 1;
            indices.insert(v.clone(), vi);
            lowlink.insert(v.clone(), vi);
            stack.push(v.clone());
            on_stack.insert(v.clone());
            let neighbors: Vec<String> = adj
                .get(&v)
                .map(|ws| {
                    ws.iter()
                        .filter(|w| adj.contains_key(*w))
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            call_stack.push(Frame {
                v,
                neighbors,
                pos: 0,
            });
        };
        enter(
            start.clone(),
            adj,
            &mut idx,
            &mut indices,
            &mut lowlink,
            &mut on_stack,
            &mut stack,
            &mut call_stack,
        );
        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.neighbors.len() {
                let w = frame.neighbors[frame.pos].clone();
                frame.pos += 1;
                if !indices.contains_key(&w) {
                    enter(
                        w,
                        adj,
                        &mut idx,
                        &mut indices,
                        &mut lowlink,
                        &mut on_stack,
                        &mut stack,
                        &mut call_stack,
                    );
                } else if on_stack.contains(&w) {
                    let iw = indices[&w];
                    let lv = lowlink.get_mut(&frame.v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            } else {
                let done = call_stack.pop().unwrap();
                let lv = lowlink[&done.v];
                if lv == indices[&done.v] {
                    let mut comp = BTreeSet::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.insert(w.clone());
                        if w == done.v {
                            break;
                        }
                    }
                    out.push(comp);
                }
                if let Some(parent) = call_stack.last() {
                    let plv = lowlink.get_mut(&parent.v).unwrap();
                    if lv < *plv {
                        *plv = lv;
                    }
                }
            }
        }
    }
    out
}

pub(crate) fn drop_node_key(type_key: &str) -> String {
    format!("drop${}", type_key.replace("::", "$"))
}

fn collect_fn_drop_nodes(f: &FnDecl, types: &TypeTables, out: &mut BTreeSet<String>) {
    let seen = &mut HashSet::new();
    for p in &f.params {
        if p.ownership != Ownership::View && !var_trivially_returned(&f.body, &p.name) {
            types.collect_drop_nodes(&p.ty, &f.crate_name, seen, out);
        }
    }
    collect_stmt_drop_nodes(&f.body, &f.crate_name, types, seen, out);
}

fn collect_stmt_drop_nodes(
    stmts: &[Stmt],
    crate_name: &str,
    types: &TypeTables,
    seen: &mut HashSet<String>,
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                types.collect_drop_nodes(ty, crate_name, seen, out);
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                types.collect_drop_nodes(ty, crate_name, seen, out);
                collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_nodes(index, crate_name, types, seen, out);
                collect_expr_drop_nodes(value, crate_name, types, seen, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_drop_nodes(cond, crate_name, types, seen, out);
                collect_stmt_drop_nodes(then_body, crate_name, types, seen, out);
                collect_stmt_drop_nodes(else_body, crate_name, types, seen, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
                for a in arms {
                    collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_drop_nodes(test_prefix, crate_name, types, seen, out);
                collect_expr_drop_nodes(cond, crate_name, types, seen, out);
                collect_stmt_drop_nodes(body, crate_name, types, seen, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_nodes(
    e: &Expr,
    crate_name: &str,
    types: &TypeTables,
    seen: &mut HashSet<String>,
    out: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            types.collect_drop_nodes(&ty, crate_name, seen, out);
            for (_, v) in fields {
                collect_expr_drop_nodes(v, crate_name, types, seen, out);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic {
                    name: enum_name.clone(),
                    args: type_args.clone(),
                }
            };
            types.collect_drop_nodes(&ty, crate_name, seen, out);
            if let Some(p) = payload {
                collect_expr_drop_nodes(p, crate_name, types, seen, out);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_nodes(a, crate_name, types, seen, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_nodes(receiver, crate_name, types, seen, out);
            for a in args {
                collect_expr_drop_nodes(a, crate_name, types, seen, out);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            collect_expr_drop_nodes(cur, crate_name, types, seen, out);
            for r in rights.into_iter().rev() {
                collect_expr_drop_nodes(r, crate_name, types, seen, out);
            }
        }
        ExprKind::Index(l, r) => {
            collect_expr_drop_nodes(l, crate_name, types, seen, out);
            collect_expr_drop_nodes(r, crate_name, types, seen, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_nodes(x, crate_name, types, seen, out);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_drop_nodes(cond, crate_name, types, seen, out);
            collect_stmt_drop_nodes(then_body, crate_name, types, seen, out);
            collect_stmt_drop_nodes(else_body, crate_name, types, seen, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_nodes(scrutinee, crate_name, types, seen, out);
            for a in arms {
                collect_stmt_drop_nodes(&a.body, crate_name, types, seen, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn record_freed_field(
    map: &mut BTreeMap<usize, Option<BTreeSet<String>>>,
    pi: usize,
    field: Option<String>,
) {
    match field {
        None => {
            map.insert(pi, None);
        }
        Some(fld) if fld.is_empty() => {
            map.insert(pi, None);
        }
        Some(fld) => match map.get_mut(&pi) {
            Some(None) => {}
            Some(Some(set)) => {
                set.insert(fld);
            }
            None => {
                let mut set = BTreeSet::new();
                set.insert(fld);
                map.insert(pi, Some(set));
            }
        },
    }
}

fn merge_freed_fields_entry(
    dst: &mut BTreeMap<usize, Option<BTreeSet<String>>>,
    pi: usize,
    src: &Option<BTreeSet<String>>,
) {
    match src {
        None => {
            dst.insert(pi, None);
        }
        Some(fs) => {
            for f in fs {
                record_freed_field(dst, pi, Some(f.clone()));
            }
        }
    }
}

pub(crate) fn compose_field_path(base: &str, segs: &[String], rel: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    if !base.is_empty() {
        parts.push(base);
    }
    for s in segs {
        if !s.is_empty() {
            parts.push(s.as_str());
        }
    }
    if !rel.is_empty() {
        parts.push(rel);
    }
    parts.join(".")
}

fn scan_param_mutations(
    f: &FnDecl,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    if f.body.is_empty() {
        for (i, p) in f.params.iter().enumerate() {
            if p.ownership != Ownership::View && !p.ty.is_numeric() && p.ty != Type::Bool {
                out.insert(i);
            }
        }
        return out;
    }
    scan_stmts_mut(
        &f.body,
        &f.crate_name,
        &param_idx,
        name_to_key,
        summaries,
        &mut out,
    );
    out
}

fn scan_stmts_mut(
    stmts: &[Stmt],
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Assign { name, value } => {
                if let Some(&i) = param_idx.get(name.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                if let Some(&i) = param_idx.get(target.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                if let Some(&i) = param_idx.get(array.as_str()) {
                    out.insert(i);
                }
                scan_expr_mut(index, crate_name, param_idx, name_to_key, summaries, out);
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Let { value, .. } | StmtKind::Return(value) | StmtKind::Expr(value) => {
                scan_expr_mut(value, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(
                    then_body,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                scan_stmts_mut(
                    else_body,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                scan_stmts_mut(
                    test_prefix,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                scan_expr_mut(cond, crate_name, param_idx, name_to_key, summaries, out);
                scan_stmts_mut(body, crate_name, param_idx, name_to_key, summaries, out);
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                scan_expr_mut(
                    scrutinee,
                    crate_name,
                    param_idx,
                    name_to_key,
                    summaries,
                    out,
                );
                for a in arms {
                    scan_stmts_mut(&a.body, crate_name, param_idx, name_to_key, summaries, out);
                }
            }
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                if let Some(&i) = param_idx.get(var.as_str()) {
                    out.insert(i);
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

fn scan_expr_mut(
    e: &Expr,
    crate_name: &str,
    param_idx: &HashMap<&str, usize>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    out: &mut BTreeSet<usize>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if matches!(callee.as_str(), "slice.set" | "slice.store_u8") {
                if let Some(root) = args.first().and_then(root_var) {
                    if let Some(&i) = param_idx.get(root) {
                        out.insert(i);
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (ai, arg) in args.iter().enumerate() {
                        if csum.mutates_params.contains(&ai) {
                            if let Some(root) = root_var(arg) {
                                if let Some(&pi) = param_idx.get(root) {
                                    out.insert(pi);
                                }
                            }
                        }
                    }
                }
            } else if callee.starts_with("__iface::") {
                for arg in args {
                    if let Some(root) = root_var(arg) {
                        if let Some(&pi) = param_idx.get(root) {
                            out.insert(pi);
                        }
                    }
                }
            }
            for a in args {
                scan_expr_mut(a, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            scan_expr_mut(cur, crate_name, param_idx, name_to_key, summaries, out);
            for r in rights.into_iter().rev() {
                scan_expr_mut(r, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::Index(l, r) => {
            scan_expr_mut(l, crate_name, param_idx, name_to_key, summaries, out);
            scan_expr_mut(r, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_expr_mut(x, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_expr_mut(v, crate_name, param_idx, name_to_key, summaries, out);
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            scan_expr_mut(p, crate_name, param_idx, name_to_key, summaries, out);
        }
        _ => {}
    }
}

const MAX_RO_FIELD_DEPTH: usize = 16;
const MAX_RO_FIELDS: usize = 2048;

fn push_ro_field(
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    var: &str,
    path: String,
) {
    if path.is_empty() || path.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
        ro_vars.insert(var.to_string());
        return;
    }
    let held = ro_fields.entry(var.to_string()).or_default();
    if held.len() < MAX_RO_FIELDS {
        held.insert(path);
    } else if !held.contains(&path) {
        ro_vars.insert(var.to_string());
    }
}

fn extract_field_path(e: &Expr) -> Option<(String, Vec<String>)> {
    match &e.kind {
        ExprKind::Var(v) => Some((v.clone(), Vec::new())),
        ExprKind::FieldAccess(b, f) => {
            let (root, mut segs) = extract_field_path(b)?;
            segs.push(f.clone());
            Some((root, segs))
        }
        _ => None,
    }
}

fn scan_ro_summary(
    f: &FnDecl,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
) -> (RoReturn, BTreeMap<usize, RoWrite>) {
    let mut ro_vars = BTreeSet::new();
    let mut ro_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut aliases = SliceAliases::default();
    let mut var_tys: HashMap<String, Type> = HashMap::new();
    for p in &f.params {
        var_tys.insert(p.name.clone(), p.ty.clone());
        if p.ownership == Ownership::View {
            ro_vars.insert(p.name.clone());
            if let Type::Struct(sn) | Type::Generic { name: sn, .. } = &p.ty {
                if types.struct_fields.contains_key(sn) {
                    if let Some(sf) = types.struct_slice_paths(sn).filter(|sf| !sf.is_empty()) {
                        ro_fields.insert(p.name.clone(), (*sf).clone());
                    }
                }
            }
        }
    }
    let mut ret_ro = RoReturn::None;
    let mut param_writes: BTreeMap<usize, RoWrite> = BTreeMap::new();
    let param_idx: HashMap<&str, usize> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    loop {
        let prev_v = ro_vars.len();
        let prev_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        let prev_a = aliases.len();
        let prev_pw = param_writes.clone();
        let prev_rr = ret_ro.clone();
        scan_ro_stmts(
            &f.body,
            &f.crate_name,
            &f.ret_ty,
            &param_idx,
            types,
            fn_ret_tys,
            name_to_key,
            summaries,
            &mut var_tys,
            &mut ro_vars,
            &mut ro_fields,
            &mut aliases,
            &mut ret_ro,
            &mut param_writes,
        );
        let cur_ro: Vec<String> = ro_vars.iter().cloned().collect();
        for v in cur_ro {
            for peer in aliases.backing_peers(&v) {
                ro_vars.insert(peer.clone());
                if let Some(&pi) = param_idx.get(peer.as_str()) {
                    merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                }
            }
        }
        let cur_f: usize = ro_fields.values().map(BTreeSet::len).sum();
        let cur_a = aliases.len();
        if ro_vars.len() == prev_v
            && cur_f == prev_f
            && cur_a == prev_a
            && param_writes == prev_pw
            && ret_ro == prev_rr
        {
            break;
        }
    }
    (ret_ro, param_writes)
}

fn infer_ro_expr_ty(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
) -> Option<Type> {
    match &e.kind {
        ExprKind::Int(_) => Some(Type::I64),
        ExprKind::Float(_) => Some(Type::F64),
        ExprKind::Bool(_) => Some(Type::Bool),
        ExprKind::Str(_) => Some(Type::Slice(Box::new(Type::U8))),
        ExprKind::Unit => Some(Type::Unit),
        ExprKind::Cast(_, ty) => Some(ty.clone()),
        ExprKind::Var(v) => var_tys.get(v).cloned(),
        ExprKind::FieldAccess(base, field) => {
            let bty = infer_ro_expr_ty(base, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            types.field_ty(&bty, field, crate_name)
        }
        ExprKind::Index(base, _) => {
            let bty = infer_ro_expr_ty(base, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            match bty {
                Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                _ => None,
            }
        }
        ExprKind::StructLit {
            name,
            type_args,
            fields,
        } => Some(
            if type_args.is_empty() && word_ast::tuple_arity(name) == Some(fields.len()) {
                crate::types::inferred_tuple(
                    name,
                    fields
                        .iter()
                        .map(|(_, value)| {
                            infer_ro_expr_ty(
                                value,
                                crate_name,
                                var_tys,
                                types,
                                fn_ret_tys,
                                name_to_key,
                            )
                            .unwrap_or(Type::Infer)
                        })
                        .collect(),
                )
            } else if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            },
        ),
        ExprKind::ArrayLit(xs) => {
            let first = xs.first()?;
            let el = infer_ro_expr_ty(first, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            Some(Type::Array(Box::new(el), xs.len()))
        }
        ExprKind::ArrayRepeat(x, n) => {
            let el = infer_ro_expr_ty(x, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
            Some(Type::Array(Box::new(el), *n))
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.len" | "fmt.float_byte" => Some(Type::I64),
            "slice.load_u8" => Some(Type::U8),
            "slice.from_str" => Some(Type::Slice(Box::new(Type::U8))),
            "slice.from_array" => {
                let a0 = args.first()?;
                let bty =
                    infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
                match bty {
                    Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el) => {
                        Some(Type::Slice(el))
                    }
                    _ => None,
                }
            }
            "slice.sub" | "slice.subslice" => {
                let a0 = args.first()?;
                infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)
            }
            "slice.get" => {
                let a0 = args.first()?;
                let bty =
                    infer_ro_expr_ty(a0, crate_name, var_tys, types, fn_ret_tys, name_to_key)?;
                match bty {
                    Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _) => Some(*el),
                    _ => None,
                }
            }
            _ => {
                let ck = resolve_callee_key(crate_name, callee, name_to_key)?;
                fn_ret_tys.get(&ck).cloned()
            }
        },
        _ => None,
    }
}

fn expr_ty_cannot_hold_slice(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
) -> bool {
    if let Some(ty) = infer_ro_expr_ty(e, crate_name, var_tys, types, fn_ret_tys, name_to_key) {
        if !matches!(ty, Type::Infer | Type::TypeParam(_)) {
            return !types.may_contain_slice(&ty);
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn scan_ro_expr_calls(
    e: &Expr,
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    var_tys: &mut HashMap<String, Type>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    aliases: &mut SliceAliases,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                scan_ro_expr_calls(
                    a,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            if callee == "slice.set" && args.len() == 3 {
                let elem_is_scalar = expr_ty_cannot_hold_slice(
                    &args[2],
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                );
                if !elem_is_scalar {
                    let (rf, whole) = expr_ro_info(
                        &args[2],
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole || !rf.is_empty() {
                        apply_ro_write_to_arg(
                            &args[0],
                            &RoWrite::Whole,
                            param_idx,
                            ro_vars,
                            ro_fields,
                            param_writes,
                        );
                    }
                }
            } else if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                if let Some(csum) = summaries.get(&ck) {
                    for (&pidx, pw) in &csum.param_ro_writes {
                        if let Some(arg) = args.get(pidx) {
                            apply_ro_write_to_arg(
                                arg,
                                pw,
                                param_idx,
                                ro_vars,
                                ro_fields,
                                param_writes,
                            );
                        }
                    }
                }
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            scan_ro_expr_calls(
                receiver,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for a in args {
                scan_ro_expr_calls(
                    a,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            scan_ro_expr_calls(
                cur,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for r in rights.into_iter().rev() {
                scan_ro_expr_calls(
                    r,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::Index(l, r) => {
            scan_ro_expr_calls(
                l,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            scan_ro_expr_calls(
                r,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            scan_ro_expr_calls(
                x,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                scan_ro_expr_calls(
                    x,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                scan_ro_expr_calls(
                    v,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            scan_ro_expr_calls(
                p,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            scan_ro_expr_calls(
                cond,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            let mut then_tys = var_tys.clone();
            scan_ro_stmts(
                then_body,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                &mut then_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            let mut else_tys = var_tys.clone();
            scan_ro_stmts(
                else_body,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                &mut else_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            scan_ro_expr_calls(
                scrutinee,
                crate_name,
                ret_ty,
                param_idx,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                var_tys,
                ro_vars,
                ro_fields,
                aliases,
                ret_ro,
                param_writes,
            );
            for a in arms {
                let mut arm_tys = var_tys.clone();
                if let Some(ref b) = a.binding {
                    arm_tys.remove(b);
                }
                scan_ro_stmts(
                    &a.body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut arm_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
        }
        _ => {}
    }
}

fn apply_ro_write_to_arg(
    arg: &Expr,
    pw: &RoWrite,
    param_idx: &HashMap<&str, usize>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    if matches!(pw, RoWrite::None) {
        return;
    }
    if let Some((root, segs)) = extract_field_path(arg) {
        let prefix = segs.join(".");
        match pw {
            RoWrite::Whole => {
                if prefix.is_empty() {
                    ro_vars.insert(root.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                } else {
                    push_ro_field(ro_vars, ro_fields, &root, prefix.clone());
                    if let Some(&pi) = param_idx.get(root.as_str()) {
                        if prefix.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(prefix);
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(set),
                            );
                        }
                    }
                }
            }
            RoWrite::StructFields(fs) => {
                let mut prefixed = BTreeSet::new();
                let mut overflowed = false;
                for sub in fs {
                    let full = if prefix.is_empty() {
                        sub.clone()
                    } else {
                        format!("{}.{}", prefix, sub)
                    };
                    if full.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                        overflowed = true;
                        ro_vars.insert(root.clone());
                    } else {
                        push_ro_field(ro_vars, ro_fields, &root, full.clone());
                        prefixed.insert(full);
                    }
                }
                if let Some(&pi) = param_idx.get(root.as_str()) {
                    if overflowed {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    } else if !prefixed.is_empty() {
                        merge_ro_write(
                            param_writes.entry(pi).or_default(),
                            RoWrite::StructFields(prefixed),
                        );
                    }
                }
            }
            RoWrite::None => {}
        }
    } else if let Some(root) = root_var(arg) {
        ro_vars.insert(root.to_string());
        if let Some(&pi) = param_idx.get(root) {
            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_ro_stmts(
    stmts: &[Stmt],
    crate_name: &str,
    ret_ty: &Type,
    param_idx: &HashMap<&str, usize>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    var_tys: &mut HashMap<String, Type>,
    ro_vars: &mut BTreeSet<String>,
    ro_fields: &mut BTreeMap<String, BTreeSet<String>>,
    aliases: &mut SliceAliases,
    ret_ro: &mut RoReturn,
    param_writes: &mut BTreeMap<usize, RoWrite>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => {
                scan_ro_expr_calls(
                    value,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let resolved_ty = if *ty != Type::Infer {
                    Some(ty.clone())
                } else {
                    infer_ro_expr_ty(value, crate_name, var_tys, types, fn_ret_tys, name_to_key)
                };
                if let Some(rt) = resolved_ty {
                    var_tys.insert(name.clone(), rt);
                } else {
                    var_tys.remove(name);
                }
                aliases.bind(name, value, false, &|_| Vec::new());
                let (rf, whole) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if *ownership == Ownership::View || whole {
                    ro_vars.insert(name.clone());
                }
                for path in rf {
                    push_ro_field(ro_vars, ro_fields, name, path);
                }
            }
            StmtKind::Assign { name, value } => {
                scan_ro_expr_calls(
                    value,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                aliases.bind(name, value, false, &|_| Vec::new());
                let (rf, whole) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if whole {
                    ro_vars.insert(name.clone());
                    if let Some(&pi) = param_idx.get(name.as_str()) {
                        merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                    }
                }
                if !rf.is_empty() {
                    let mut clean = BTreeSet::new();
                    let mut overflowed = false;
                    for path in rf {
                        if path.is_empty()
                            || path.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH
                        {
                            overflowed = true;
                            ro_vars.insert(name.clone());
                        } else {
                            push_ro_field(ro_vars, ro_fields, name, path.clone());
                            clean.insert(path);
                        }
                    }
                    if let Some(&pi) = param_idx.get(name.as_str()) {
                        if overflowed {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else if !clean.is_empty() {
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(clean),
                            );
                        }
                    }
                }
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                scan_ro_expr_calls(
                    value,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let rel = fields.join(".");
                let (rf, is_ro) = expr_ro_info(
                    value,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                if is_ro {
                    push_ro_field(ro_vars, ro_fields, target, rel.clone());
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        if rel.is_empty()
                            || rel.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH
                        {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else {
                            let mut set = BTreeSet::new();
                            set.insert(rel.clone());
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(set),
                            );
                        }
                    }
                }
                if !rf.is_empty() {
                    let mut prefixed = BTreeSet::new();
                    let mut overflowed = false;
                    for sub in rf {
                        let p = if rel.is_empty() {
                            sub
                        } else {
                            format!("{}.{}", rel, sub)
                        };
                        if p.bytes().filter(|&b| b == b'.').count() >= MAX_RO_FIELD_DEPTH {
                            overflowed = true;
                            ro_vars.insert(target.clone());
                        } else {
                            push_ro_field(ro_vars, ro_fields, target, p.clone());
                            prefixed.insert(p);
                        }
                    }
                    if let Some(&pi) = param_idx.get(target.as_str()) {
                        if overflowed {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        } else if !prefixed.is_empty() {
                            merge_ro_write(
                                param_writes.entry(pi).or_default(),
                                RoWrite::StructFields(prefixed),
                            );
                        }
                    }
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                scan_ro_expr_calls(
                    index,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                scan_ro_expr_calls(
                    value,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let arr_elem_is_scalar = var_tys.get(array).is_some_and(|t| match t {
                    Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _)
                        if !matches!(el.as_ref(), Type::Infer | Type::TypeParam(_)) =>
                    {
                        !types.may_contain_slice(el)
                    }
                    _ => false,
                });
                if !arr_elem_is_scalar {
                    let (rf, whole) = expr_ro_info(
                        value,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole || !rf.is_empty() {
                        ro_vars.insert(array.clone());
                        if let Some(&pi) = param_idx.get(array.as_str()) {
                            merge_ro_write(param_writes.entry(pi).or_default(), RoWrite::Whole);
                        }
                    }
                }
            }
            StmtKind::Expr(e) => {
                scan_ro_expr_calls(
                    e,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_ro_expr_calls(
                    cond,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let mut then_tys = var_tys.clone();
                scan_ro_stmts(
                    then_body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut then_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let mut else_tys = var_tys.clone();
                scan_ro_stmts(
                    else_body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut else_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                let mut test_tys = var_tys.clone();
                scan_ro_stmts(
                    test_prefix,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut test_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                scan_ro_expr_calls(
                    cond,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut test_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let mut body_tys = var_tys.clone();
                scan_ro_stmts(
                    body,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    &mut body_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
            }
            StmtKind::Match { scrutinee, arms } => {
                scan_ro_expr_calls(
                    scrutinee,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let (scr_rf, scr_whole) = expr_ro_info(
                    scrutinee,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                let scr_ro = scr_whole || !scr_rf.is_empty();
                for a in arms {
                    let mut arm_tys = var_tys.clone();
                    if let Some(ref b) = a.binding {
                        arm_tys.remove(b);
                        if scr_ro {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(
                        &a.body,
                        crate_name,
                        ret_ty,
                        param_idx,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        &mut arm_tys,
                        ro_vars,
                        ro_fields,
                        aliases,
                        ret_ro,
                        param_writes,
                    );
                }
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                scan_ro_expr_calls(
                    scrutinee,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let (scr_rf, scr_whole) = expr_ro_info(
                    scrutinee,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                let scr_ro = scr_whole || !scr_rf.is_empty();
                for a in arms {
                    let mut arm_tys = var_tys.clone();
                    if let Some(ref b) = a.binding {
                        arm_tys.remove(b);
                        if scr_ro {
                            ro_vars.insert(b.clone());
                        }
                    }
                    scan_ro_stmts(
                        &a.body,
                        crate_name,
                        ret_ty,
                        param_idx,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        &mut arm_tys,
                        ro_vars,
                        ro_fields,
                        aliases,
                        ret_ro,
                        param_writes,
                    );
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = a.body.last()
                    {
                        let (rf, whole) = expr_ro_info(
                            ve,
                            crate_name,
                            &arm_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        if whole {
                            ro_vars.insert(name.clone());
                        }
                        for path in rf {
                            push_ro_field(ro_vars, ro_fields, name, path);
                        }
                    }
                }
                if *ty != Type::Infer {
                    var_tys.insert(name.clone(), ty.clone());
                } else {
                    var_tys.remove(name);
                }
                if *ownership == Ownership::View {
                    ro_vars.insert(name.clone());
                }
            }
            StmtKind::Return(expr) => {
                scan_ro_expr_calls(
                    expr,
                    crate_name,
                    ret_ty,
                    param_idx,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    var_tys,
                    ro_vars,
                    ro_fields,
                    aliases,
                    ret_ro,
                    param_writes,
                );
                let is_struct_ret = matches!(ret_ty, Type::Struct(_))
                    || matches!(ret_ty, Type::Generic { name, .. } if types.struct_fields.contains_key(name));
                if is_struct_ret {
                    let (rf, whole) = expr_ro_info(
                        expr,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole {
                        merge_ro_return(ret_ro, RoReturn::Whole);
                    } else if !rf.is_empty() {
                        merge_ro_return(ret_ro, RoReturn::StructFields(rf));
                    }
                } else if types.may_contain_slice(ret_ty) {
                    let (rf, whole) = expr_ro_info(
                        expr,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    if whole || !rf.is_empty() {
                        merge_ro_return(ret_ro, RoReturn::Whole);
                    }
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_ro_info(
    e: &Expr,
    crate_name: &str,
    var_tys: &HashMap<String, Type>,
    types: &TypeTables,
    fn_ret_tys: &HashMap<String, Type>,
    name_to_key: &BTreeMap<String, String>,
    summaries: &BTreeMap<String, FnSummary>,
    ro_vars: &BTreeSet<String>,
    ro_fields: &BTreeMap<String, BTreeSet<String>>,
) -> (BTreeSet<String>, bool) {
    if expr_ty_cannot_hold_slice(e, crate_name, var_tys, types, fn_ret_tys, name_to_key) {
        return (BTreeSet::new(), false);
    }
    match &e.kind {
        ExprKind::Str(_) => (BTreeSet::new(), true),
        ExprKind::Var(v) => (
            ro_fields.get(v).cloned().unwrap_or_default(),
            ro_vars.contains(v),
        ),
        ExprKind::FieldAccess(base, field) => {
            let (bfs, bwhole) = expr_ro_info(
                base,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            if bwhole {
                return (BTreeSet::new(), true);
            }
            let dot = format!("{}.", field);
            let mut out = BTreeSet::new();
            for rel in &bfs {
                if let Some(rest) = rel.strip_prefix(&dot) {
                    out.insert(rest.to_string());
                }
            }
            (out, bfs.contains(field))
        }
        ExprKind::Index(base, _) => {
            let (bf, bw) = expr_ro_info(
                base,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), bw || !bf.is_empty())
        }
        ExprKind::ArrayLit(xs) => {
            let any = xs.iter().any(|x| {
                let (rf, w) = expr_ro_info(
                    x,
                    crate_name,
                    var_tys,
                    types,
                    fn_ret_tys,
                    name_to_key,
                    summaries,
                    ro_vars,
                    ro_fields,
                );
                w || !rf.is_empty()
            });
            (BTreeSet::new(), any)
        }
        ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
            let (rf, w) = expr_ro_info(
                x,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), w || !rf.is_empty())
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => {
            let (rf, w) = expr_ro_info(
                p,
                crate_name,
                var_tys,
                types,
                fn_ret_tys,
                name_to_key,
                summaries,
                ro_vars,
                ro_fields,
            );
            (BTreeSet::new(), w || !rf.is_empty())
        }
        ExprKind::StructLit { name, fields, .. } => {
            let mut out = BTreeSet::new();
            let mut widened = false;
            let pmap: HashMap<&str, &Expr> = fields.iter().map(|(k, v)| (k.as_str(), v)).collect();
            if let Some(decl) = types.struct_fields.get(name) {
                for (fname, fty, def_opt) in decl {
                    if let Some(init) = pmap.get(fname.as_str()).copied().or(def_opt.as_ref()) {
                        let (sub_fs, sub_w) = expr_ro_info(
                            init,
                            crate_name,
                            var_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        let is_sub_struct = matches!(fty, Type::Struct(_))
                            || matches!(fty, Type::Generic { name: sub, .. } if types.struct_fields.contains_key(sub));
                        if is_sub_struct {
                            if sub_w {
                                if matches!(init.kind, ExprKind::StructLit { .. }) {
                                    widened = true;
                                } else if let Type::Struct(sn) | Type::Generic { name: sn, .. } =
                                    fty
                                {
                                    let collected: BTreeSet<String> = types
                                        .struct_slice_paths(sn)
                                        .map(|ps| {
                                            ps.iter().map(|p| format!("{}.{}", fname, p)).collect()
                                        })
                                        .unwrap_or_default();
                                    if collected.is_empty()
                                        || collected.iter().any(|p| {
                                            p.bytes().filter(|&b| b == b'.').count()
                                                >= MAX_RO_FIELD_DEPTH
                                        })
                                    {
                                        widened = true;
                                    } else {
                                        out.extend(collected);
                                    }
                                } else {
                                    widened = true;
                                }
                            }
                            for sub in sub_fs {
                                let p = format!("{}.{}", fname, sub);
                                if p.bytes().filter(|&b| b == b'.').count() < MAX_RO_FIELD_DEPTH {
                                    out.insert(p);
                                } else {
                                    widened = true;
                                }
                            }
                        } else if sub_w || !sub_fs.is_empty() {
                            out.insert(fname.clone());
                        }
                    }
                }
            }
            (out, widened)
        }
        ExprKind::IfExpr {
            then_body,
            else_body,
            ..
        } => {
            let mut out = BTreeSet::new();
            let mut whole = false;
            for body in [then_body, else_body] {
                if let Some(Stmt {
                    kind: StmtKind::Expr(ve),
                    ..
                }) = body.last()
                {
                    let (fs, w) = expr_ro_info(
                        ve,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    out.extend(fs);
                    whole |= w;
                }
            }
            (out, whole)
        }
        ExprKind::MatchExpr { arms, .. } => {
            let mut out = BTreeSet::new();
            let mut whole = false;
            for a in arms {
                let mut arm_tys = var_tys.clone();
                if let Some(ref b) = a.binding {
                    arm_tys.remove(b);
                }
                if let Some(Stmt {
                    kind: StmtKind::Expr(ve),
                    ..
                }) = a.body.last()
                {
                    let (fs, w) = expr_ro_info(
                        ve,
                        crate_name,
                        &arm_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    out.extend(fs);
                    whole |= w;
                }
            }
            (out, whole)
        }
        ExprKind::Call { callee, args, .. } => match callee.as_str() {
            "slice.from_str" | "os.env" | "os.argv" => (BTreeSet::new(), true),
            "slice.sub" | "slice.subslice" | "slice.from_array" | "slice.get" => {
                let any = args.first().is_some_and(|a| {
                    let (rf, w) = expr_ro_info(
                        a,
                        crate_name,
                        var_tys,
                        types,
                        fn_ret_tys,
                        name_to_key,
                        summaries,
                        ro_vars,
                        ro_fields,
                    );
                    w || !rf.is_empty()
                });
                (BTreeSet::new(), any)
            }
            _ => {
                if callee.starts_with("__iface::") {
                    return (BTreeSet::new(), true);
                }
                let mut out = BTreeSet::new();
                let mut whole = false;
                if let Some(ck) = resolve_callee_key(crate_name, callee, name_to_key) {
                    if let Some(csum) = summaries.get(&ck) {
                        match &csum.ret_ro {
                            RoReturn::StructFields(fs) => out.extend(fs.iter().cloned()),
                            RoReturn::Whole => whole = true,
                            RoReturn::None => {}
                        }
                    }
                }
                if !whole {
                    let any_arg_ro = args.iter().any(|a| {
                        let (rf, w) = expr_ro_info(
                            a,
                            crate_name,
                            var_tys,
                            types,
                            fn_ret_tys,
                            name_to_key,
                            summaries,
                            ro_vars,
                            ro_fields,
                        );
                        w || !rf.is_empty()
                    });
                    if any_arg_ro {
                        whole = true;
                    }
                }
                (out, whole)
            }
        },
        _ => (BTreeSet::new(), false),
    }
}

fn root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => root_var(b),
        _ => None,
    }
}

fn collect_implicit_drop_effects(
    f: &FnDecl,
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for p in &f.params {
        if p.ownership != Ownership::View {
            let effs = drop_info.effects(&p.ty);
            if !effs.is_empty() && !var_trivially_returned(&f.body, &p.name) {
                for eff in effs {
                    out_effects.insert(eff);
                }
            }
        }
    }
    collect_stmt_drop_effects(&f.body, drop_info, out_effects);
}

fn var_trivially_returned(stmts: &[Stmt], name: &str) -> bool {
    matches!(
        stmts,
        [Stmt {
            kind: StmtKind::Return(Expr {
                kind: ExprKind::Var(v),
                ..
            }),
            ..
        }] if v == name
    )
}

fn collect_stmt_drop_effects(
    stmts: &[Stmt],
    drop_info: &DropInfo,
    out_effects: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { ty, value, .. } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::LetMatch {
                ty,
                scrutinee,
                arms,
                ..
            } => {
                for eff in drop_info.effects(ty) {
                    out_effects.insert(eff);
                }
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => collect_expr_drop_effects(value, drop_info, out_effects),
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_drop_effects(index, drop_info, out_effects);
                collect_expr_drop_effects(value, drop_info, out_effects);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(then_body, drop_info, out_effects);
                collect_stmt_drop_effects(else_body, drop_info, out_effects);
            }
            StmtKind::Match { scrutinee, arms } => {
                collect_expr_drop_effects(scrutinee, drop_info, out_effects);
                for a in arms {
                    collect_stmt_drop_effects(&a.body, drop_info, out_effects);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_drop_effects(test_prefix, drop_info, out_effects);
                collect_expr_drop_effects(cond, drop_info, out_effects);
                collect_stmt_drop_effects(body, drop_info, out_effects);
            }
            _ => {}
        }
    }
}

fn collect_expr_drop_effects(e: &Expr, drop_info: &DropInfo, out_effects: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            let ty = if type_args.is_empty() {
                Type::Struct(name.clone())
            } else {
                Type::Generic {
                    name: name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            for (_, v) in fields {
                collect_expr_drop_effects(v, drop_info, out_effects);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            let ty = if type_args.is_empty() {
                Type::Enum(enum_name.clone())
            } else {
                Type::Generic {
                    name: enum_name.clone(),
                    args: type_args.clone(),
                }
            };
            for eff in drop_info.effects(&ty) {
                out_effects.insert(eff);
            }
            if let Some(p) = payload {
                collect_expr_drop_effects(p, drop_info, out_effects);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_drop_effects(receiver, drop_info, out_effects);
            for a in args {
                collect_expr_drop_effects(a, drop_info, out_effects);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut cur = e;
            let mut rights = Vec::new();
            while let ExprKind::BinOp(_, l, r) = &cur.kind {
                rights.push(r.as_ref());
                cur = l;
            }
            collect_expr_drop_effects(cur, drop_info, out_effects);
            for r in rights.into_iter().rev() {
                collect_expr_drop_effects(r, drop_info, out_effects);
            }
        }
        ExprKind::Index(l, r) => {
            collect_expr_drop_effects(l, drop_info, out_effects);
            collect_expr_drop_effects(r, drop_info, out_effects);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            collect_expr_drop_effects(x, drop_info, out_effects);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_drop_effects(cond, drop_info, out_effects);
            collect_stmt_drop_effects(then_body, drop_info, out_effects);
            collect_stmt_drop_effects(else_body, drop_info, out_effects);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_drop_effects(scrutinee, drop_info, out_effects);
            for a in arms {
                collect_stmt_drop_effects(&a.body, drop_info, out_effects);
            }
        }
        _ => {}
    }
}
