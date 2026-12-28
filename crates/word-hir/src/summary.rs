use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::{
    DropDecl, DropInfo, Expr, ExprKind, FnDecl, Ownership, Program, Stmt, StmtKind, Type,
};

use crate::alias::SliceAliases;
use crate::flow::{scan_drop_memory, scan_param_memory, MemoryFacts, Signatures};
use crate::memory::{MemoryFlow, MemorySource};
use crate::types::TypeTables;

use crate::const_eval::ConstTable;
use crate::ids::{canonical_key, DefTable};

mod calls;
mod drops;
mod mutations;
mod readonly;
mod readonly_calls;
mod readonly_stmts;

pub(crate) use calls::collect_intrinsic_effects;
use calls::{compute_sccs, CallScope, Invocation};
use drops::{collect_fn_drop_nodes, collect_implicit_drop_effects, collect_stmt_drop_nodes};
use mutations::scan_param_mutations;
use readonly::{
    expr_ro_info, expr_ty_cannot_hold_slice, extract_field_path, infer_ro_expr_ty, push_ro_field,
    scan_ro_summary, MAX_RO_FIELDS, MAX_RO_FIELD_DEPTH,
};
use readonly_calls::scan_ro_expr_calls;
use readonly_stmts::scan_ro_stmts;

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
    pub derefs_params: BTreeSet<usize>,
    pub derefs_param_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub frees_params: BTreeSet<usize>,
    pub frees_param_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub explicit_frees: BTreeSet<usize>,
    pub opaque_inputs: BTreeSet<usize>,
    pub replaces_params: BTreeSet<usize>,
    pub param_stores: BTreeMap<(usize, String), BTreeSet<usize>>,
    pub returns_params: BTreeSet<usize>,
    pub(crate) return_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub(crate) return_sources: BTreeMap<String, BTreeSet<MemorySource>>,
    pub mutates_params: BTreeSet<usize>,
    pub memory: MemoryFlow,
    pub direct_effects: BTreeSet<String>,
    pub transitive_effects: BTreeSet<String>,
    pub in_recursive_scc: bool,
    pub scc_members: BTreeSet<String>,
}

impl FnSummary {
    pub fn may_release(&self, index: usize) -> bool {
        self.frees_params.contains(&index)
            || self.memory.frees.contains(&index)
            || self.opaque_inputs.contains(&index)
    }

    pub fn returns_disjoint_fields(&self, index: usize) -> bool {
        if self.opaque_inputs.contains(&index) || self.memory.frees.contains(&index) {
            return false;
        }
        if !self.return_fields.contains_key(&index) {
            return !self.explicit_frees.contains(&index) && self.returns_params.contains(&index);
        }
        let (Some(Some(returned)), Some(Some(freed))) = (
            self.return_fields.get(&index),
            self.frees_param_fields.get(&index),
        ) else {
            return false;
        };
        !returned.is_empty()
            && returned
                .iter()
                .all(|r| freed.iter().all(|f| !crate::provenance::overlaps(r, f)))
    }

    pub fn fallback_frees(&self) -> BTreeSet<usize> {
        let mut frees = self.explicit_frees.clone();
        if self.in_recursive_scc {
            for i in &self.replaces_params {
                if matches!(self.frees_param_fields.get(i), Some(Some(_))) {
                    frees.remove(i);
                }
            }
        }
        frees.extend(&self.opaque_inputs);
        frees
    }

    fn join_facts(&mut self, facts: MemoryFacts) {
        self.derefs_params.extend(facts.derefs);
        for (pi, fields) in &facts.derefs_fields {
            merge_param_fields(&mut self.derefs_param_fields, *pi, fields);
        }
        self.frees_params.extend(facts.frees);
        for (pi, fields) in &facts.frees_fields {
            merge_param_fields(&mut self.frees_param_fields, *pi, fields);
        }
        self.explicit_frees.extend(facts.explicit);
        self.opaque_inputs.extend(facts.opaque_inputs);
        for (dst, srcs) in facts.param_stores {
            self.param_stores.entry(dst).or_default().extend(srcs);
        }
        self.returns_params.extend(facts.ret_params);
        for (pi, fields) in &facts.ret_fields {
            merge_param_fields(&mut self.return_fields, *pi, fields);
        }
        for (path, sources) in facts.return_sources {
            self.return_sources.entry(path).or_default().extend(sources);
        }
        self.memory.join(facts.memory);
    }

    fn join(&mut self, other: FnSummary) {
        merge_ro_return(&mut self.ret_ro, other.ret_ro);
        for (pi, write) in other.param_ro_writes {
            merge_ro_write(self.param_ro_writes.entry(pi).or_default(), write);
        }
        self.join_facts(MemoryFacts {
            derefs: other.derefs_params,
            derefs_fields: other.derefs_param_fields,
            frees: other.frees_params,
            frees_fields: other.frees_param_fields,
            explicit: other.explicit_frees,
            opaque_inputs: other.opaque_inputs,
            unreplaced: BTreeSet::new(),
            param_stores: other.param_stores,
            ret_params: other.returns_params,
            ret_fields: other.return_fields,
            return_sources: other.return_sources,
            memory: other.memory,
        });
        self.mutates_params.extend(other.mutates_params);
        self.direct_effects.extend(other.direct_effects);
        self.transitive_effects.extend(other.transitive_effects);
    }

    pub fn access_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        push_usize_set(&mut out, &self.derefs_params);
        push_param_fields(&mut out, &self.derefs_param_fields);
        push_usize_set(&mut out, &self.frees_params);
        push_param_fields(&mut out, &self.frees_param_fields);
        push_usize_set(&mut out, &self.explicit_frees);
        push_usize_set(&mut out, &self.opaque_inputs);
        push_usize_set(&mut out, &self.replaces_params);
        push_memory(&mut out, &self.memory);
        push_param_fields(&mut out, &self.return_fields);
        out
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let Self {
            canonical_key,
            ret_ro,
            param_ro_writes,
            derefs_params: _,
            derefs_param_fields: _,
            frees_params: _,
            frees_param_fields: _,
            explicit_frees: _,
            opaque_inputs: _,
            replaces_params: _,
            param_stores,
            returns_params,
            return_fields: _,
            return_sources,
            mutates_params,
            memory: _,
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
        out.extend(self.access_bytes());
        push_usize(&mut out, param_stores.len());
        for ((dst, fld), srcs) in param_stores {
            push_usize(&mut out, *dst);
            push_str(&mut out, fld);
            push_usize_set(&mut out, srcs);
        }
        push_usize_set(&mut out, returns_params);
        push_usize(&mut out, return_sources.len());
        for (path, sources) in return_sources {
            push_str(&mut out, path);
            push_sources(&mut out, sources);
        }
        push_usize_set(&mut out, mutates_params);
        push_str_set(&mut out, direct_effects);
        push_str_set(&mut out, transitive_effects);
        out.push(if *in_recursive_scc { 1 } else { 0 });
        push_str_set(&mut out, scc_members);
        out
    }
}

fn push_param_fields(out: &mut Vec<u8>, fields: &BTreeMap<usize, Option<BTreeSet<String>>>) {
    push_usize(out, fields.len());
    for (idx, fs) in fields {
        push_usize(out, *idx);
        match fs {
            None => out.push(0),
            Some(set) => {
                out.push(1);
                push_str_set(out, set);
            }
        }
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
        derefs,
        frees,
        explicit_frees,
        returns,
        result,
        stores,
        indirect_writes,
        loads,
    } = memory;
    push_usize_set(out, derefs);
    push_usize_set(out, frees);
    push_usize_set(out, explicit_frees);
    push_usize_set(out, returns);
    push_sources(out, result);
    push_usize_set(out, indirect_writes);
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
    pub fn drop_summary(&self, crate_name: &str, type_name: &str) -> Option<&FnSummary> {
        let key = drop_node_key(&canonical_key(crate_name, type_name));
        self.by_key
            .get(&key)
            .or_else(|| self.by_key.get(&drop_node_key(type_name)))
    }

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
        Self::with_imports(program, "", &BTreeMap::new())
    }

    pub fn with_imports(
        program: &Program,
        owner: &str,
        imported: &BTreeMap<String, FnSummary>,
    ) -> Self {
        let mut store = Self::default();
        let types = TypeTables::new(program);
        let upstream = |name: &str, key: &str| {
            (!name.is_empty() && name != owner)
                .then(|| imported.get(key))
                .flatten()
        };
        for f in &program.functions {
            let key = canonical_key(&f.crate_name, &f.name);
            store.name_to_key.insert(key.clone(), key.clone());
            store
                .name_to_key
                .entry(f.name.clone())
                .or_insert_with(|| key.clone());
            if let Some(summary) = upstream(&f.crate_name, &key) {
                store.by_key.insert(key, summary.clone());
                continue;
            }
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
                    sum.return_sources.insert(
                        String::new(),
                        sum.memory
                            .returns
                            .iter()
                            .copied()
                            .map(MemorySource::Memory)
                            .collect(),
                    );
                    sum.opaque_inputs.extend(
                        f.params
                            .iter()
                            .enumerate()
                            .filter_map(|(i, p)| (p.ty == Type::I64).then_some(i)),
                    );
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
            if let Some(summary) = upstream(&d.crate_name, &dkey) {
                store.by_key.insert(dkey, summary.clone());
                continue;
            }
            store
                .by_key
                .entry(dkey.clone())
                .or_insert_with(|| FnSummary {
                    canonical_key: dkey.clone(),
                    ..FnSummary::default()
                });
            drops.entry(dkey).or_default().push(d);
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
        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (dkey, decls) in &drops {
            for d in decls {
                let mut callees = BTreeSet::new();
                let mut body_effects: BTreeSet<String> = d.effects.iter().cloned().collect();
                CallScope::new(&d.crate_name, &sigs).block(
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
            if upstream(&f.crate_name, &caller).is_some() {
                continue;
            }
            let mut callees = BTreeSet::new();
            let mut body_effects = BTreeSet::new();
            let mut scope = CallScope::new(&f.crate_name, &sigs);
            scope.proof = f.is_proof();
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
                        let facts = scan_drop_memory(d, &types, &sigs, &store.by_key);
                        let entry = store.by_key.get_mut(node).unwrap();
                        let before = entry.clone();
                        entry.join_facts(facts);
                        changed |= *entry != before;
                    }
                }
                for &(caller, f) in &scc_fns {
                    let facts = scan_param_memory(f, &types, &sigs, &store.by_key);
                    let kept = unreplaced.entry(caller).or_default();
                    kept.extend(facts.unreplaced.iter().copied());
                    let mutates = scan_param_mutations(f, &sigs, &store.by_key);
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
    MemoryFlow {
        returns: (0..f.params.len()).collect(),
        result: all().collect(),
        indirect_writes: (0..f.params.len())
            .filter(|&i| f.params[i].ownership != Ownership::View)
            .collect(),
        stores: (0..f.params.len())
            .filter(|&i| f.params[i].ownership != Ownership::View)
            .map(|i| (i, all().collect()))
            .collect(),
        ..MemoryFlow::default()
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

pub(crate) fn drop_node_key(type_key: &str) -> String {
    format!("drop${}", type_key.replace("::", "$"))
}

pub(crate) fn record_param_field(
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

fn merge_param_fields(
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
                record_param_field(dst, pi, Some(f.clone()));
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

pub(crate) fn root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.as_str()),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => root_var(b),
        _ => None,
    }
}
