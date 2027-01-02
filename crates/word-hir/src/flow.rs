use crate::provenance::AllocationSiteId;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use word_ast::ast::{
    BinOp, DropDecl, Expr, ExprKind, FnDecl, IntegerTransform, MatchArm, Ownership, Stmt, StmtKind,
    Type, UnOp,
};

use crate::alias::{place_path, storage_paths, SliceAliases};
use crate::memory::{mem_rule, Buffers, MemRule, MemoryFlow, MemorySource};
use crate::provenance::{
    add_path, blur, carries, flatten, join_atoms, join_paths, overlaps, params_of, prefixed,
    project, under, Atom, Atoms, Paths,
};
use crate::summary::{record_param_field, resolve_callee_key, FnSummary};
use crate::types::{substitute, TypeTables};

const SCRUTINEE: &str = "$scrutinee";

type Params = BTreeSet<usize>;
type Places = BTreeSet<(usize, String)>;
type Scope = Rc<BTreeMap<String, Var>>;

pub(crate) struct Signatures<'a> {
    pub fns: &'a HashMap<String, Vec<&'a FnDecl>>,
    pub ret_tys: &'a HashMap<String, Type>,
    pub name_to_key: &'a BTreeMap<String, String>,
}

impl<'a> Signatures<'a> {
    pub(crate) fn method_targets<'b>(
        &'b self,
        name: &'b str,
        arity: usize,
        receiver: Option<&'b Type>,
    ) -> impl Iterator<Item = &'a String> + 'b {
        self.fns.iter().filter_map(move |(key, decls)| {
            let f = decls.first()?;
            let ty = &f.params.first()?.ty;
            (f.method_name.as_deref() == Some(name)
                && f.params.len() == arity
                && receiver.is_none_or(|actual| {
                    ty == actual
                        || matches!((ty, actual),
                        (Type::Generic { name: a, .. }, Type::Generic { name: b, .. }) if a == b)
                }))
            .then_some(key)
        })
    }
}

#[derive(Default)]
pub(crate) struct MemoryFacts {
    pub derefs: Params,
    pub derefs_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub frees: Params,
    pub frees_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub explicit: Params,
    pub opaque_inputs: Params,
    pub unreplaced: Params,
    pub param_stores: BTreeMap<(usize, String), Params>,
    pub ret_params: Params,
    pub ret_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub return_sources: BTreeMap<String, BTreeSet<MemorySource>>,
    pub memory: MemoryFlow,
}

fn variant_paths(variant: &str, payload: &Paths) -> Paths {
    let mut out = Paths::new();
    let tag = format!("@{variant}");
    for (path, atoms) in payload {
        add_path(&mut out, &prefixed(&tag, path), atoms);
    }
    out
}

fn payload_paths(prov: &Paths, variant: &str) -> Paths {
    let mut out = Paths::new();
    let tag = format!("@{variant}");
    for (path, atoms) in prov {
        if !path.starts_with('@') {
            add_path(&mut out, path, &blur(atoms));
        } else if let Some(rest) = under(path, &tag) {
            add_path(&mut out, rest, &blur(atoms));
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq)]
struct Var {
    prov: Paths,
    ty: Option<Type>,
    owned: bool,
    owns_on_write: bool,
    drops_on_write: bool,
    taken: bool,
    param: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Default)]
struct State {
    scopes: Vec<Scope>,
    buffers: Buffers,
    pending: Places,
    freed: Places,
}

#[derive(Debug, Clone, Default)]
struct Val {
    prov: Paths,
    ty: Option<Type>,
    temp: bool,
    borrowed: bool,
    cell: Atoms,
}

impl Val {
    fn scalar(ty: Type) -> Self {
        Val {
            ty: Some(ty),
            ..Val::default()
        }
    }

    fn all(&self) -> Atoms {
        flatten(&self.prov)
    }

    fn whole(prov: &Atoms, ty: Option<Type>) -> Self {
        Val::holding(&blur(prov), ty)
    }

    fn holding(prov: &Atoms, ty: Option<Type>) -> Self {
        let mut out = Val {
            ty,
            ..Val::default()
        };
        add_path(&mut out.prov, "", prov);
        out
    }

    fn absorb(&mut self, other: &Val) {
        join_paths(&mut self.prov, &other.prov);
        join_atoms(&mut self.cell, other.cell.iter().cloned());
    }
}

fn join_var(a: &mut Var, b: &Var) {
    join_paths(&mut a.prov, &b.prov);
    if a.ty != b.ty {
        a.ty = None;
    }
    a.owned |= b.owned;
    a.drops_on_write |= b.drops_on_write;
    a.taken &= b.taken;
}

fn join(a: &mut State, b: &State) {
    for (sa, sb) in a.scopes.iter_mut().zip(&b.scopes) {
        if Rc::ptr_eq(sa, sb) {
            continue;
        }
        let sa = Rc::make_mut(sa);
        for (name, vb) in sb.iter() {
            match sa.get_mut(name) {
                Some(va) => join_var(va, vb),
                None => {
                    sa.insert(name.clone(), vb.clone());
                }
            }
        }
    }
    a.buffers.join(&b.buffers);
    a.pending.extend(b.pending.iter().cloned());
    a.freed.extend(b.freed.iter().cloned());
}

fn has_type_param(ty: &Type) -> bool {
    match ty {
        Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => has_type_param(e),
        Type::Generic { args, .. } => args.iter().any(has_type_param),
        _ => false,
    }
}

struct Loop {
    depth: usize,
    breaks: Vec<State>,
    continues: Vec<State>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct LoopSiteId(usize);

#[derive(Default)]
struct Sites {
    path: Vec<usize>,
    next: usize,
    loops: HashMap<Vec<usize>, LoopSiteId>,
    calls: HashMap<(Vec<usize>, usize), AllocationSiteId>,
}

impl Sites {
    fn enter(&mut self) {
        self.path.push(std::mem::take(&mut self.next));
    }

    fn leave(&mut self) {
        self.next = self.path.pop().expect("active lexical scope") + 1;
    }

    fn loop_id(&mut self) -> LoopSiteId {
        let next = LoopSiteId(self.loops.len());
        *self.loops.entry(self.path.clone()).or_insert(next)
    }

    fn call(&mut self) -> AllocationSiteId {
        let next = AllocationSiteId(self.calls.len());
        let ordinal = self.next;
        self.next += 1;
        *self
            .calls
            .entry((self.path.clone(), ordinal))
            .or_insert(next)
    }
}

struct Scan<'a> {
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
    crate_name: &'a str,
    state: State,
    live: bool,
    loops: Vec<Loop>,
    loop_cache: HashMap<LoopSiteId, (usize, State, State, Vec<State>)>,
    aliases: SliceAliases,
    sites: Sites,
    looped_sites: BTreeSet<AllocationSiteId>,
    looping: usize,
    inout: Params,
    drop_memory: HashMap<Type, bool>,
    facts: MemoryFacts,
}

pub(crate) fn scan_param_memory<'a>(
    f: &'a FnDecl,
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
) -> MemoryFacts {
    if f.params.is_empty() {
        return MemoryFacts::default();
    }
    let params = f
        .params
        .iter()
        .map(|p| (p.name.as_str(), p.ownership, p.ty.clone()));
    scan_body(params, &f.body, &f.crate_name, types, sigs, summaries)
}

pub(crate) fn scan_drop_memory<'a>(
    d: &'a DropDecl,
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
) -> MemoryFacts {
    let ty = if d.type_params.is_empty() {
        Type::Struct(d.type_name.clone())
    } else {
        Type::Generic {
            name: d.type_name.clone(),
            args: d.type_params.iter().cloned().map(Type::TypeParam).collect(),
        }
    };
    let own = [(d.self_name.as_str(), Ownership::Inout, ty)];
    scan_body(
        own.into_iter(),
        &d.body,
        &d.crate_name,
        types,
        sigs,
        summaries,
    )
}

fn scan_body<'a>(
    declared: impl Iterator<Item = (&'a str, Ownership, Type)>,
    body: &'a [Stmt],
    crate_name: &'a str,
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
) -> MemoryFacts {
    let mut scan = Scan {
        types,
        sigs,
        summaries,
        crate_name,
        state: State::default(),
        live: true,
        loops: Vec::new(),
        loop_cache: HashMap::new(),
        aliases: SliceAliases::default(),
        sites: Sites::default(),
        looped_sites: BTreeSet::new(),
        looping: 0,
        inout: Params::new(),
        drop_memory: HashMap::new(),
        facts: MemoryFacts::default(),
    };
    let mut params = BTreeMap::new();
    for (i, (name, ownership, ty)) in declared.enumerate() {
        let owned = !matches!(ownership, Ownership::View | Ownership::Inout);
        if ownership == Ownership::Inout {
            scan.inout.insert(i);
        }
        params.insert(
            name.to_string(),
            Var {
                prov: Paths::from([(String::new(), Atoms::from([Atom::param(i)]))]),
                ty: Some(ty),
                owned,
                owns_on_write: owned,
                drops_on_write: ownership != Ownership::View,
                taken: false,
                param: Some(i),
            },
        );
    }
    scan.state.scopes.push(Rc::new(params));
    scan.stmts(body);
    if scan.live {
        scan.exit_function();
    }
    scan.facts
}

impl<'a> Scan<'a> {
    fn var(&self, name: &str) -> Option<&Var> {
        self.state.scopes.iter().rev().find_map(|s| s.get(name))
    }

    fn var_mut(&mut self, name: &str) -> Option<&mut Var> {
        let scope = self
            .state
            .scopes
            .iter_mut()
            .rev()
            .find(|s| s.contains_key(name))?;
        Rc::make_mut(scope).get_mut(name)
    }

    fn lookup_all(&self, path: &str) -> Atoms {
        let (root, rel) = path.split_once('.').unwrap_or((path, ""));
        self.var(root)
            .map(|v| flatten(&project(&v.prov, rel)))
            .unwrap_or_default()
    }

    fn store(&mut self, path: &str, set: &Atoms) {
        if set.is_empty() {
            return;
        }
        let Some(targets) = self.aliases.closure(path) else {
            self.store_everywhere(set);
            return;
        };
        for target in targets {
            let (root, rel) = target.split_once('.').unwrap_or((&target, ""));
            let rel = prefixed("", rel);
            let Some(var) = self.var_mut(root) else {
                continue;
            };
            add_path(&mut var.prov, &rel, set);
            if let Some(pi) = var.param {
                self.store_into_param(pi, &rel, set);
            }
        }
    }

    fn store_everywhere(&mut self, set: &Atoms) {
        let set = blur(set);
        let mut params = Vec::new();
        for scope in &mut self.state.scopes {
            for var in Rc::make_mut(scope).values_mut() {
                add_path(&mut var.prov, "", &set);
                params.extend(var.param);
            }
        }
        for pi in params {
            self.store_into_param(pi, "", &set);
        }
        self.state.buffers.store_everywhere(&set);
    }

    fn store_into_param(&mut self, pi: usize, rel: &str, set: &Atoms) {
        self.param_store(pi, rel, set);
        if set.iter().any(|a| self.dangling(a, pi, rel)) {
            self.state.pending.insert((pi, rel.to_string()));
        }
    }

    fn param_store(&mut self, pi: usize, rel: &str, set: &Atoms) {
        for atom in set {
            match atom {
                Atom::Param { param, .. } if *param != pi => {
                    self.facts
                        .param_stores
                        .entry((pi, rel.to_string()))
                        .or_default()
                        .insert(*param);
                }
                Atom::Memory(src) if *src != pi => {
                    self.facts
                        .memory
                        .loads
                        .entry((pi, rel.to_string()))
                        .or_default()
                        .insert(*src);
                }
                _ => {}
            }
        }
    }

    fn dangling(&self, atom: &Atom, target: usize, rel: &str) -> bool {
        let Atom::Param {
            param,
            path,
            current,
            ..
        } = atom
        else {
            return false;
        };
        let hit = |places: &Places| {
            places.iter().any(|(p, f)| {
                p == param
                    && (under(path, f).is_some()
                        || (*param == target && overlaps(path, f) && overlaps(rel, f)))
            })
        };
        if path.is_empty() {
            hit(&self.state.pending) || hit(&self.state.freed)
        } else if *current {
            hit(&self.state.pending)
        } else {
            hit(&self.state.freed)
        }
    }

    fn site(&mut self) -> Atom {
        let id = self.sites.call();
        if self.looping > 0 {
            self.looped_sites.insert(id);
        }
        Atom::Site { id, exact: true }
    }

    fn slot(&self, atom: &Atom, offset: Option<i64>) -> Option<i64> {
        match atom {
            Atom::Site { exact: true, .. } => offset,
            Atom::Param {
                param,
                path,
                exact: true,
                ..
            } if path.is_empty() && !self.inout.contains(param) => offset,
            _ => None,
        }
    }

    fn mem_store(&mut self, dst: &Atoms, offset: Option<i64>, set: &Atoms) {
        let single = match dst.iter().next() {
            Some(Atom::Site { id, exact: true }) if dst.len() == 1 => {
                !self.looped_sites.contains(id)
            }
            _ => false,
        };
        if single {
            if let (Some(atom), Some(offset)) = (dst.iter().next(), offset) {
                self.state.buffers.clear(atom, offset);
            }
        }
        if set.is_empty() {
            return;
        }
        let mut named = false;
        for atom in dst {
            let slot = self.slot(atom, offset);
            named |= self.state.buffers.store(atom, slot, set);
            if let Atom::Param { param, .. } | Atom::Memory(param) = atom {
                self.facts.memory.store(*param, set);
                if matches!(atom, Atom::Memory(_)) {
                    self.facts.memory.indirect_writes.insert(*param);
                }
            }
        }
        if !named {
            self.state.buffers.store_unnamed(set);
        }
    }

    fn mem_load(&self, src: &Atoms, offset: Option<i64>) -> Atoms {
        let mut out = Atoms::new();
        let mut named = false;
        for atom in src {
            named |= self
                .state
                .buffers
                .load(atom, self.slot(atom, offset), &mut out);
        }
        if named {
            self.state.buffers.load_unnamed(&mut out);
        } else {
            self.state.buffers.load_everything(&mut out);
        }
        out
    }

    fn reach(&self, from: &Atoms) -> Atoms {
        self.state.buffers.reach(self.mem_load(from, None))
    }

    fn may_drop(&self, ty: Option<&Type>) -> bool {
        self.types.may_drop(ty, self.crate_name)
    }

    fn free_whole(&mut self, set: &Atoms) {
        for atom in set {
            match atom {
                Atom::Param { param, .. } => {
                    record_param_field(&mut self.facts.frees_fields, *param, None);
                    self.facts.unreplaced.insert(*param);
                    self.facts.frees.insert(*param);
                }
                Atom::Memory(param) => {
                    self.facts.memory.frees.insert(*param);
                }
                Atom::Site { .. } | Atom::Saturated => {}
            }
        }
    }

    fn drop_frees_memory(&mut self, ty: Option<&Type>) -> bool {
        let Some(ty) = ty.filter(|t| **t != Type::Infer) else {
            return true;
        };
        if let Some(&hit) = self.drop_memory.get(ty) {
            return hit;
        }
        let mut nodes = BTreeSet::new();
        self.types
            .collect_drop_nodes(ty, self.crate_name, &mut Default::default(), &mut nodes);
        let hit = nodes.iter().any(|n| {
            self.summaries
                .get(n)
                .is_some_and(|s| s.memory.frees.contains(&0))
        });
        self.drop_memory.insert(ty.clone(), hit);
        hit
    }

    fn drop_path_ty(&self, ty: &Type, mut path: &str) -> Option<Type> {
        let mut current = ty.clone();
        while !path.is_empty() {
            let name = match &current {
                Type::Struct(name) | Type::Enum(name) | Type::Generic { name, .. } => name,
                _ => return None,
            };
            let drops = &self.types.drop_info;
            if let Some(d) = drops
                .decl(&crate::canonical_key(self.crate_name, name))
                .or_else(|| drops.decl(name))
            {
                let key = crate::canonical_key(&d.crate_name, &d.type_name);
                let drop = self.summaries.get(&crate::summary::drop_node_key(&key))?;
                if drop.frees_params.contains(&0) {
                    let Some(Some(fields)) = drop.frees_param_fields.get(&0) else {
                        return None;
                    };
                    if fields.iter().any(|field| overlaps(field, path)) {
                        return None;
                    }
                }
            }
            let (part, rest) = path.split_once('.').unwrap_or((path, ""));
            current = if let Some(tag) = part.strip_prefix('@') {
                self.types
                    .variant_payload(name, tag, Some(&current), self.crate_name)??
            } else {
                self.types.field_ty(&current, part, self.crate_name)?
            };
            path = rest;
        }
        Some(current)
    }

    fn drop_frees_anything(&self, ty: Option<&Type>) -> bool {
        let Some(ty) = ty.filter(|t| **t != Type::Infer) else {
            return true;
        };
        if !self.may_drop(Some(ty)) {
            return false;
        }
        let mut nodes = BTreeSet::new();
        self.types
            .collect_drop_nodes(ty, self.crate_name, &mut Default::default(), &mut nodes);
        if nodes.is_empty() {
            return true;
        }
        nodes
            .iter()
            .any(|n| self.summaries.get(n).is_none_or(|s| s.may_release(0)))
    }

    fn drop_derefs_anything(&self, ty: Option<&Type>) -> bool {
        let Some(ty) = ty.filter(|t| **t != Type::Infer) else {
            return false;
        };
        if !self.may_drop(Some(ty)) {
            return false;
        }
        let mut nodes = BTreeSet::new();
        self.types
            .collect_drop_nodes(ty, self.crate_name, &mut Default::default(), &mut nodes);
        nodes.iter().any(|n| {
            self.summaries.get(n).is_some_and(|s| {
                s.derefs_params.contains(&0)
                    || s.memory.derefs.contains(&0)
                    || s.opaque_inputs.contains(&0)
            })
        })
    }

    fn drop_sources(&self, paths: &Paths, ty: Option<&Type>) -> Atoms {
        let mut sources = Atoms::new();
        for (path, atoms) in paths {
            if ty
                .and_then(|ty| self.drop_path_ty(ty, path))
                .is_some_and(|ty| {
                    ty.is_numeric()
                        || matches!(ty, Type::Bool | Type::Unit)
                        || !self.drop_frees_anything(Some(&ty))
                })
            {
                continue;
            }
            join_atoms(&mut sources, atoms.iter().cloned());
        }
        sources
    }

    fn discard(&mut self, paths: &Paths, ty: Option<&Type>) {
        if paths.is_empty() || !self.may_drop(ty) {
            return;
        }
        let frees = self.drop_frees_anything(ty);
        if self.drop_derefs_anything(ty) {
            let inputs = flatten(paths);
            self.dereference(&inputs);
        }
        if !frees {
            return;
        }
        let set = self.drop_sources(paths, ty);
        if set.is_empty() {
            return;
        }
        for atom in &set {
            match atom {
                Atom::Param {
                    param,
                    path,
                    exact,
                    current,
                } => {
                    self.free_place(*param, path, *exact && !path.is_empty(), *current);
                }
                Atom::Memory(param) => {
                    self.facts.memory.frees.insert(*param);
                }
                Atom::Site { .. } | Atom::Saturated => {}
            }
        }
        if self.drop_frees_memory(ty) {
            self.free_whole(&self.reach(&set));
        }
    }

    fn discard_temp(&mut self, val: &Val) {
        if val.temp {
            self.discard(&val.prov, val.ty.as_ref());
        }
    }

    fn drop_var(&mut self, var: &Var) {
        if var.owned {
            self.discard(&var.prov, var.ty.as_ref());
        }
    }

    fn pop_scope(&mut self) {
        if let Some(scope) = self.state.scopes.pop() {
            if self.live {
                for var in scope.values() {
                    self.drop_var(var);
                }
            }
        }
    }

    fn record_return(&mut self, prov: &Paths, ty: Option<&Type>) {
        let owner = ty.filter(|t| self.types.drop_info.needs_drop(t));
        for (field, atoms) in prov {
            for source in MemorySource::of(atoms) {
                self.facts
                    .return_sources
                    .entry(field.clone())
                    .or_default()
                    .insert(source);
            }
            let scalar = owner
                .and_then(|t| self.drop_path_ty(t, field))
                .is_some_and(|t| t.is_numeric() || t == Type::Bool);
            for atom in atoms {
                match atom {
                    Atom::Memory(src) => {
                        self.facts.memory.returns.insert(*src);
                    }
                    Atom::Param { param, path, .. } => {
                        self.facts.ret_params.insert(*param);
                        if !scalar {
                            record_param_field(
                                &mut self.facts.ret_fields,
                                *param,
                                Some(path.to_string()),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
        if !prov.is_empty() && !self.state.buffers.is_empty() {
            let held = self.reach(&flatten(prov));
            self.facts.memory.result.extend(MemorySource::of(&held));
        }
    }

    fn exit_function(&mut self) {
        let owned: Vec<Var> = self
            .state
            .scopes
            .iter()
            .flat_map(|s| s.values())
            .filter(|v| v.owned)
            .cloned()
            .collect();
        for var in &owned {
            self.drop_var(var);
        }
        self.facts
            .unreplaced
            .extend(self.state.pending.iter().map(|p| p.0));
        self.publish_param_memory();
    }

    fn publish_param_memory(&mut self) {
        if self.state.buffers.is_empty() {
            return;
        }
        let Some(params) = self.state.scopes.first().cloned() else {
            return;
        };
        for var in params.values() {
            let Some(pi) = var.param else {
                continue;
            };
            let by_value =
                !self.inout.contains(&pi) && var.ty.as_ref().is_some_and(Type::is_numeric);
            let roots = if by_value {
                Atoms::from([Atom::param(pi)])
            } else {
                flatten(&var.prov)
            };
            let held = self.reach(&roots);
            self.facts.memory.store(pi, &held);
        }
    }

    fn take(&mut self, name: &str) {
        if let Some(var) = self.var_mut(name) {
            var.owned = false;
            var.taken = true;
        }
    }

    fn finish_unpack(&mut self, value: &Expr) {
        let ExprKind::FieldAccess(base, field) = &value.kind else {
            return;
        };
        let ExprKind::Var(name) = &base.kind else {
            return;
        };
        let Some(arity) = word_ast::unpack_arity(name) else {
            return;
        };
        if *field == (arity - 1).to_string()
            && self
                .var(name)
                .and_then(|v| v.ty.as_ref())
                .and_then(|ty| self.types.tuple_arity(ty, self.crate_name))
                == Some(arity)
        {
            self.take(name);
        }
    }

    fn consume(&mut self, e: &'a Expr) -> Val {
        let val = self.eval(e);
        self.mark_moved(e, val.ty.as_ref());
        val
    }

    fn mark_moved(&mut self, e: &Expr, ty: Option<&Type>) {
        if let ExprKind::Var(name) = &e.kind {
            self.take(name);
        } else if ty.is_some_and(|t| self.types.drop_info.needs_drop(t)) {
            if let Some(path) = place_path(e) {
                let (name, rel) = split_root(path);
                if self.var(&name).is_some_and(|v| v.owned) {
                    self.vacate(&name, &rel);
                }
            }
        }
    }

    fn resolve(&self, callee: &str) -> Option<String> {
        resolve_callee_key(self.crate_name, callee, self.sigs.name_to_key)
    }

    fn returned(&self) -> impl Fn(&str) -> Vec<usize> + 'a {
        let (crate_name, sigs, summaries) = (self.crate_name, self.sigs, self.summaries);
        move |callee: &str| {
            resolve_callee_key(crate_name, callee, sigs.name_to_key)
                .and_then(|k| summaries.get(&k))
                .map(|s| s.returns_params.iter().copied().collect())
                .unwrap_or_default()
        }
    }

    fn storage(&self, e: &Expr) -> Vec<String> {
        storage_paths(e, &self.returned())
    }

    fn bind_aliases(&mut self, target: &str, value: &Expr, ty: Option<&Type>) {
        let shares = match ty {
            Some(Type::Array(..) | Type::NamedArray(..)) => false,
            Some(t) => self.types.may_contain_slice(t),
            None => true,
        };
        let returned = self.returned();
        self.aliases.bind(target, value, shares, &returned);
    }

    fn detach(&mut self, pi: usize, path: &str) {
        let stale = |a: &Atom| matches!(a, Atom::Param { param, path: q, current: true, .. } if *param == pi && under(q, path).is_some());
        let age = |set: &mut Atoms| {
            if set.iter().any(stale) {
                *set = std::mem::take(set)
                    .into_iter()
                    .map(|a| match a {
                        Atom::Param {
                            param, path, exact, ..
                        } if stale(&a) => Atom::Param {
                            param,
                            path,
                            exact,
                            current: false,
                        },
                        other => other,
                    })
                    .collect();
            }
        };
        for scope in &mut self.state.scopes {
            if !scope.values().any(|v| v.prov.values().flatten().any(stale)) {
                continue;
            }
            for var in Rc::make_mut(scope).values_mut() {
                let identity = var.param.map(Atom::param);
                let held = var
                    .prov
                    .get("")
                    .zip(identity)
                    .filter(|(set, id)| set.contains(id));
                let kept = held.map(|(_, id)| id);
                var.prov.values_mut().for_each(age);
                if let (Some(set), Some(id)) = (var.prov.get_mut(""), kept) {
                    join_atoms(set, [id]);
                }
            }
        }
        self.state.buffers.for_each(age);
    }

    fn replaced_in_place(&mut self, pi: usize, rel: &str, val: &Val) {
        let replaced: Vec<(usize, String)> = self
            .state
            .pending
            .iter()
            .filter(|(i, f)| {
                *i == pi
                    && under(f, rel).is_some_and(|rest| !carries(&project(&val.prov, rest), pi, f))
            })
            .cloned()
            .collect();
        for entry in replaced {
            self.state.pending.remove(&entry);
            self.detach(pi, &entry.1);
            self.state.freed.insert(entry);
        }
        if !carries(&val.prov, pi, rel) {
            self.detach(pi, rel);
        }
    }

    fn refine(&self, prov: &mut Paths, ty: Option<&Type>, rel: &str) {
        let mut ty = ty.cloned();
        let mut at = String::new();
        for seg in rel.split('.').filter(|s| !s.is_empty()) {
            let Some(cur) = ty else {
                return;
            };
            let names = self.types.field_names(&cur, self.crate_name);
            if !names.iter().any(|n| n == seg) {
                return;
            }
            match prov.get(&at) {
                Some(set) if set.contains(&Atom::Saturated) => return,
                Some(_) => {
                    let held = Paths::from([(String::new(), prov.remove(&at).unwrap_or_default())]);
                    for name in &names {
                        for set in project(&held, name).values() {
                            add_path(prov, &prefixed(&at, name), set);
                        }
                    }
                }
                None => {}
            }
            ty = self.types.field_ty(&cur, seg, self.crate_name);
            at = prefixed(&at, seg);
        }
    }

    fn vacate(&mut self, name: &str, rel: &str) {
        let Some(var) = self.var(name) else {
            return;
        };
        let (param, ty) = (var.param, var.ty.clone());
        let mut prov = var.prov.clone();
        if param.is_none() || var.owned {
            self.refine(&mut prov, ty.as_ref(), rel);
        }
        prov.retain(|k, _| under(k, rel).is_none());
        if let Some(pi) = param.filter(|pi| rel.is_empty() && self.inout.contains(pi)) {
            add_path(&mut prov, "", &Atoms::from([Atom::param(pi)]));
        }
        if let Some(var) = self.var_mut(name) {
            var.prov = prov;
        }
    }

    fn overwrite_free(
        &mut self,
        old: &Atoms,
        ty: Option<&Type>,
        root: Option<usize>,
        field: &str,
    ) -> bool {
        if old.is_empty() || !self.may_drop(ty) {
            return false;
        }
        if self.drop_derefs_anything(ty) {
            self.dereference(old);
        }
        if !self.drop_frees_anything(ty) {
            return false;
        }
        let (own, other): (Atoms, Atoms) = old
            .iter()
            .cloned()
            .partition(|a| matches!(a, Atom::Param { param, .. } if root == Some(*param)));
        self.free_whole(&other);
        if self.drop_frees_memory(ty) {
            self.free_whole(&self.reach(old));
        }
        let Some(pi) = root.filter(|_| !own.is_empty()) else {
            return false;
        };
        record_param_field(&mut self.facts.frees_fields, pi, Some(field.to_string()));
        self.facts.frees.insert(pi);
        true
    }

    fn place_target(&self, target: &Expr) -> Option<(String, String, bool)> {
        let mut steps = Vec::new();
        let mut cur = target;
        let root = loop {
            match &cur.kind {
                ExprKind::Var(v) => break v.as_str(),
                ExprKind::FieldAccess(base, field) => {
                    steps.push(Some(field.as_str()));
                    cur = base;
                }
                ExprKind::Index(base, _) => {
                    steps.push(None);
                    cur = base;
                }
                _ => return None,
            }
        };
        let mut ty = self.var(root)?.ty.clone();
        let mut rel = String::new();
        let mut indexed = false;
        let mut through = false;
        for step in steps.into_iter().rev() {
            match step {
                Some(field) => {
                    if !indexed {
                        rel = prefixed(&rel, field);
                    }
                    ty = ty.and_then(|t| self.types.field_ty(&t, field, self.crate_name));
                }
                None => {
                    indexed = true;
                    through |= !matches!(ty, Some(Type::Array(..) | Type::NamedArray(..)));
                    ty = match ty {
                        Some(Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e)) => {
                            Some(*e)
                        }
                        _ => None,
                    };
                }
            }
        }
        Some((root.to_string(), rel, through))
    }

    fn write(&mut self, name: &str, rel: &str, value: &'a Expr) {
        let root_param = self.var(name).and_then(|v| v.param);
        if let Some(var) = self.var_mut(name) {
            var.taken = false;
        }
        let val = self.consume(value);
        if !self.live {
            return;
        }
        let Some(var) = self.var(name) else {
            return;
        };
        let moved_into_itself = rel.is_empty() && var.taken;
        let drops = !moved_into_itself && var.drops_on_write && (var.owned || !var.owns_on_write);
        let root_ty = var.ty.clone();
        let old = flatten(&project(&var.prov, rel));
        let ty = if rel.is_empty() {
            root_ty
        } else {
            root_ty.and_then(|root| {
                rel.split('.')
                    .try_fold(root, |t, f| self.types.field_ty(&t, f, self.crate_name))
            })
        };
        if drops && self.overwrite_free(&old, ty.as_ref(), root_param, rel) {
            self.state
                .pending
                .extend(root_param.map(|pi| (pi, prefixed(rel, ""))));
        }
        if let Some(pi) = root_param {
            self.param_store(pi, rel, &val.all());
            let dangling: Places = val
                .prov
                .iter()
                .filter(|(k, set)| {
                    let at = prefixed(rel, k);
                    set.iter().any(|a| self.dangling(a, pi, &at))
                })
                .map(|(k, _)| (pi, prefixed(rel, k)))
                .collect();
            self.replaced_in_place(pi, rel, &val);
            self.state.pending.extend(dangling);
        }
        self.vacate(name, rel);
        if let Some(var) = self.var_mut(name) {
            if rel.is_empty() {
                var.owned = var.owns_on_write;
                var.taken = false;
                if var.ty.is_none() {
                    var.ty = val.ty.clone();
                }
            }
            for (k, v) in &val.prov {
                add_path(&mut var.prov, &prefixed(rel, k), v);
            }
        }
        self.bind_aliases(&prefixed(name, rel), value, ty.as_ref().or(val.ty.as_ref()));
    }

    fn declare(
        &mut self,
        name: &str,
        ownership: Ownership,
        declared: &Type,
        val: Val,
        value: Option<&Expr>,
    ) {
        let ty = if *declared != Type::Infer {
            Some(declared.clone())
        } else {
            val.ty.clone()
        };
        let borrows = matches!(ownership, Ownership::View | Ownership::Inout) && !val.temp;
        let owner = !borrows && !val.borrowed;
        let previous = self
            .state
            .scopes
            .last_mut()
            .filter(|s| s.contains_key(name))
            .and_then(|s| Rc::make_mut(s).remove(name));
        if let Some(prev) = previous {
            self.drop_var(&prev);
        }
        let var = Var {
            prov: val.prov,
            ty: ty.clone(),
            owned: owner,
            owns_on_write: owner,
            drops_on_write: ownership != Ownership::View,
            taken: false,
            param: None,
        };
        if let Some(scope) = self.state.scopes.last_mut() {
            Rc::make_mut(scope).insert(name.to_string(), var);
        }
        if let Some(value) = value {
            self.bind_aliases(name, value, ty.as_ref());
        }
    }

    fn stmts(&mut self, stmts: &'a [Stmt]) {
        for s in stmts {
            if !self.live {
                return;
            }
            self.sites.enter();
            self.stmt(s);
            self.sites.leave();
        }
    }

    fn block(&mut self, stmts: &'a [Stmt]) -> Val {
        self.sites.enter();
        self.state.scopes.push(Scope::default());
        let val = match stmts.split_last() {
            Some((
                Stmt {
                    kind: StmtKind::Expr(e),
                    ..
                },
                init,
            )) => {
                self.stmts(init);
                if self.live {
                    let mut v = self.consume(e);
                    v.temp = true;
                    v
                } else {
                    Val::default()
                }
            }
            _ => {
                self.stmts(stmts);
                Val::default()
            }
        };
        self.pop_scope();
        self.sites.leave();
        val
    }

    fn stmt(&mut self, s: &'a Stmt) {
        match &s.kind {
            StmtKind::GhostLet { .. } => {}
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => {
                let val = if matches!(ownership, Ownership::View | Ownership::Inout) {
                    self.eval(value)
                } else {
                    self.consume(value)
                };
                if self.live {
                    if let (Ownership::Own, ExprKind::Var(source)) = (ownership, &value.kind) {
                        if self.var(source).is_some_and(|v| {
                            v.param.is_some_and(|i| self.inout.contains(&i))
                                && v.ty
                                    .as_ref()
                                    .is_some_and(|ty| self.types.drop_info.needs_drop(ty))
                        }) {
                            self.var_mut(source).unwrap().prov.clear();
                        }
                    }
                    self.finish_unpack(value);
                    self.declare(name, *ownership, ty, val, Some(value));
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
                let val = self.matching(scrutinee, arms);
                if self.live {
                    self.declare(name, *ownership, ty, val, None);
                    for arm in arms {
                        if let Some(Stmt {
                            kind: StmtKind::Expr(v),
                            ..
                        }) = arm.body.last()
                        {
                            self.bind_aliases(name, v, None);
                        }
                    }
                }
            }
            StmtKind::Assign { name, value } => self.write(name, "", value),
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => self.write(target, &fields.join("."), value),
            StmtKind::PlaceAssign { target, value } => {
                let place = self.eval(target);
                let val = self.consume(value);
                let Some((name, rel, through)) = self.place_target(target) else {
                    return;
                };
                let Some(var) = self.var(&name) else { return };
                let root = var.param;
                let old = place.all();
                if var.drops_on_write && self.overwrite_free(&old, place.ty.as_ref(), root, &rel) {
                    self.facts
                        .unreplaced
                        .extend(root.filter(|&pi| carries(&val.prov, pi, &rel)));
                }
                let set = blur(&val.all());
                self.store(&prefixed(&name, &rel), &set);
                if through {
                    self.mem_store(&old, None, &set);
                }
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => {
                let idx = self.eval(index);
                self.discard_temp(&idx);
                let val = self.consume(value);
                let Some(var) = self.var(array) else {
                    return;
                };
                let elem = match &var.ty {
                    Some(Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e)) => {
                        Some((**e).clone())
                    }
                    _ => None,
                };
                let elem = elem.and_then(|t| {
                    fields
                        .iter()
                        .try_fold(t, |t, f| self.types.field_ty(&t, f, self.crate_name))
                });
                let (root, drops) = (var.param, var.drops_on_write);
                let through = !matches!(var.ty, Some(Type::Array(..) | Type::NamedArray(..)));
                let old = flatten(&var.prov);
                if drops && self.overwrite_free(&old, elem.as_ref(), root, "") {
                    self.facts
                        .unreplaced
                        .extend(root.filter(|&pi| carries(&val.prov, pi, "")));
                }
                let set = blur(&val.all());
                self.store(array, &set);
                if through {
                    self.mem_store(&old, None, &set);
                }
            }
            StmtKind::Return(value) => {
                let val = self.consume(value);
                if self.live {
                    self.record_return(&val.prov, val.ty.as_ref());
                    self.exit_function();
                    self.live = false;
                }
            }
            StmtKind::Expr(value) => {
                let val = self.eval(value);
                self.discard_temp(&val);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = self.eval(cond);
                self.discard_temp(&c);
                let val = self.branches(then_body, else_body);
                self.discard_temp(&val);
            }
            StmtKind::Match { scrutinee, arms } => {
                let val = self.matching(scrutinee, arms);
                self.discard_temp(&val);
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => self.looping(test_prefix, cond, body),
            StmtKind::Break | StmtKind::Continue => {
                if let Some(depth) = self.loops.last().map(|l| l.depth) {
                    while self.state.scopes.len() > depth {
                        self.pop_scope();
                    }
                    let state = self.state.clone();
                    if let Some(l) = self.loops.last_mut() {
                        if matches!(s.kind, StmtKind::Continue) {
                            l.continues.push(state);
                        } else {
                            l.breaks.push(state);
                        }
                    }
                    self.live = false;
                }
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }

    fn branches(&mut self, then_body: &'a [Stmt], else_body: &'a [Stmt]) -> Val {
        if !self.live {
            return Val::default();
        }
        let base = self.state.clone();
        let mut outs = Vec::new();
        for body in [then_body, else_body] {
            self.state = base.clone();
            self.live = true;
            let val = self.block(body);
            if self.live {
                outs.push((self.state.clone(), val));
            }
        }
        self.merge(base, outs)
    }

    fn merge(&mut self, base: State, outs: Vec<(State, Val)>) -> Val {
        let mut outs = outs.into_iter();
        let Some((mut state, mut val)) = outs.next() else {
            self.state = base;
            self.live = false;
            return Val::default();
        };
        for (s, v) in outs {
            join(&mut state, &s);
            val.absorb(&v);
            if val.ty != v.ty {
                val.ty = None;
            }
            val.borrowed &= v.borrowed;
        }
        self.state = state;
        self.live = true;
        val.temp = true;
        val
    }

    fn matching(&mut self, scrutinee: &'a Expr, arms: &'a [MatchArm]) -> Val {
        let scr = self.eval(scrutinee);
        if !self.live || arms.is_empty() {
            self.discard_temp(&scr);
            return Val::default();
        }
        if let [arm] = arms {
            if matches!(scrutinee.kind, ExprKind::Bool(_))
                && arm.pattern.is_none()
                && arm.binding.is_none()
            {
                self.state.scopes.push(Scope::default());
                let mut val = self.block(&arm.body);
                self.pop_scope();
                val.temp = true;
                return val;
            }
        }
        let base = self.state.clone();
        let mut outs = Vec::new();
        for arm in arms {
            self.state = base.clone();
            self.live = true;
            let mut scope = BTreeMap::new();
            let variant_payload = arm.pattern.as_ref().and_then(|p| match &p.kind {
                ExprKind::EnumVariant {
                    enum_name, variant, ..
                } => {
                    self.types
                        .variant_payload(enum_name, variant, scr.ty.as_ref(), self.crate_name)
                }
                _ => None,
            });
            let can_transfer = match scr.ty.as_ref() {
                Some(Type::Enum(name) | Type::Generic { name, .. }) => {
                    self.types.drop_info.decl(name).is_none()
                        && self
                            .types
                            .drop_info
                            .decl(&crate::canonical_key(self.crate_name, name))
                            .is_none()
                }
                _ => false,
            };
            let payload_free = can_transfer && matches!(variant_payload, Some(None));
            let payload = variant_payload.flatten();
            let owned = !arm.inout
                && can_transfer
                && !scr.borrowed
                && (scr.temp
                    || place_path(scrutinee).is_some_and(|path| {
                        self.var(&split_root(path).0).is_some_and(|v| v.owned)
                    }));
            let transfer = owned && arm.binding.is_some() && payload.is_some();
            let consumes = owned
                && arm.pattern.is_some()
                && scr
                    .ty
                    .as_ref()
                    .is_some_and(|t| self.types.drop_info.needs_drop(t));
            if transfer || consumes {
                self.mark_moved(scrutinee, scr.ty.as_ref());
            }
            if !transfer && !payload_free && (scr.temp || consumes) {
                let hidden = format!("{}{}", SCRUTINEE, self.state.scopes.len());
                scope.insert(
                    hidden,
                    Var {
                        prov: scr.prov.clone(),
                        ty: scr.ty.clone(),
                        owned: true,
                        owns_on_write: true,
                        drops_on_write: true,
                        taken: false,
                        param: None,
                    },
                );
            }
            if let Some(binding) = &arm.binding {
                let prov = match arm.pattern.as_ref().map(|p| &p.kind) {
                    Some(ExprKind::EnumVariant { variant, .. }) => {
                        payload_paths(&scr.prov, variant)
                    }
                    _ => scr
                        .prov
                        .iter()
                        .map(|(path, atoms)| (path.clone(), blur(atoms)))
                        .collect(),
                };
                scope.insert(
                    binding.clone(),
                    Var {
                        prov,
                        ty: payload,
                        owned: transfer,
                        owns_on_write: transfer,
                        drops_on_write: transfer || arm.inout,
                        taken: false,
                        param: None,
                    },
                );
            }
            self.state.scopes.push(Rc::new(scope));
            if let Some(binding) = &arm.binding {
                for p in self.storage(scrutinee) {
                    let ident = Expr {
                        kind: ExprKind::Var(p),
                        span: scrutinee.span,
                    };
                    self.bind_aliases(binding, &ident, None);
                }
            }
            let val = self.block(&arm.body);
            self.pop_scope();
            if self.live {
                outs.push((self.state.clone(), val));
            }
        }
        self.merge(base, outs)
    }

    fn looping(&mut self, test_prefix: &'a [Stmt], cond: &'a Expr, body: &'a [Stmt]) {
        let key = self.sites.loop_id();
        let mut entry = self.state.clone();
        if let Some((links, cached, exit, breaks)) = self.loop_cache.get(&key) {
            let mut grown = cached.clone();
            join(&mut grown, &entry);
            if *links == self.aliases.len() && grown == *cached {
                let (exit, breaks) = (exit.clone(), breaks.clone());
                self.finish_loop(exit, breaks);
                return;
            }
            entry = grown;
        }
        self.looping += 1;
        loop {
            self.sites.next = 0;
            let links = self.aliases.len();
            self.state = entry.clone();
            self.live = true;
            self.state.scopes.push(Scope::default());
            self.stmts(test_prefix);
            let c = self.eval(cond);
            self.discard_temp(&c);
            self.pop_scope();
            if !self.live {
                self.looping -= 1;
                return;
            }
            let exit = self.state.clone();
            self.loops.push(Loop {
                depth: self.state.scopes.len(),
                breaks: Vec::new(),
                continues: Vec::new(),
            });
            let val = self.block(body);
            self.discard_temp(&val);
            let frame = self.loops.pop().expect("active loop");
            let breaks = frame.breaks;
            let mut next = entry.clone();
            for state in &frame.continues {
                join(&mut next, state);
            }
            if self.live {
                join(&mut next, &self.state);
            }
            if next == entry && links == self.aliases.len() {
                self.loop_cache
                    .insert(key, (links, entry, exit.clone(), breaks.clone()));
                self.looping -= 1;
                self.finish_loop(exit, breaks);
                return;
            }
            entry = next;
        }
    }

    fn finish_loop(&mut self, mut exit: State, breaks: Vec<State>) {
        for b in &breaks {
            join(&mut exit, b);
        }
        self.state = exit;
        self.live = true;
    }

    fn eval(&mut self, e: &'a Expr) -> Val {
        if !self.live {
            return Val::default();
        }
        match &e.kind {
            ExprKind::Quantifier { .. } => Val::scalar(Type::Bool),
            ExprKind::Int(_) => Val::scalar(Type::I64),
            ExprKind::SpecInt(_) => Val::scalar(Type::U64),
            ExprKind::Closure(_) | ExprKind::RefSubject(_) => Val::default(),
            ExprKind::Float(_) => Val::scalar(Type::F64),
            ExprKind::Bool(_) => Val::scalar(Type::Bool),
            ExprKind::Unit => Val::scalar(Type::Unit),
            ExprKind::Str(_) => Val::scalar(Type::Slice(Box::new(Type::U8))),
            ExprKind::Var(v) => match self.var(v) {
                Some(var) => Val {
                    prov: var.prov.clone(),
                    ty: var.ty.clone(),
                    borrowed: !var.owns_on_write && (var.param.is_none() || !var.drops_on_write),
                    ..Val::default()
                },
                None => self
                    .types
                    .const_ty(self.crate_name, v)
                    .map(Val::scalar)
                    .unwrap_or_default(),
            },
            ExprKind::FieldAccess(base, field) => {
                let mut b = self.eval(base);
                if field == "len"
                    && matches!(
                        b.ty,
                        Some(Type::Slice(_) | Type::Array(..) | Type::NamedArray(..))
                    )
                {
                    self.discard_temp(&b);
                    return Val::scalar(Type::I64);
                }
                let ty =
                    b.ty.as_ref()
                        .and_then(|t| self.types.field_ty(t, field, self.crate_name));
                let prov = project(&b.prov, field);
                let temp = b.temp
                    && ty
                        .as_ref()
                        .is_some_and(|t| self.types.drop_info.needs_drop(t));
                if temp {
                    self.refine(&mut b.prov, b.ty.as_ref(), field);
                    b.prov.retain(|path, _| under(path, field).is_none());
                }
                self.discard_temp(&b);
                Val {
                    prov,
                    ty,
                    temp,
                    borrowed: b.borrowed,
                    cell: b.cell,
                }
            }
            ExprKind::Index(base, index) => {
                let b = self.eval(base);
                self.discard_temp(&b);
                let i = self.eval(index);
                self.discard_temp(&i);
                let ty = match &b.ty {
                    Some(Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el)) => {
                        Some((**el).clone())
                    }
                    _ => None,
                };
                let mut set = b.all();
                if !matches!(b.ty, Some(Type::Array(..) | Type::NamedArray(..))) {
                    let held = self.mem_load(&set, None);
                    join_atoms(&mut set, held);
                }
                Val::whole(&set, ty)
            }
            ExprKind::BinOp(..) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    rights.push((*op, r.as_ref()));
                    cur = l;
                }
                let mut acc = self.eval(cur);
                self.discard_temp(&acc);
                let mut set = acc.all();
                for (op, r) in rights.into_iter().rev() {
                    let v = self.eval(r);
                    self.discard_temp(&v);
                    join_atoms(&mut set, v.all());
                    if matches!(
                        op,
                        BinOp::Eq
                            | BinOp::Ne
                            | BinOp::Lt
                            | BinOp::Le
                            | BinOp::Gt
                            | BinOp::Ge
                            | BinOp::And
                            | BinOp::Or
                    ) {
                        acc.ty = Some(Type::Bool);
                    }
                }
                Val::whole(&set, acc.ty)
            }
            ExprKind::UnOp(op, x) => {
                let v = self.eval(x);
                let ty = if *op == UnOp::Not {
                    Some(Type::Bool)
                } else {
                    v.ty.clone()
                };
                Val::whole(&v.all(), ty)
            }
            ExprKind::Cast(x, ty) => {
                let v = self.eval(x);
                Val::whole(&v.all(), Some(ty.clone()))
            }
            ExprKind::Try(x) => {
                let v = self.consume(x);
                let (ty, prov) = match &v.ty {
                    Some(Type::Generic { args, .. }) => match args.as_slice() {
                        [ok, _] => {
                            if self.live {
                                self.record_return(
                                    &variant_paths("Err", &payload_paths(&v.prov, "Err")),
                                    v.ty.as_ref(),
                                );
                            }
                            (Some(ok.clone()), payload_paths(&v.prov, "Ok"))
                        }
                        [some] => (Some(some.clone()), payload_paths(&v.prov, "Some")),
                        _ => (None, v.prov),
                    },
                    _ => (None, v.prov),
                };
                if self.live {
                    let saved = self.state.clone();
                    self.exit_function();
                    self.state = saved;
                }
                Val {
                    temp: true,
                    ty,
                    prov,
                    ..Val::default()
                }
            }
            ExprKind::ArrayRepeat(x, n) => {
                let v = self.consume(x);
                let ty = v.ty.clone().map(|t| Type::Array(Box::new(t), *n));
                Val {
                    temp: true,
                    ..Val::whole(&v.all(), ty)
                }
            }
            ExprKind::ArrayRepeatConst(x, n) => {
                let v = self.consume(x);
                let ty =
                    v.ty.clone()
                        .map(|t| Type::NamedArray(Box::new(t), n.clone()));
                Val {
                    temp: true,
                    ..Val::whole(&v.all(), ty)
                }
            }
            ExprKind::ArrayLit(xs) => {
                let mut out = Val {
                    temp: true,
                    ..Val::default()
                };
                let mut elem = None;
                for (i, x) in xs.iter().enumerate() {
                    let v = self.consume(x);
                    add_path(&mut out.prov, "", &blur(&v.all()));
                    if i == 0 {
                        elem = v.ty;
                    }
                }
                out.ty = elem.map(|t| Type::Array(Box::new(t), xs.len()));
                out
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let mut out = Val {
                    temp: true,
                    ..Val::default()
                };
                let infer =
                    type_args.is_empty() && word_ast::tuple_arity(name) == Some(fields.len());
                let mut args = type_args.clone();
                for (field, x) in fields {
                    let v = self.consume(x);
                    if infer {
                        args.push(v.ty.unwrap_or(Type::Infer));
                    }
                    for (k, set) in &v.prov {
                        add_path(&mut out.prov, &prefixed(field, k), set);
                    }
                }
                out.ty = Some(if infer {
                    crate::types::inferred_tuple(name, args)
                } else if args.is_empty() {
                    Type::Struct(name.clone())
                } else {
                    Type::Generic {
                        name: name.clone(),
                        args,
                    }
                });
                out
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                let ty = if type_args.is_empty() {
                    Type::Enum(enum_name.clone())
                } else {
                    Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    }
                };
                let prov = payload
                    .as_deref()
                    .map(|p| variant_paths(variant, &self.consume(p).prov))
                    .unwrap_or_default();
                Val {
                    temp: true,
                    ty: Some(ty),
                    prov,
                    ..Val::default()
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let c = self.eval(cond);
                self.discard_temp(&c);
                self.branches(then_body, else_body)
            }
            ExprKind::MatchExpr { scrutinee, arms } => self.matching(scrutinee, arms),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(callee, args, type_args),
            ExprKind::NewResource { .. } => Val::default(),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => self.method(receiver, method, args, type_args),
        }
    }

    fn method(
        &mut self,
        receiver: &'a Expr,
        method: &str,
        args: &'a [Expr],
        type_args: &'a [Type],
    ) -> Val {
        let all: Vec<&'a Expr> = std::iter::once(receiver).chain(args).collect();
        let vals: Vec<_> = all.iter().map(|a| self.eval(a)).collect();
        let target = {
            let mut targets = self
                .sigs
                .method_targets(method, all.len(), vals[0].ty.as_ref());
            match (targets.next(), targets.next()) {
                (Some(key), None) => Some(key),
                _ => None,
            }
        };
        match target {
            Some(key) => self.apply_user_call(key, &all, type_args, vals),
            None => {
                let mut out = Val {
                    temp: true,
                    ..Val::default()
                };
                for v in vals {
                    let sources = v.all();
                    self.dereference(&sources);
                    self.facts.opaque_inputs.extend(params_of(&sources));
                    self.discard_temp(&v);
                    add_path(&mut out.prov, "", &blur(&sources));
                }
                out
            }
        }
    }

    fn call(&mut self, callee: &str, args: &'a [Expr], type_args: &'a [Type]) -> Val {
        if let Some(rule) = mem_rule(callee) {
            return self.intrinsic(callee, rule, args, type_args);
        }
        if let Some(transform) =
            IntegerTransform::from_name(callee).filter(|_| self.resolve(callee).is_none())
        {
            let mut set = Atoms::new();
            let mut operand = None;
            for a in args {
                let val = self.eval(a);
                self.discard_temp(&val);
                join_atoms(&mut set, val.all());
                operand = operand.or(val.ty);
            }
            return Val::whole(&set, Some(transform.result(operand)));
        }
        match callee {
            "fmt.float_byte" | "math.sqrt_f64" => {
                self.intrinsic(callee, MemRule::Pure, args, type_args)
            }
            "slice.set" | "slice.store_i64" => {
                let vals: Vec<Val> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        if i == 2 {
                            self.consume(a)
                        } else {
                            self.eval(a)
                        }
                    })
                    .collect();
                if let (Some(dst), Some(ptr), Some(v)) = (args.first(), vals.first(), vals.get(2)) {
                    let set = blur(&v.all());
                    self.mem_store(&ptr.all(), None, &set);
                    for p in self.storage(dst) {
                        self.store(&p, &set);
                    }
                }
                Val::scalar(Type::Unit)
            }
            "slice.from_array" | "slice.from_buf" | "slice.sub" | "slice.subslice"
            | "slice.get" | "slice.load_i64" | "slice.ptr" => {
                let vals: Vec<Val> = args.iter().map(|a| self.eval(a)).collect();
                vals.iter().skip(1).for_each(|v| self.discard_temp(v));
                let Some(first) = vals.first() else {
                    return Val::default();
                };
                let mut set = first.all();
                if callee == "slice.from_buf" {
                    self.dereference(&set);
                }
                if let Some(a) = args.first() {
                    for p in self.storage(a) {
                        join_atoms(&mut set, self.lookup_all(&p));
                    }
                }
                if matches!(callee, "slice.get" | "slice.load_i64") {
                    let held = self.mem_load(&set, None);
                    join_atoms(&mut set, held);
                }
                let elem = match &first.ty {
                    Some(Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el)) => {
                        Some(el.clone())
                    }
                    _ => None,
                };
                let ty = match callee {
                    "slice.from_buf" => Some(Type::Slice(Box::new(Type::U8))),
                    "slice.load_i64" | "slice.ptr" => Some(Type::I64),
                    "slice.get" => elem.map(|e| *e),
                    _ => elem.map(Type::Slice),
                };
                Val::whole(&set, ty)
            }
            "thread.spawn" => {
                let target = match args.first().map(|a| &a.kind) {
                    Some(ExprKind::Var(name)) => self.resolve(name),
                    _ => None,
                };
                let passed: Vec<&'a Expr> = args.iter().skip(1).collect();
                match target {
                    Some(key) => {
                        self.user_call(&key, &passed, &[]);
                    }
                    None => {
                        for a in passed {
                            let v = self.eval(a);
                            self.discard_temp(&v);
                        }
                    }
                }
                Val {
                    temp: true,
                    ..Val::default()
                }
            }
            _ => match self.resolve(callee) {
                Some(key) if self.summaries.contains_key(&key) => {
                    let all: Vec<&'a Expr> = args.iter().collect();
                    self.user_call(&key, &all, type_args)
                }
                resolved => {
                    let mut set = Atoms::new();
                    for a in args {
                        let v = self.eval(a);
                        self.discard_temp(&v);
                        join_atoms(&mut set, v.all());
                    }
                    let ty = resolved.and_then(|k| self.sigs.ret_tys.get(&k).cloned());
                    if !callee.starts_with("__iface::") {
                        set.clear();
                    }
                    Val {
                        temp: true,
                        ..Val::whole(&set, ty)
                    }
                }
            },
        }
    }

    fn intrinsic(
        &mut self,
        callee: &str,
        rule: MemRule,
        args: &'a [Expr],
        type_args: &'a [Type],
    ) -> Val {
        let vals: Vec<Val> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                if callee == "mem.put" && i == 2 {
                    Val {
                        temp: false,
                        ..self.consume(a)
                    }
                } else {
                    self.eval(a)
                }
            })
            .collect();
        if !self.live {
            return Val::default();
        }
        let atoms = |i: usize| vals.get(i).map(Val::all).unwrap_or_default();
        let offset = |i: usize| args.get(i).and_then(const_offset);
        let elem = type_args.first().cloned();
        match rule {
            MemRule::Pure | MemRule::Alloc | MemRule::Free | MemRule::Realloc => {}
            MemRule::Move { dst, src } => {
                self.dereference(&atoms(dst));
                self.dereference(&atoms(src));
            }
            MemRule::Load { .. }
            | MemRule::Store { .. }
            | MemRule::Exchange { .. }
            | MemRule::Place
            | MemRule::Synchronize
            | MemRule::Address
            | MemRule::Opaque => {
                self.dereference(&atoms(0));
            }
        }
        let out = match rule {
            MemRule::Pure if callee == "math.sqrt_f64" => Val::scalar(Type::F64),
            MemRule::Pure => Val::scalar(Type::I64),
            MemRule::Synchronize => Val::scalar(Type::Unit),
            MemRule::Alloc => Val::holding(&Atoms::from([self.site()]), Some(Type::I64)),
            MemRule::Realloc => {
                let old = atoms(0);
                let held = self.mem_load(&old, None);
                self.explicit_free(&old);
                let fresh = Atoms::from([self.site()]);
                self.mem_store(&fresh, None, &blur(&held));
                Val::holding(&fresh, Some(Type::I64))
            }
            MemRule::Free => {
                self.explicit_free(&atoms(0));
                Val::scalar(Type::Unit)
            }
            MemRule::Address => Val::whole(&atoms(0), elem.map(|t| Type::Slice(Box::new(t)))),
            MemRule::Load { word } => {
                let set = self.mem_load(&atoms(0), offset(1).filter(|_| word));
                let ty = if callee.starts_with("atomic.") || callee.contains(".load_") {
                    Some(Type::I64)
                } else {
                    elem
                };
                Val {
                    temp: true,
                    ..Val::holding(&set, ty)
                }
            }
            MemRule::Place => {
                let ptr = atoms(0);
                let set = blur(&self.mem_load(&ptr, None));
                Val {
                    borrowed: true,
                    cell: ptr,
                    ..Val::holding(&set, elem)
                }
            }
            MemRule::Store { value, word } => {
                self.mem_store(&atoms(0), offset(1).filter(|_| word), &atoms(value));
                Val::scalar(Type::Unit)
            }
            MemRule::Exchange { value } => {
                let ptr = atoms(0);
                let held = self.mem_load(&ptr, offset(1));
                self.mem_store(&ptr, None, &atoms(value));
                Val::whole(&held, Some(Type::I64))
            }
            MemRule::Move { dst, src } => {
                let held = self.mem_load(&atoms(src), None);
                self.mem_store(&atoms(dst), None, &blur(&held));
                Val::scalar(Type::Unit)
            }
            MemRule::Opaque => {
                let mut all = Atoms::new();
                for v in &vals {
                    join_atoms(&mut all, v.all());
                }
                let held = self.reach(&all);
                join_atoms(&mut all, held);
                let all = blur(&all);
                for v in &vals {
                    self.mem_store(&blur(&v.all()), None, &all);
                }
                self.state.buffers.store_unnamed(&all);
                Val {
                    temp: true,
                    ..Val::holding(&all, None)
                }
            }
        };
        vals.iter().for_each(|v| self.discard_temp(v));
        out
    }

    fn dereference(&mut self, set: &Atoms) {
        for atom in set {
            match atom {
                Atom::Param {
                    param, path, exact, ..
                } => {
                    self.facts.derefs.insert(*param);
                    record_param_field(
                        &mut self.facts.derefs_fields,
                        *param,
                        (*exact && !path.is_empty()).then(|| path.to_string()),
                    );
                }
                Atom::Memory(param) => {
                    self.facts.memory.derefs.insert(*param);
                }
                Atom::Site { .. } | Atom::Saturated => {}
            }
        }
    }

    fn explicit_free(&mut self, set: &Atoms) {
        for atom in set {
            match atom {
                Atom::Param {
                    param,
                    path,
                    exact,
                    current,
                } => {
                    self.free_place(*param, path, *exact && !path.is_empty(), *current);
                    self.facts.explicit.insert(*param);
                }
                Atom::Memory(param) => {
                    self.facts.memory.frees.insert(*param);
                    self.facts.memory.explicit_frees.insert(*param);
                }
                Atom::Site { .. } | Atom::Saturated => {}
            }
        }
    }

    fn free_place(&mut self, pi: usize, path: &str, precise: bool, current: bool) {
        self.facts.frees.insert(pi);
        record_param_field(
            &mut self.facts.frees_fields,
            pi,
            precise.then(|| path.to_string()),
        );
        if !precise {
            self.facts.unreplaced.insert(pi);
        } else if current {
            self.state.pending.insert((pi, path.to_string()));
        } else {
            self.state.freed.insert((pi, path.to_string()));
        }
    }

    fn return_ty(&self, f: &FnDecl, vals: &[Val], type_args: &[Type]) -> Option<Type> {
        if f.type_params.is_empty() {
            return Some(f.ret_ty.clone());
        }
        let bound: Vec<Type> = f
            .type_params
            .iter()
            .enumerate()
            .map(|(i, name)| {
                type_args
                    .get(i)
                    .cloned()
                    .or_else(|| {
                        f.params.iter().zip(vals).find_map(|(p, v)| match &p.ty {
                            Type::TypeParam(n) if n == name => v.ty.clone(),
                            _ => None,
                        })
                    })
                    .unwrap_or(Type::Infer)
            })
            .collect();
        let ty = substitute(&f.ret_ty, &f.type_params, &bound);
        let mut stack = vec![&ty];
        while let Some(t) = stack.pop() {
            match t {
                Type::Infer => return None,
                Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => stack.push(e),
                Type::Generic { args, .. } => stack.extend(args),
                _ => {}
            }
        }
        Some(ty)
    }

    fn user_call(&mut self, key: &str, args: &[&'a Expr], type_args: &[Type]) -> Val {
        let vals = args.iter().map(|a| self.eval(a)).collect();
        self.apply_user_call(key, args, type_args, vals)
    }

    fn apply_user_call(
        &mut self,
        key: &str,
        args: &[&'a Expr],
        type_args: &[Type],
        vals: Vec<Val>,
    ) -> Val {
        if !self.live {
            return Val::default();
        }
        let decl = self.sigs.fns.get(key).and_then(|fs| fs.first()).copied();
        let ty = match decl {
            Some(f) => self.return_ty(f, &vals, type_args),
            None => self.sigs.ret_tys.get(key).cloned(),
        };
        let borrowed =
            decl.is_some_and(|f| matches!(f.ret_ownership, Ownership::View | Ownership::Inout));
        let summaries = self.summaries;
        let Some(csum) = summaries.get(key) else {
            return Val {
                ty,
                temp: !borrowed,
                borrowed,
                ..Val::default()
            };
        };

        for &i in &csum.derefs_params {
            let Some(val) = vals.get(i) else { continue };
            if let Some(Some(fields)) = csum.derefs_param_fields.get(&i) {
                for path in fields {
                    self.dereference(&flatten(&project(&val.prov, path)));
                }
            } else {
                self.dereference(&val.all());
            }
        }
        for &pidx in &csum.frees_params {
            if let (Some(arg), Some(val)) = (args.get(pidx), vals.get(pidx)) {
                self.callee_frees(csum, pidx, arg, val);
            }
        }
        for &pidx in &csum.mutates_params {
            if let Some((root, rel)) = args.get(pidx).and_then(|a| place_path(a)).map(split_root) {
                if let Some(var) = self.var_mut(&root) {
                    let pointer = var.ty.as_ref().is_some_and(Type::is_numeric);
                    for (k, set) in &mut var.prov {
                        if overlaps(k, &rel) {
                            *set = if pointer {
                                blur(set)
                            } else {
                                std::mem::take(set).into_iter().map(shifted).collect()
                            };
                        }
                    }
                }
            }
        }

        let passed: Vec<Atoms> = vals.iter().map(Val::all).collect();
        let entry = self.entry_memory(csum, &passed);
        for i in &csum.memory.derefs {
            if let Some(held) = entry.get(i) {
                self.dereference(held);
            }
        }
        for i in &csum.opaque_inputs {
            let Some(set) = passed.get(*i).filter(|s| !s.is_empty()) else {
                continue;
            };
            for source in
                MemorySource::of(set).chain(entry.get(i).into_iter().flat_map(MemorySource::of))
            {
                match source {
                    MemorySource::Param(i) => {
                        self.facts.opaque_inputs.insert(i);
                    }
                    MemorySource::Memory(i) => {
                        self.facts.memory.frees.insert(i);
                        self.facts.memory.explicit_frees.insert(i);
                    }
                }
            }
        }
        let value = |i: &usize| passed.get(*i).cloned().unwrap_or_default();
        let held = |i: &usize| entry.get(i).cloned().unwrap_or_default();
        let resolve = |srcs: &BTreeSet<MemorySource>| {
            let mut out = Atoms::new();
            for src in srcs {
                join_atoms(
                    &mut out,
                    match src {
                        MemorySource::Param(i) => value(i),
                        MemorySource::Memory(i) => held(i),
                    },
                );
            }
            blur(&out)
        };

        let mut stores: BTreeMap<(usize, &str), Atoms> = BTreeMap::new();
        for ((dst, rel), srcs) in &csum.param_stores {
            for src in srcs {
                join_atoms(stores.entry((*dst, rel)).or_default(), value(src));
            }
        }
        for ((dst, rel), srcs) in &csum.memory.loads {
            for src in srcs {
                join_atoms(stores.entry((*dst, rel)).or_default(), held(src));
            }
        }
        for ((dst, rel), set) in stores {
            let (Some(arg), Some(val)) = (args.get(dst), vals.get(dst)) else {
                continue;
            };
            let set = blur(&set);
            let direct = place_path(arg).is_some();
            for p in self.storage(arg) {
                let target = if direct { prefixed(&p, rel) } else { p };
                self.store(&target, &set);
            }
            if !val.cell.is_empty() {
                self.mem_store(&blur(&val.cell), None, &set);
            }
        }
        for (dst, srcs) in &csum.memory.stores {
            let mut cells = value(dst);
            if csum.memory.indirect_writes.contains(dst) {
                let nested = self.reach(&cells);
                join_atoms(&mut cells, nested);
            }
            self.mem_store(&blur(&cells), None, &resolve(srcs));
        }
        for pidx in &csum.memory.frees {
            let freed = held(pidx);
            self.free_whole(&freed);
            if csum.memory.explicit_frees.contains(pidx) {
                self.mark_explicit(&freed);
            }
        }

        for (i, (arg, val)) in args.iter().zip(&vals).enumerate() {
            let mode = decl.and_then(|f| f.params.get(i)).map(|p| p.ownership);
            let takes = matches!(mode, Some(Ownership::Copy | Ownership::Own))
                && decl
                    .and_then(|f| f.params.get(i))
                    .is_some_and(|p| !has_type_param(&p.ty) && self.may_drop(Some(&p.ty)));
            if takes {
                self.mark_moved(arg, val.ty.as_ref());
            } else {
                self.discard_temp(val);
            }
        }

        let mut prov = Paths::new();
        for (path, sources) in &csum.return_sources {
            add_path(&mut prov, path, &resolve(sources));
        }
        let cell = if borrowed {
            flatten(&prov)
        } else {
            Atoms::new()
        };
        if csum.transitive_effects.contains("mem") || csum.transitive_effects.contains("raw_mem") {
            let fresh = self.site();
            self.mem_store(
                &blur(&Atoms::from([fresh.clone()])),
                None,
                &resolve(&csum.memory.result),
            );
            add_path(&mut prov, "", &Atoms::from([fresh]));
        }
        Val {
            temp: !borrowed,
            borrowed,
            cell,
            prov,
            ty,
        }
    }

    fn entry_memory(&self, csum: &FnSummary, passed: &[Atoms]) -> BTreeMap<usize, Atoms> {
        let flow = &csum.memory;
        let sources = flow.stores.values().flatten().chain(&flow.result);
        let mut used: Params = sources
            .filter_map(|s| match s {
                MemorySource::Memory(i) => Some(*i),
                MemorySource::Param(_) => None,
            })
            .collect();
        used.extend(
            flow.frees
                .iter()
                .chain(&flow.derefs)
                .chain(&csum.opaque_inputs)
                .chain(&flow.returns)
                .chain(flow.loads.values().flatten()),
        );
        let reached = |i: usize| -> Atoms {
            let set = passed.get(i).cloned().unwrap_or_default();
            let mut out = self.reach(&set);
            join_atoms(&mut out, set);
            out
        };
        let mut entry: BTreeMap<usize, Atoms> = used
            .iter()
            .filter(|i| **i < passed.len())
            .map(|&i| (i, self.reach(&passed[i])))
            .collect();
        loop {
            let mut grown = entry.clone();
            for (&i, held) in &mut grown {
                let cells = Buffers::cells_of(&reached(i));
                for (&dst, srcs) in flow.stores.iter().filter(|(d, _)| **d != i) {
                    if Buffers::cells_of(&reached(dst)).is_disjoint(&cells) {
                        continue;
                    }
                    for src in srcs {
                        let set = match src {
                            MemorySource::Param(p) => passed.get(*p),
                            MemorySource::Memory(p) => entry.get(p),
                        };
                        join_atoms(held, set.map(blur).unwrap_or_default());
                    }
                }
            }
            if grown == entry {
                return entry;
            }
            entry = grown;
        }
    }

    fn mark_explicit(&mut self, set: &Atoms) {
        for atom in set {
            match atom {
                Atom::Param { param, .. } => {
                    self.facts.explicit.insert(*param);
                }
                Atom::Memory(param) => {
                    self.facts.memory.explicit_frees.insert(*param);
                }
                Atom::Site { .. } | Atom::Saturated => {}
            }
        }
    }

    fn callee_frees(&mut self, csum: &FnSummary, pidx: usize, arg: &Expr, val: &Val) {
        let replaced = csum.replaces_params.contains(&pidx);
        let explicit = csum.explicit_frees.contains(&pidx);
        let fields = csum.frees_param_fields.get(&pidx).and_then(|o| o.as_ref());
        let whole = BTreeSet::from([String::new()]);
        let place = place_path(arg).map(split_root);
        let owner = place
            .as_ref()
            .and_then(|(root, _)| self.var(root))
            .and_then(|v| v.param);
        for rel in fields.unwrap_or(&whole) {
            let at = place.as_ref().map(|(_, rest)| prefixed(rest, rel));
            for atom in &flatten(&project(&val.prov, rel)) {
                match atom {
                    Atom::Param {
                        param,
                        path,
                        exact,
                        current,
                    } => {
                        let named = *exact && !path.is_empty();
                        let in_place = replaced
                            && *exact
                            && owner == Some(*param)
                            && at.as_deref() == Some(&**path);
                        if in_place {
                            self.facts.frees.insert(*param);
                            let field = (named && fields.is_some()).then(|| path.to_string());
                            record_param_field(&mut self.facts.frees_fields, *param, field);
                            self.detach(*param, path);
                            self.state.freed.insert((*param, path.to_string()));
                        } else {
                            let precise = named && (fields.is_some() || replaced);
                            self.free_place(*param, path, precise, *current);
                        }
                        if explicit {
                            self.facts.explicit.insert(*param);
                        }
                    }
                    Atom::Memory(param) => {
                        self.facts.memory.frees.insert(*param);
                        if explicit {
                            self.facts.memory.explicit_frees.insert(*param);
                        }
                    }
                    Atom::Site { .. } | Atom::Saturated => {}
                }
            }
        }
        if let Some((root, rest)) = place.filter(|_| replaced) {
            for rel in fields.unwrap_or(&whole) {
                self.vacate(&root, &prefixed(&rest, rel));
            }
        }
    }
}

fn split_root(path: String) -> (String, String) {
    match path.split_once('.') {
        Some((root, rel)) => (root.to_string(), rel.to_string()),
        None => (path, String::new()),
    }
}

fn shifted(atom: Atom) -> Atom {
    match atom {
        Atom::Site { id, .. } => Atom::Site { id, exact: false },
        other => other,
    }
}

fn const_offset(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), l, r) => {
            let (l, r) = (const_offset(l)?, const_offset(r)?);
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                _ => l.checked_mul(r),
            }
        }
        _ => None,
    }
}
