use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use word_ast::ast::{
    BinOp, Expr, ExprKind, FnDecl, MatchArm, Ownership, Stmt, StmtKind, Type, UnOp,
};

use crate::alias::{buffer_key, place_path, storage_paths, SliceAliases};
use crate::summary::{compose_field_path, record_freed_field, resolve_callee_key, FnSummary};
use crate::types::{substitute, TypeTables};

const MAX_PATH_DEPTH: usize = 16;
const SCRUTINEE: &str = "$scrutinee";

type Params = BTreeSet<usize>;
type Paths = BTreeMap<String, Params>;
type Scope = Rc<BTreeMap<String, Var>>;

pub(crate) struct Signatures<'a> {
    pub fns: &'a HashMap<String, Vec<&'a FnDecl>>,
    pub ret_tys: &'a HashMap<String, Type>,
    pub name_to_key: &'a BTreeMap<String, String>,
}

#[derive(Default)]
pub(crate) struct FreeFacts {
    pub frees: Params,
    pub frees_fields: BTreeMap<usize, Option<BTreeSet<String>>>,
    pub explicit: Params,
    pub unreplaced: Params,
    pub param_stores: BTreeMap<(usize, String), Params>,
    pub ret_params: Params,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Origin {
    param: usize,
    path: String,
    current: bool,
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
    origin: Option<Origin>,
    source: Option<(usize, String)>,
}

#[derive(Debug, Clone, PartialEq, Default)]
struct State {
    scopes: Vec<Scope>,
    buffers: Paths,
    pending: BTreeSet<(usize, String)>,
}

#[derive(Debug, Clone, Default)]
struct Val {
    prov: Paths,
    ty: Option<Type>,
    temp: bool,
    borrowed: bool,
}

impl Val {
    fn scalar(ty: Type) -> Self {
        Val { ty: Some(ty), ..Val::default() }
    }

    fn all(&self) -> Params {
        self.prov.values().flatten().copied().collect()
    }

    fn whole(prov: Params, ty: Option<Type>) -> Self {
        let mut out = Val { ty, ..Val::default() };
        add_path(&mut out.prov, "", &prov);
        out
    }

    fn absorb(&mut self, other: &Val) {
        for (k, v) in &other.prov {
            add_path(&mut self.prov, k, v);
        }
    }
}

fn add_path(paths: &mut Paths, key: &str, set: &Params) {
    if !set.is_empty() {
        paths.entry(key.to_string()).or_default().extend(set.iter().copied());
    }
}

fn under<'a>(key: &'a str, base: &str) -> Option<&'a str> {
    if base.is_empty() {
        return Some(key);
    }
    let rest = key.strip_prefix(base)?;
    if rest.is_empty() {
        Some(rest)
    } else {
        rest.strip_prefix('.')
    }
}

fn overlaps(a: &str, b: &str) -> bool {
    under(a, b).is_some() || under(b, a).is_some()
}

fn project(paths: &Paths, rel: &str) -> Paths {
    let mut out = Paths::new();
    for (k, v) in paths {
        if under(rel, k).is_some() {
            add_path(&mut out, "", v);
        } else if let Some(rest) = under(k, rel) {
            add_path(&mut out, rest, v);
        }
    }
    out
}

fn prefixed(base: &str, rel: &str) -> String {
    let joined = compose_field_path(base, &[], rel);
    match joined.match_indices('.').nth(MAX_PATH_DEPTH) {
        Some((i, _)) => joined[..i].to_string(),
        None => joined,
    }
}

fn join_var(a: &mut Var, b: &Var) {
    for (k, v) in &b.prov {
        add_path(&mut a.prov, k, v);
    }
    if a.ty != b.ty {
        a.ty = None;
    }
    a.owned |= b.owned;
    a.drops_on_write |= b.drops_on_write;
    a.taken &= b.taken;
    a.origin = match (a.origin.take(), &b.origin) {
        (Some(x), Some(y)) => {
            if (y.param, &y.path, y.current) > (x.param, &x.path, x.current) {
                Some(y.clone())
            } else {
                Some(x)
            }
        }
        (x, y) => x.or_else(|| y.clone()),
    };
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
    for (k, v) in &b.buffers {
        add_path(&mut a.buffers, k, v);
    }
    a.pending.extend(b.pending.iter().cloned());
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
}

struct Scan<'a> {
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
    crate_name: &'a str,
    state: State,
    live: bool,
    loops: Vec<Loop>,
    loop_cache: HashMap<*const Stmt, (usize, State, State, Vec<State>)>,
    aliases: SliceAliases,
    facts: FreeFacts,
}

pub(crate) fn scan_param_frees<'a>(
    f: &'a FnDecl,
    types: &'a TypeTables,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
) -> FreeFacts {
    let mut scan = Scan {
        types,
        sigs,
        summaries,
        crate_name: &f.crate_name,
        state: State::default(),
        live: true,
        loops: Vec::new(),
        loop_cache: HashMap::new(),
        aliases: SliceAliases::default(),
        facts: FreeFacts::default(),
    };
    let mut params = BTreeMap::new();
    for (i, p) in f.params.iter().enumerate() {
        let owned = !matches!(p.ownership, Ownership::View | Ownership::Inout);
        params.insert(
            p.name.clone(),
            Var {
                prov: Paths::from([(String::new(), Params::from([i]))]),
                ty: Some(p.ty.clone()),
                owned,
                owns_on_write: owned,
                drops_on_write: p.ownership != Ownership::View,
                taken: false,
                param: Some(i),
                origin: None,
                source: None,
            },
        );
    }
    scan.state.scopes.push(Rc::new(params));
    scan.stmts(&f.body);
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
        let scope = self.state.scopes.iter_mut().rev().find(|s| s.contains_key(name))?;
        Rc::make_mut(scope).get_mut(name)
    }

    fn lookup(&self, path: &str) -> Paths {
        let (root, rel) = path.split_once('.').unwrap_or((path, ""));
        if root.starts_with('*') {
            return project(&self.state.buffers, path);
        }
        self.var(root).map(|v| project(&v.prov, rel)).unwrap_or_default()
    }

    fn lookup_all(&self, path: &str) -> Params {
        self.lookup(path).into_values().flatten().collect()
    }

    fn store(&mut self, path: &str, set: &Params) {
        if set.is_empty() {
            return;
        }
        for target in self.aliases.closure(path) {
            if target.starts_with('*') {
                add_path(&mut self.state.buffers, &target, set);
                continue;
            }
            let (root, rel) = target.split_once('.').unwrap_or((&target, ""));
            let rel = prefixed("", rel);
            let Some(var) = self.var_mut(root) else {
                continue;
            };
            add_path(&mut var.prov, &rel, set);
            if let Some(pi) = var.param {
                self.param_store(pi, &rel, set);
            }
        }
    }

    fn param_store(&mut self, pi: usize, rel: &str, set: &Params) {
        for &src in set {
            if src != pi {
                self.facts
                    .param_stores
                    .entry((pi, rel.to_string()))
                    .or_default()
                    .insert(src);
            }
        }
    }

    fn may_drop(&self, ty: Option<&Type>) -> bool {
        self.types.may_drop(ty, self.crate_name)
    }

    fn free_whole(&mut self, set: &Params) {
        for &pi in set {
            record_freed_field(&mut self.facts.frees_fields, pi, None);
        }
        self.facts.unreplaced.extend(set.iter().copied());
        self.facts.frees.extend(set.iter().copied());
    }

    fn discard(&mut self, set: &Params, ty: Option<&Type>) {
        if !set.is_empty() && self.may_drop(ty) {
            self.free_whole(set);
        }
    }

    fn discard_temp(&mut self, val: &Val) {
        if val.temp {
            self.discard(&val.all(), val.ty.as_ref());
        }
    }

    fn drop_var(&mut self, var: &Var) {
        if var.owned {
            let all: Params = var.prov.values().flatten().copied().collect();
            self.discard(&all, var.ty.as_ref());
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
        let pending: Vec<usize> = self.state.pending.iter().map(|p| p.0).collect();
        self.facts.unreplaced.extend(pending);
    }

    fn take(&mut self, name: &str) {
        let depth = self.state.scopes.iter().rposition(|s| s.contains_key(name));
        if let Some(depth) = depth {
            self.take_at(depth, name);
        }
    }

    fn take_at(&mut self, depth: usize, name: &str) {
        let Some(var) = self.state.scopes.get_mut(depth).and_then(|s| Rc::make_mut(s).get_mut(name)) else {
            return;
        };
        var.owned = false;
        var.taken = true;
        let source = var.source.clone();
        let movable = var.ty.clone();
        if let Some((outer, src)) = source {
            if self.may_drop(movable.as_ref()) {
                self.take_at(outer, &src);
            }
        }
    }

    fn consume(&mut self, e: &'a Expr) -> Val {
        let val = self.eval(e);
        self.mark_moved(e);
        val
    }

    fn mark_moved(&mut self, e: &Expr) {
        if let ExprKind::Var(name) = &e.kind {
            self.take(name);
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

    fn origin_of(&self, e: &Expr) -> Option<Origin> {
        let path = place_path(e)?;
        let (root, rel) = path.split_once('.').unwrap_or((&path, ""));
        let var = self.var(root)?;
        match (var.param, &var.origin) {
            (Some(pi), _) if !rel.is_empty() => Some(Origin {
                param: pi,
                path: rel.to_string(),
                current: true,
            }),
            (_, Some(o)) => Some(Origin {
                param: o.param,
                path: prefixed(&o.path, rel),
                current: o.current,
            }),
            _ => None,
        }
    }

    fn carries(&self, e: &Expr, rel: &str, pi: usize, path: &str) -> bool {
        match &e.kind {
            ExprKind::StructLit { fields, .. } => {
                let (head, rest) = rel.split_once('.').unwrap_or((rel, ""));
                fields
                    .iter()
                    .filter(|(f, _)| head.is_empty() || f == head)
                    .any(|(_, v)| self.carries(v, rest, pi, path))
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => self.carries(p, "", pi, path),
            ExprKind::ArrayLit(xs) => xs.iter().any(|x| self.carries(x, "", pi, path)),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                if let Some(o) = self.origin_of(e) {
                    o.param == pi && overlaps(&o.path, path)
                } else {
                    match &e.kind {
                        ExprKind::Var(v) => self.var(v).is_some_and(|v| v.param == Some(pi)),
                        ExprKind::FieldAccess(b, _) => self.carries(b, rel, pi, path),
                        _ => false,
                    }
                }
            }
            ExprKind::BinOp(_, l, r) => self.carries(l, rel, pi, path) || self.carries(r, rel, pi, path),
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) | ExprKind::Try(x) => self.carries(x, rel, pi, path),
            ExprKind::Call { callee, args, .. } => {
                let returned = self.returned();
                returned(callee)
                    .into_iter()
                    .filter_map(|i| args.get(i))
                    .any(|a| self.carries(a, rel, pi, path))
            }
            ExprKind::IfExpr { then_body, else_body, .. } => [then_body, else_body]
                .into_iter()
                .any(|b| matches!(b.last(), Some(Stmt { kind: StmtKind::Expr(v), .. }) if self.carries(v, rel, pi, path))),
            ExprKind::MatchExpr { arms, .. } => arms.iter().any(
                |a| matches!(a.body.last(), Some(Stmt { kind: StmtKind::Expr(v), .. }) if self.carries(v, rel, pi, path)),
            ),
            _ => false,
        }
    }

    fn detach(&mut self, pi: usize, path: &str) {
        let stale = |o: &Origin| o.current && o.param == pi && under(&o.path, path).is_some();
        for scope in &mut self.state.scopes {
            if !scope.values().any(|v| v.origin.as_ref().is_some_and(stale)) {
                continue;
            }
            for var in Rc::make_mut(scope).values_mut() {
                if let Some(o) = &mut var.origin {
                    if stale(o) {
                        o.current = false;
                    }
                }
            }
        }
    }

    fn replaced_in_place(&mut self, pi: usize, rel: &str, value: &Expr) {
        let replaced: Vec<(usize, String)> = self
            .state
            .pending
            .iter()
            .filter(|(i, f)| {
                *i == pi && under(f, rel).is_some_and(|rest| !self.carries(value, rest, pi, f))
            })
            .cloned()
            .collect();
        for entry in &replaced {
            self.state.pending.remove(entry);
        }
        if !self.carries(value, "", pi, rel) || !replaced.is_empty() {
            self.detach(pi, rel);
        }
    }

    fn overwrite_free(&mut self, old: &Params, ty: Option<&Type>, root: Option<usize>, field: &str) {
        if old.is_empty() || !self.may_drop(ty) {
            return;
        }
        for &pi in old {
            if root == Some(pi) {
                record_freed_field(&mut self.facts.frees_fields, pi, Some(field.to_string()));
            } else {
                record_freed_field(&mut self.facts.frees_fields, pi, None);
                self.facts.unreplaced.insert(pi);
            }
        }
        self.facts.frees.extend(old.iter().copied());
    }

    fn write(&mut self, name: &str, rel: &str, value: &'a Expr) {
        let root_param = self.var(name).and_then(|v| v.param);
        let origin = self.origin_of(value);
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
        let old: Params = project(&var.prov, rel).into_values().flatten().collect();
        let ty = if rel.is_empty() {
            root_ty
        } else {
            root_ty.and_then(|root| {
                rel.split('.')
                    .try_fold(root, |t, f| self.types.field_ty(&t, f, self.crate_name))
            })
        };
        if drops {
            self.overwrite_free(&old, ty.as_ref(), root_param, rel);
        }
        if let Some(pi) = root_param {
            self.param_store(pi, rel, &val.all());
            self.replaced_in_place(pi, rel, value);
        }
        let target = prefixed(name, rel);
        if let Some(var) = self.var_mut(name) {
            var.prov.retain(|k, _| under(k, rel).is_none());
            if rel.is_empty() {
                var.owned = var.owns_on_write;
                var.taken = false;
                var.origin = origin;
                if var.ty.is_none() {
                    var.ty = val.ty.clone();
                }
            }
            for (k, v) in &val.prov {
                add_path(&mut var.prov, &prefixed(rel, k), v);
            }
        }
        self.bind_aliases(&target, value, ty.as_ref().or(val.ty.as_ref()));
    }

    fn declare(&mut self, name: &str, ownership: Ownership, declared: &Type, val: Val, value: Option<&Expr>, origin: Option<Origin>) {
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
            origin,
            source: None,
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
            self.stmt(s);
        }
    }

    fn block(&mut self, stmts: &'a [Stmt]) -> Val {
        self.state.scopes.push(Scope::default());
        let val = match stmts.split_last() {
            Some((Stmt { kind: StmtKind::Expr(e), .. }, init)) => {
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
        val
    }

    fn stmt(&mut self, s: &'a Stmt) {
        match &s.kind {
            StmtKind::Let { name, ownership, ty, value, .. } => {
                let origin = self.origin_of(value);
                let val = if matches!(ownership, Ownership::View | Ownership::Inout) {
                    self.eval(value)
                } else {
                    self.consume(value)
                };
                if self.live {
                    self.declare(name, *ownership, ty, val, Some(value), origin);
                }
            }
            StmtKind::LetMatch { name, ownership, ty, scrutinee, arms, .. } => {
                let val = self.matching(scrutinee, arms);
                if self.live {
                    self.declare(name, *ownership, ty, val, None, None);
                    for arm in arms {
                        if let Some(Stmt { kind: StmtKind::Expr(v), .. }) = arm.body.last() {
                            self.bind_aliases(name, v, None);
                        }
                    }
                }
            }
            StmtKind::Assign { name, value } => self.write(name, "", value),
            StmtKind::FieldAssign { target, fields, value } => {
                self.write(target, &fields.join("."), value)
            }
            StmtKind::IndexAssign { array, index, value } => {
                let idx = self.eval(index);
                self.discard_temp(&idx);
                let val = self.consume(value);
                let Some(var) = self.var(array) else {
                    return;
                };
                let elem = match &var.ty {
                    Some(Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e)) => Some((**e).clone()),
                    _ => None,
                };
                let (root, drops) = (var.param, var.drops_on_write);
                let old: Params = var.prov.values().flatten().copied().collect();
                if drops {
                    self.overwrite_free(&old, elem.as_ref(), root, "");
                }
                self.store(array, &val.all());
            }
            StmtKind::Return(value) => {
                let val = self.consume(value);
                if self.live {
                    self.facts.ret_params.extend(val.all());
                    self.exit_function();
                    self.live = false;
                }
            }
            StmtKind::Expr(value) => {
                let val = self.eval(value);
                self.discard_temp(&val);
            }
            StmtKind::If { cond, then_body, else_body } => {
                let c = self.eval(cond);
                self.discard_temp(&c);
                let val = self.branches(then_body, else_body);
                self.discard_temp(&val);
            }
            StmtKind::Match { scrutinee, arms } => {
                let val = self.matching(scrutinee, arms);
                self.discard_temp(&val);
            }
            StmtKind::While { cond, body, .. } => self.looping(s, cond, body),
            StmtKind::Break => {
                if let Some(depth) = self.loops.last().map(|l| l.depth) {
                    while self.state.scopes.len() > depth {
                        self.pop_scope();
                    }
                    let state = self.state.clone();
                    if let Some(l) = self.loops.last_mut() {
                        l.breaks.push(state);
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
        let base = self.state.clone();
        let mut outs = Vec::new();
        for arm in arms {
            self.state = base.clone();
            self.live = true;
            let mut scope = BTreeMap::new();
            let mut source = match &scrutinee.kind {
                ExprKind::Var(v) => self
                    .state
                    .scopes
                    .iter()
                    .rposition(|s| s.contains_key(v))
                    .map(|depth| (depth, v.clone())),
                _ => None,
            };
            if scr.temp {
                let hidden = format!("{}{}", SCRUTINEE, self.state.scopes.len());
                scope.insert(
                    hidden.clone(),
                    Var {
                        prov: scr.prov.clone(),
                        ty: scr.ty.clone(),
                        owned: true,
                        owns_on_write: true,
                        drops_on_write: true,
                        taken: false,
                        param: None,
                        origin: None,
                        source: None,
                    },
                );
                source = Some((self.state.scopes.len(), hidden));
            }
            if let Some(binding) = &arm.binding {
                let ty = match arm.pattern.as_ref().map(|p| &p.kind) {
                    Some(ExprKind::EnumVariant { enum_name, variant, .. }) => {
                        self.types
                            .payload_ty(enum_name, variant, scr.ty.as_ref(), self.crate_name)
                    }
                    _ => None,
                };
                let mut prov = Paths::new();
                add_path(&mut prov, "", &scr.all());
                scope.insert(
                    binding.clone(),
                    Var {
                        prov,
                        ty,
                        owned: false,
                        owns_on_write: false,
                        drops_on_write: false,
                        taken: false,
                        param: None,
                        origin: None,
                        source,
                    },
                );
            }
            self.state.scopes.push(Rc::new(scope));
            if let Some(binding) = &arm.binding {
                for p in self.storage(scrutinee) {
                    let ident = Expr {
                        kind: ExprKind::Var(p),
                        span: scrutinee.span.clone(),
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

    fn looping(&mut self, key: &'a Stmt, cond: &'a Expr, body: &'a [Stmt]) {
        let key = key as *const Stmt;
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
        loop {
            let links = self.aliases.len();
            self.state = entry.clone();
            self.live = true;
            let c = self.eval(cond);
            self.discard_temp(&c);
            let exit = self.state.clone();
            self.loops.push(Loop {
                depth: self.state.scopes.len(),
                breaks: Vec::new(),
            });
            let val = self.block(body);
            self.discard_temp(&val);
            let breaks = self.loops.pop().map(|l| l.breaks).unwrap_or_default();
            let mut next = entry.clone();
            if self.live {
                join(&mut next, &self.state);
            }
            if next == entry && links == self.aliases.len() {
                self.loop_cache
                    .insert(key, (links, entry, exit.clone(), breaks.clone()));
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
            ExprKind::Int(_) => Val::scalar(Type::I64),
            ExprKind::Float(_) => Val::scalar(Type::F64),
            ExprKind::Bool(_) => Val::scalar(Type::Bool),
            ExprKind::Unit => Val::scalar(Type::Unit),
            ExprKind::Str(_) => Val::scalar(Type::Slice(Box::new(Type::U8))),
            ExprKind::Var(v) => match self.var(v) {
                Some(var) => Val {
                    prov: var.prov.clone(),
                    ty: var.ty.clone(),
                    temp: false,
                    borrowed: var.param.is_some() && !var.drops_on_write,
                },
                None => Val::default(),
            },
            ExprKind::FieldAccess(base, field) => {
                let b = self.eval(base);
                self.discard_temp(&b);
                Val {
                    prov: project(&b.prov, field),
                    ty: b.ty.as_ref().and_then(|t| self.types.field_ty(t, field, self.crate_name)),
                    temp: false,
                    borrowed: b.borrowed,
                }
            }
            ExprKind::Index(base, index) => {
                let b = self.eval(base);
                self.discard_temp(&b);
                let i = self.eval(index);
                self.discard_temp(&i);
                let ty = match &b.ty {
                    Some(Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el)) => Some((**el).clone()),
                    _ => None,
                };
                let mut set = b.all();
                set.extend(i.all());
                Val::whole(set, ty)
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
                    set.extend(v.all());
                    if matches!(
                        op,
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or
                    ) {
                        acc.ty = Some(Type::Bool);
                    }
                }
                Val::whole(set, acc.ty)
            }
            ExprKind::UnOp(op, x) => {
                let v = self.eval(x);
                let ty = if *op == UnOp::Not { Some(Type::Bool) } else { v.ty.clone() };
                Val::whole(v.all(), ty)
            }
            ExprKind::Cast(x, ty) => {
                let v = self.eval(x);
                Val::whole(v.all(), Some(ty.clone()))
            }
            ExprKind::Try(x) => {
                let v = self.consume(x);
                if self.live {
                    let saved = self.state.clone();
                    self.exit_function();
                    self.state = saved;
                }
                let ty = match &v.ty {
                    Some(Type::Generic { args, .. }) => args.first().cloned(),
                    _ => None,
                };
                Val { ty, temp: true, ..v }
            }
            ExprKind::ArrayRepeat(x, n) => {
                let v = self.consume(x);
                let ty = v.ty.clone().map(|t| Type::Array(Box::new(t), *n));
                Val { ty, temp: true, ..v }
            }
            ExprKind::ArrayRepeatConst(x, n) => {
                let v = self.consume(x);
                let ty = v.ty.clone().map(|t| Type::NamedArray(Box::new(t), n.clone()));
                Val { ty, temp: true, ..v }
            }
            ExprKind::ArrayLit(xs) => {
                let mut out = Val { temp: true, ..Val::default() };
                let mut elem = None;
                for (i, x) in xs.iter().enumerate() {
                    let v = self.consume(x);
                    out.absorb(&v);
                    if i == 0 {
                        elem = v.ty;
                    }
                }
                out.ty = elem.map(|t| Type::Array(Box::new(t), xs.len()));
                out
            }
            ExprKind::StructLit { name, fields, type_args } => {
                let ty = if type_args.is_empty() {
                    Type::Struct(name.clone())
                } else {
                    Type::Generic { name: name.clone(), args: type_args.clone() }
                };
                let mut out = Val { ty: Some(ty), temp: true, ..Val::default() };
                for (field, x) in fields {
                    let v = self.consume(x);
                    for (k, set) in &v.prov {
                        add_path(&mut out.prov, &prefixed(field, k), set);
                    }
                }
                out
            }
            ExprKind::EnumVariant { enum_name, payload, type_args, .. } => {
                let ty = if type_args.is_empty() {
                    Type::Enum(enum_name.clone())
                } else {
                    Type::Generic { name: enum_name.clone(), args: type_args.clone() }
                };
                let set = match payload {
                    Some(p) => self.consume(p).all(),
                    None => Params::new(),
                };
                Val { temp: true, ..Val::whole(set, Some(ty)) }
            }
            ExprKind::IfExpr { cond, then_body, else_body } => {
                let c = self.eval(cond);
                self.discard_temp(&c);
                self.branches(then_body, else_body)
            }
            ExprKind::MatchExpr { scrutinee, arms } => self.matching(scrutinee, arms),
            ExprKind::Call { callee, args, type_args } => self.call(callee, args, type_args),
            ExprKind::NewResource { .. } => Val::default(),
            ExprKind::MethodCall { receiver, method, args, type_args } => {
                self.method(receiver, method, args, type_args)
            }
        }
    }

    fn method(&mut self, receiver: &'a Expr, method: &str, args: &'a [Expr], type_args: &'a [Type]) -> Val {
        let recv_ty = match &receiver.kind {
            ExprKind::Var(v) => self.var(v).and_then(|v| v.ty.clone()),
            _ => None,
        };
        let mut targets = self.sigs.fns.iter().filter(|(_, fs)| {
            fs.first().is_some_and(|f| {
                f.method_name.as_deref() == Some(method)
                    && f.params.first().is_some_and(|p| Some(&p.ty) == recv_ty.as_ref())
            })
        });
        let target = match (targets.next(), targets.next()) {
            (Some((key, _)), None) => Some(key.clone()),
            _ => None,
        };
        let all: Vec<&'a Expr> = std::iter::once(receiver).chain(args).collect();
        match target {
            Some(key) => self.user_call(&key, &all, type_args),
            None => {
                let mut out = Val { temp: true, ..Val::default() };
                for a in all {
                    let v = self.eval(a);
                    self.discard_temp(&v);
                    out.absorb(&v);
                }
                out
            }
        }
    }

    fn call(&mut self, callee: &str, args: &'a [Expr], type_args: &'a [Type]) -> Val {
        match callee {
            "mem.free" => {
                let exact = args.first().and_then(|a| self.origin_of(a));
                let vals: Vec<Val> = args.iter().map(|a| self.eval(a)).collect();
                if let Some(v) = vals.first() {
                    self.explicit_free(&v.all(), exact.as_ref());
                }
                vals.iter().for_each(|v| self.discard_temp(v));
                Val::scalar(Type::Unit)
            }
            "slice.set" => {
                let vals: Vec<Val> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| if i == 2 { self.consume(a) } else { self.eval(a) })
                    .collect();
                if let (Some(dst), Some(v)) = (args.first(), vals.get(2)) {
                    let set = v.all();
                    for p in self.storage(dst) {
                        self.store(&p, &set);
                    }
                }
                Val::scalar(Type::Unit)
            }
            "slice.from_array" | "slice.from_buf" | "slice.sub" | "slice.subslice" | "slice.get" => {
                let vals: Vec<Val> = args.iter().map(|a| self.eval(a)).collect();
                vals.iter().skip(1).for_each(|v| self.discard_temp(v));
                let Some(first) = vals.first() else {
                    return Val::default();
                };
                let mut set = first.all();
                if let Some(a) = args.first() {
                    let sources = if callee == "slice.from_buf" {
                        place_path(a).map(|p| buffer_key(&p)).into_iter().collect()
                    } else {
                        self.storage(a)
                    };
                    for p in sources {
                        set.extend(self.lookup_all(&p));
                    }
                }
                let elem = match &first.ty {
                    Some(Type::Array(el, _) | Type::NamedArray(el, _) | Type::Slice(el)) => Some(el.clone()),
                    _ => None,
                };
                let ty = match callee {
                    "slice.from_buf" => Some(Type::Slice(Box::new(Type::U8))),
                    "slice.get" => elem.map(|e| *e),
                    _ => elem.map(Type::Slice),
                };
                Val::whole(set, ty)
            }
            _ => match self.resolve(callee) {
                Some(key) if self.summaries.contains_key(&key) => {
                    let all: Vec<&'a Expr> = args.iter().collect();
                    self.user_call(&key, &all, type_args)
                }
                resolved => {
                    let mut set = Params::new();
                    for a in args {
                        let v = self.eval(a);
                        self.discard_temp(&v);
                        set.extend(v.all());
                    }
                    let ty = match callee {
                        "mem.take" => type_args.first().cloned(),
                        _ => resolved.and_then(|k| self.sigs.ret_tys.get(&k).cloned()),
                    };
                    let kept = if callee.starts_with("__iface::") { set } else { Params::new() };
                    Val { temp: true, ..Val::whole(kept, ty) }
                }
            },
        }
    }

    fn explicit_free(&mut self, set: &Params, exact: Option<&Origin>) {
        for &pi in set {
            match exact {
                Some(o) if o.param == pi => {
                    record_freed_field(&mut self.facts.frees_fields, pi, Some(o.path.clone()));
                    if o.current {
                        self.state.pending.insert((pi, o.path.clone()));
                    }
                }
                _ => {
                    record_freed_field(&mut self.facts.frees_fields, pi, None);
                    self.facts.unreplaced.insert(pi);
                }
            }
        }
        self.facts.frees.extend(set.iter().copied());
        self.facts.explicit.extend(set.iter().copied());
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
        let vals: Vec<Val> = args.iter().map(|a| self.eval(a)).collect();
        if !self.live {
            return Val::default();
        }
        let decl = self.sigs.fns.get(key).and_then(|fs| fs.first()).copied();
        let ty = match decl {
            Some(f) => self.return_ty(f, &vals, type_args),
            None => self.sigs.ret_tys.get(key).cloned(),
        };
        let borrowed = decl.is_some_and(|f| matches!(f.ret_ownership, Ownership::View | Ownership::Inout));
        let summaries = self.summaries;
        let Some(csum) = summaries.get(key) else {
            return Val { ty, temp: !borrowed, borrowed, ..Val::default() };
        };

        for ((dst, rel), srcs) in &csum.param_stores {
            let set: Params = srcs
                .iter()
                .filter_map(|&i| vals.get(i))
                .flat_map(Val::all)
                .collect();
            if let Some(dst_arg) = args.get(*dst) {
                for p in self.storage(dst_arg) {
                    self.store(&prefixed(&p, rel), &set);
                }
            }
        }

        for &pidx in &csum.frees_params {
            let (Some(arg), Some(val)) = (args.get(pidx), vals.get(pidx)) else {
                continue;
            };
            let is_replaced = csum.replaces_params.contains(&pidx);
            let is_explicit = csum.explicit_frees.contains(&pidx);
            let precise = csum
                .frees_param_fields
                .get(&pidx)
                .and_then(|o| o.as_ref())
                .zip(place_path(arg));
            let freed = match precise {
                Some((rel_fields, path)) => {
                    let (root, rest) = path.split_once('.').unwrap_or((&path, ""));
                    let root_param = self.var(root).and_then(|v| v.param);
                    let inherited = self.var(root).and_then(|v| v.origin.clone());
                    let mut freed = Params::new();
                    for rel in rel_fields {
                        let full = prefixed(&path, rel);
                        let prov = self.lookup_all(&full);
                        let local = prefixed(rest, rel);
                        let origin = match (root_param, &inherited) {
                            (Some(pi), _) => Some(Origin { param: pi, path: local, current: true }),
                            (None, Some(o)) => Some(Origin {
                                param: o.param,
                                path: prefixed(&o.path, &local),
                                current: o.current,
                            }),
                            _ => None,
                        };
                        for &pi in &prov {
                            match &origin {
                                Some(o) if o.param == pi => {
                                    record_freed_field(&mut self.facts.frees_fields, pi, Some(o.path.clone()));
                                    if is_replaced {
                                        self.detach(pi, &o.path);
                                    } else if o.current {
                                        self.state.pending.insert((pi, o.path.clone()));
                                    }
                                }
                                _ => {
                                    record_freed_field(&mut self.facts.frees_fields, pi, None);
                                    if !is_replaced {
                                        self.facts.unreplaced.insert(pi);
                                    }
                                }
                            }
                        }
                        freed.extend(prov);
                    }
                    freed
                }
                None => {
                    let prov = val.all();
                    for &pi in &prov {
                        record_freed_field(&mut self.facts.frees_fields, pi, None);
                    }
                    if !is_replaced {
                        self.facts.unreplaced.extend(prov.iter().copied());
                    }
                    prov
                }
            };
            self.facts.frees.extend(freed.iter().copied());
            if is_explicit {
                self.facts.explicit.extend(freed);
            }
        }

        for (i, (arg, val)) in args.iter().zip(&vals).enumerate() {
            let mode = decl.and_then(|f| f.params.get(i)).map(|p| p.ownership);
            let takes = matches!(mode, Some(Ownership::Copy | Ownership::Own))
                && decl
                    .and_then(|f| f.params.get(i))
                    .is_some_and(|p| !has_type_param(&p.ty) && self.may_drop(Some(&p.ty)));
            if takes {
                self.mark_moved(arg);
            } else {
                self.discard_temp(val);
            }
        }

        let mut out = Val { ty, temp: !borrowed, borrowed, ..Val::default() };
        for &i in &csum.returns_params {
            if let Some(v) = vals.get(i) {
                out.absorb(v);
            }
        }
        out
    }
}
