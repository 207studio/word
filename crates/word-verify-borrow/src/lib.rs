use crate::budget::{Budget, Exhausted, Limits};
use crate::prov::{
    embed, flatten, index_key, is_exact, is_zero, join_freed, join_slot, names_in, portable,
    segments, single, split_deref, write, Freed, Ids, Mask, Origin, Origins, OutSlot, Outside,
    Paths, Placement, Slot, Source, ANY_INDEX, KILLED, ZERO,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;
use word_own::TypeTable;
pub mod budget;
mod calls;
mod control;
mod counts;
pub mod prov;

#[derive(Clone, Default, PartialEq)]
struct Val {
    prov: Paths,
    roots: BTreeSet<AliasEdge>,
    borrow: Slot,
    owner: bool,
    ty: Option<Type>,
    sweep: Mask,
    counted: bool,
    counter: counts::Counter,
    temp: bool,
    owns: bool,
    replaces: bool,
    source: Option<(usize, String)>,
    writeback: Option<(usize, String)>,
}

impl Val {
    fn of(ty: Option<Type>) -> Self {
        Val {
            ty,
            ..Val::default()
        }
    }

    fn ptr(&self) -> Origins {
        flatten(&self.prov).into_keys().collect()
    }

    fn scalar(&self) -> Slot {
        let mut slot = self.prov.get("").cloned().unwrap_or_default();
        slot.remove(&ZERO);
        slot
    }

    fn borrows(&mut self, other: &Val) {
        join_slot(&mut self.borrow, &other.borrow);
    }

    fn embed_roots(&mut self, prefix: &str, other: &Self) {
        self.roots
            .extend(other.roots.iter().cloned().map(|mut edge| {
                edge.src_prefix.insert_str(0, prefix);
                edge
            }));
    }

    fn project_roots(&self, prefix: &str) -> BTreeSet<AliasEdge> {
        self.roots
            .iter()
            .filter_map(|edge| {
                let have = segments(&edge.src_prefix);
                let at = segments(prefix);
                if have.len() < at.len()
                    || !have.iter().zip(&at).all(|(x, y)| prov::may_match(x, y))
                {
                    return None;
                }
                Some(AliasEdge {
                    src_prefix: have[at.len()..].concat(),
                    ..edge.clone()
                })
            })
            .collect()
    }

    fn write_roots(&mut self, prefix: &str, value: &Self) {
        if is_exact(prefix) {
            self.roots
                .retain(|edge| !segments(&edge.src_prefix).starts_with(&segments(prefix)));
        }
        self.embed_roots(prefix, value);
    }

    fn dangling(&self, released: &Origins) -> bool {
        self.borrow
            .iter()
            .any(|(o, mask)| *mask != 0 || released.contains(o))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct AliasEdge {
    peer: String,
    src_prefix: String,
    dst_prefix: String,
}

#[derive(Clone, Default)]
struct Cell {
    shared: Option<(Origin, Rc<Paths>)>,
    paths: std::cell::OnceCell<Paths>,
}

impl From<Paths> for Cell {
    fn from(paths: Paths) -> Self {
        Self {
            shared: None,
            paths: paths.into(),
        }
    }
}

impl std::ops::Deref for Cell {
    type Target = Paths;

    fn deref(&self) -> &Paths {
        self.paths.get_or_init(|| {
            let Some((origin, shared)) = &self.shared else {
                return Paths::new();
            };
            let mut paths = Paths::clone(shared);
            paths.insert(String::new(), Slot::from([(*origin, 0)]));
            paths
        })
    }
}

impl std::ops::DerefMut for Cell {
    fn deref_mut(&mut self) -> &mut Paths {
        if self.paths.get().is_none() {
            let _ = &**self;
        }
        self.shared = None;
        self.paths.get_mut().unwrap()
    }
}

impl PartialEq for Cell {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

type Cells = BTreeMap<Origin, Cell>;

#[derive(Clone, Default, PartialEq)]
struct State {
    credits: BTreeSet<counts::Cell>,
    vars: Vec<(Rc<str>, Rc<Val>)>,
    freed: Rc<Freed>,
    released: Rc<Origins>,
    pending: Rc<Origins>,
    live_allocs: usize,
    escaped: Rc<Origins>,
    cells: Rc<Cells>,
}

impl State {
    fn merge(mut self, other: State, ids: &mut Ids) -> State {
        self.credits.retain(|c| other.credits.contains(c));
        for ((_, a), (_, b)) in self.vars.iter_mut().zip(&other.vars) {
            if Rc::ptr_eq(a, b) || a == b {
                continue;
            }
            let prov = if a.prov == b.prov {
                a.prov.clone()
            } else {
                ids.join(&a.prov, &self.freed, &b.prov, &other.freed)
            };
            let a = Rc::make_mut(a);
            a.prov = prov;
            if a.writeback != b.writeback {
                if let Some((_, path)) = &mut a.writeback {
                    *path = portable(path);
                }
            }
            a.borrows(b);
            a.roots.extend(b.roots.iter().cloned());
            a.owner &= b.owner;
            a.sweep |= b.sweep;
            a.counted &= b.counted;
            if a.counter != b.counter {
                a.counter = counts::Counter::Unknown;
            }
            if a.ty.is_none() {
                a.ty = b.ty.clone();
            }
        }
        if self.cells != other.cells {
            let mut cells = BTreeMap::new();
            for o in self
                .cells
                .keys()
                .chain(other.cells.keys())
                .copied()
                .collect::<Origins>()
            {
                let held = |side: &State, ids: &mut Ids| {
                    side.cells
                        .get(&o)
                        .map(|cell| Paths::clone(cell))
                        .unwrap_or_else(|| content(ids, o))
                };
                let (a, b) = (held(&self, ids), held(&other, ids));
                cells.insert(o, ids.join(&a, &self.freed, &b, &other.freed).into());
            }
            self.cells = Rc::new(cells);
        }
        if self.freed != other.freed {
            join_freed(Rc::make_mut(&mut self.freed), &other.freed);
        }
        if self.released != other.released {
            Rc::make_mut(&mut self.released).extend(other.released.iter().copied());
        }
        if self.pending != other.pending {
            Rc::make_mut(&mut self.pending).extend(other.pending.iter().copied());
        }
        self.live_allocs = self.live_allocs.max(other.live_allocs);
        if self.escaped != other.escaped {
            Rc::make_mut(&mut self.escaped).extend(other.escaped.iter().copied());
        }
        self
    }

    fn find(&self, name: &str) -> Option<usize> {
        self.vars.iter().rposition(|(n, _)| &**n == name)
    }

    fn var(&mut self, i: usize) -> &mut Val {
        Rc::make_mut(&mut self.vars[i].1)
    }

    fn write_back(&mut self, mut i: usize) {
        while let Some((root, rel)) = self.vars[i].1.writeback.clone() {
            let value = self.vars[i].1.clone();
            let dst = self.var(root);
            write(&mut dst.prov, &rel, &value.prov, is_exact(&rel));
            dst.borrows(&value);
            dst.write_roots(&rel, &value);
            i = root;
        }
    }

    fn push(&mut self, name: &str, v: Val) {
        self.vars.push((name.into(), Rc::new(v)));
    }

    fn collect_from_array_roots(&self) -> BTreeMap<String, BTreeSet<AliasEdge>> {
        let mut aliases = BTreeMap::<String, BTreeSet<AliasEdge>>::new();
        for (name, v) in &self.vars {
            for edge in &v.roots {
                if name.is_empty() || **name == edge.peer {
                    continue;
                }
                aliases
                    .entry(name.to_string())
                    .or_default()
                    .insert(edge.clone());
                aliases
                    .entry(edge.peer.clone())
                    .or_default()
                    .insert(AliasEdge {
                        peer: name.to_string(),
                        src_prefix: edge.dst_prefix.clone(),
                        dst_prefix: edge.src_prefix.clone(),
                    });
            }
        }
        aliases
    }

    fn propagate_aliases(&mut self, name: &str, val: &Val, rel: Option<&str>) {
        let aliases = self.collect_from_array_roots();
        if !aliases.contains_key(name) {
            return;
        }
        let initial = rel.map(|r| (r.to_string(), val.prov.clone()));
        let mut queue = vec![(name.to_string(), initial)];
        let mut seen = BTreeSet::from([(name.to_string(), rel.map(str::to_owned))]);
        let mut visits: BTreeMap<String, usize> = BTreeMap::from([(name.to_string(), 1)]);
        while let Some((cur, cur_write)) = queue.pop() {
            if let Some(peers) = aliases.get(&cur) {
                for edge in peers {
                    let next_write = match &cur_write {
                        None => Some(None),
                        Some((rel, prov)) => {
                            let have = segments(rel);
                            let src = segments(&edge.src_prefix);
                            let n = have.len().min(src.len());
                            if !have[..n]
                                .iter()
                                .zip(&src[..n])
                                .all(|(a, b)| prov::may_match(a, b))
                            {
                                None
                            } else if have.len() >= src.len() {
                                let tail = generalize_indices(&have[src.len()..]);
                                Some(Some((format!("{}{}", edge.dst_prefix, tail), prov.clone())))
                            } else {
                                let sub: String = src[have.len()..].concat();
                                Some(Some((
                                    edge.dst_prefix.clone(),
                                    prov::slice_paths(prov, &sub),
                                )))
                            }
                        }
                    };
                    let Some(next_write) = next_write else {
                        continue;
                    };
                    let mut next_write = next_write;
                    let count = visits.get(&edge.peer).copied().unwrap_or(0);
                    let widened = count >= 16;
                    if widened {
                        next_write = next_write.map(|(_, prov)| {
                            let merged = prov::flatten(&prov);
                            let mut wide = Paths::new();
                            if !merged.is_empty() {
                                wide.insert(String::new(), merged);
                            }
                            (String::new(), wide)
                        });
                    }
                    let next_key = next_write.as_ref().map(|(r, _)| r.clone());
                    if seen.insert((edge.peer.clone(), next_key)) {
                        visits.insert(edge.peer.clone(), count + 1);
                        let mut at = self.find(&edge.peer);
                        let mut path = next_write.as_ref().map(|(r, _)| r.clone());
                        while let Some(i) = at {
                            let peer = self.var(i);
                            peer.borrows(val);
                            if let (Some(rel), Some((_, prov))) = (&path, &next_write) {
                                if widened && rel.is_empty() {
                                    prov::widen(&mut peer.prov, &prov::flatten(prov));
                                } else {
                                    write(&mut peer.prov, rel, prov, false);
                                }
                            }
                            at = peer.writeback.as_ref().map(|(root, prefix)| {
                                if let Some(rel) = &mut path {
                                    rel.insert_str(0, prefix);
                                }
                                *root
                            });
                        }
                        queue.push((edge.peer.clone(), next_write));
                    }
                }
            }
        }
    }
}

fn content(ids: &mut Ids, o: Origin) -> Paths {
    single(cell_origin(ids, o))
}

fn cell_origin(ids: &mut Ids, o: Origin) -> Origin {
    let next = ids.field(o, "*");
    if next == o {
        ids.descendants(o)
    } else {
        next
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BorrowKind {
    UseAfterFree,
    MemoryLeak,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowDiag {
    pub kind: BorrowKind,
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Default)]
pub struct BorrowReport {
    pub diags: Vec<BorrowDiag>,
    pub untracked: HashSet<Span>,
    pub exhausted: Option<Exhausted>,
}

struct Loop {
    bit: Mask,
    assigned: BTreeSet<String>,
    depth: usize,
    breaks: Vec<State>,
    continues: Vec<State>,
}

#[derive(Clone, Copy)]
pub struct Context<'t, 'a> {
    pub table: &'t TypeTable<'a>,
    pub callee_keys: &'t BTreeMap<String, String>,
    pub derefs: &'t BTreeMap<String, BTreeSet<(usize, String)>>,
    pub frees: &'t BTreeMap<String, BTreeSet<usize>>,
    pub returns: &'t BTreeMap<String, BTreeSet<usize>>,
    pub placements: &'t prov::Placements,
    pub drops: &'t BTreeMap<String, String>,
    pub element_sweeps: &'t BTreeSet<String>,
    pub explicit: &'t BTreeMap<String, BTreeSet<usize>>,
    pub track: bool,
    pub track_fresh_cells: bool,
}

#[derive(Default)]
pub struct Placed(PlacementIndex);

impl Placed {
    pub fn without_reads(&self, keys: &BTreeSet<String>) -> Self {
        let mut index = self.0.clone();
        for key in keys {
            if let Some(p) = index.placements.get_mut(key) {
                p.uses.clear();
            }
        }
        Self(index)
    }
}

impl std::ops::Deref for Placed {
    type Target = PlacementIndex;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[derive(Clone, Default)]
pub struct PlacementIndex {
    pub placements: prov::Placements,
    pub reports: BTreeMap<String, BorrowReport>,
    pub asked: BTreeMap<String, BTreeSet<String>>,
}

struct Exit {
    st: State,
    ret: Paths,
}

struct Flow<'t, 'a> {
    cx: Context<'t, 'a>,
    work: &'t Budget,
    crate_name: String,
    unit: Option<Type>,
    asked: RefCell<BTreeSet<String>>,
    signature: &'t FnDecl,
    check_leaks: bool,
    allocations: BTreeMap<usize, (Span, bool)>,
    projection: bool,
    ids: Ids,
    loops: Vec<Loop>,
    heads: HashMap<*const Stmt, State>,
    bits: HashMap<*const Stmt, Mask>,
    sites: HashMap<*const Expr, u32>,
    indexed: BTreeSet<String>,
    guards: Vec<(usize, String)>,
    decrements: HashSet<counts::Decrement>,
    log: Vec<Origin>,
    exit: Option<Exit>,
    out: Placement,
    st: State,
    report: BorrowReport,
    seen: HashSet<(Span, String)>,
}

pub fn temporary_input<'a>(producer: &Stmt, input: &'a Expr) -> Option<&'a str> {
    let ExprKind::Var(name) = &input.kind else {
        return None;
    };
    let StmtKind::LetMatch {
        name: binding,
        scrutinee,
        arms,
        refinement: None,
        ..
    } = &producer.kind
    else {
        return None;
    };
    let [arm] = arms.as_slice() else { return None };
    (input.span == producer.span
        && input.span == scrutinee.span
        && name == binding
        && name.starts_with("__match_")
        && matches!(scrutinee.kind, ExprKind::Bool(true))
        && arm.pattern.is_none()
        && arm.binding.is_none()
        && !arm.inout)
        .then_some(name)
}

pub fn diverges(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
}

fn root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => root_var(b),
        _ => None,
    }
}

fn generalize_indices(segs: &[&str]) -> String {
    let mut out = String::new();
    for &seg in segs {
        if seg.starts_with('[') {
            out.push_str(ANY_INDEX);
        } else {
            out.push_str(seg);
        }
    }
    out
}

fn slice_path(fields: &[String]) -> String {
    let mut path = String::new();
    for field in fields {
        if field == "[]" {
            path.push_str(ANY_INDEX);
        } else {
            if !field.starts_with('?') {
                path.push('.');
            }
            path.push_str(field);
        }
    }
    path
}

fn expr_alias_path(e: &Expr) -> Option<(String, String)> {
    match &e.kind {
        ExprKind::Var(n) => Some((n.clone(), String::new())),
        ExprKind::FieldAccess(b, f) => {
            let (root, mut path) = expr_alias_path(b)?;
            path.push('.');
            path.push_str(f);
            Some((root, path))
        }
        ExprKind::Index(b, _) => {
            let (root, mut path) = expr_alias_path(b)?;
            path.push_str(ANY_INDEX);
            Some((root, path))
        }
        _ => None,
    }
}

fn assigned_names(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    let mut stack: Vec<&[Stmt]> = vec![stmts];
    while let Some(body) = stack.pop() {
        for s in body {
            match &s.kind {
                StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => {
                    out.insert(name.clone());
                }
                StmtKind::LetMatch { name, arms, .. } => {
                    out.insert(name.clone());
                    stack.extend(arms.iter().map(|a| a.body.as_slice()));
                }
                StmtKind::PlaceAssign { target, .. } => {
                    if let Some(root) = root_var(target) {
                        out.insert(root.into());
                    }
                }
                StmtKind::FieldAssign { target, .. } => {
                    out.insert(target.clone());
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => stack.extend([then_body.as_slice(), else_body]),
                StmtKind::Match { arms, .. } => {
                    stack.extend(arms.iter().map(|a| a.body.as_slice()))
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => stack.extend([body.as_slice(), test_prefix]),
                _ => {}
            }
        }
    }
}

fn zero_test(cond: &Expr) -> Option<(&Expr, bool)> {
    let ExprKind::BinOp(op, l, r) = &cond.kind else {
        return None;
    };
    let zero = |e: &Expr| matches!(e.kind, ExprKind::Int(0));
    match op {
        BinOp::Gt | BinOp::Ne if zero(r) => Some((l, false)),
        BinOp::Lt | BinOp::Ne if zero(l) => Some((r, false)),
        BinOp::Eq | BinOp::Le if zero(r) => Some((l, true)),
        BinOp::Eq | BinOp::Ge if zero(l) => Some((r, true)),
        _ => None,
    }
}

fn holds_pointer(ty: Option<&Type>) -> bool {
    match ty {
        Some(Type::Bool | Type::Unit) => false,
        Some(t) if t.is_numeric() => matches!(t, Type::I64 | Type::U64),
        _ => true,
    }
}

fn conjuncts<'e>(cond: &'e Expr, out: &mut Vec<&'e Expr>) {
    let mut stack = vec![cond];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::BinOp(BinOp::And, l, r) => stack.extend([l.as_ref(), r]),
            _ => out.push(e),
        }
    }
}

impl<'t, 'a> Flow<'t, 'a> {
    fn contains_slice(&self, ty: &Type) -> bool {
        self.cx.table.contains_slice(&self.crate_name, ty, 0)
    }

    fn contains_slice_of_slice(&self, ty: &Type) -> bool {
        self.cx
            .table
            .contains_slice_of_slice(&self.crate_name, ty, 0)
    }

    fn needs_drop(&self, ty: Option<&Type>) -> bool {
        self.cx.track && ty.is_some_and(|t| self.cx.table.info.needs_drop(t))
    }

    fn drop_releases(&self, ty: Option<&Type>) -> bool {
        self.cx.track && ty.is_some_and(|t| self.drop_releases_rec(t, &mut BTreeSet::new()))
    }

    fn drop_releases_rec(&self, ty: &Type, seen: &mut BTreeSet<String>) -> bool {
        if !self.cx.table.info.needs_drop(ty) {
            return false;
        }
        match ty {
            Type::Struct(n) | Type::Enum(n) => {
                let key = self.cx.table.type_key(&self.crate_name, n);
                if !seen.insert(key.clone()) {
                    return false;
                }
                if let Some(unit_key) = self.cx.drops.get(&key) {
                    self.asked.borrow_mut().insert(unit_key.clone());
                    if self
                        .cx
                        .placements
                        .get(unit_key)
                        .is_none_or(|p| !p.kills.is_empty())
                    {
                        return true;
                    }
                }
                match ty {
                    Type::Struct(_) => {
                        self.cx
                            .table
                            .struct_decl(&self.crate_name, n)
                            .is_some_and(|sd| {
                                sd.fields
                                    .iter()
                                    .any(|(_, t)| self.drop_releases_rec(t, seen))
                            })
                    }
                    Type::Enum(_) => {
                        self.cx
                            .table
                            .enum_decl(&self.crate_name, n)
                            .is_some_and(|ed| {
                                ed.variants
                                    .iter()
                                    .filter_map(|v| v.payload.as_ref())
                                    .any(|t| self.drop_releases_rec(t, seen))
                            })
                    }
                    _ => false,
                }
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) => self.drop_releases_rec(elem, seen),
            _ => false,
        }
    }

    fn diag(&mut self, span: Span, message: String) {
        self.report_diag(BorrowKind::UseAfterFree, span, message);
    }

    fn report_diag(&mut self, kind: BorrowKind, span: Span, message: String) {
        if self.seen.insert((span, message.clone())) {
            self.report.diags.push(BorrowDiag {
                kind,
                span,
                message,
            });
        }
    }

    fn filtered(&self, mut v: Val) -> Val {
        if v.ty
            .as_ref()
            .is_some_and(|t| !matches!(t, Type::Infer) && !self.contains_slice(t))
        {
            v.borrow.clear();
        }
        if !holds_pointer(v.ty.as_ref()) {
            v.prov.clear();
        }
        v
    }

    fn check(&mut self, v: &Val, e: &Expr) {
        if v.dangling(&self.st.released) {
            self.diag(
                e.span,
                format!(
                    "use-after-free: `{}` borrows a buffer that was (or may have been) freed",
                    e.to_source()
                ),
            );
        }
    }

    fn live(&mut self, slot: &Slot, span: Span, what: impl FnOnce() -> String) {
        if self.cx.track && slot.values().any(|m| *m != 0) {
            self.diag(span, what());
        }
    }

    fn project(&mut self, prov: &Paths, rel: &str, sweep: Mask) -> Paths {
        let Some((holder, inside)) = split_deref(rel) else {
            return self.ids.project(prov, rel, &self.st.freed, sweep);
        };
        let mut projected = self.ids.project(prov, holder, &self.st.freed, sweep);
        if inside == "*" {
            return single_slot(self.descendants(&flatten(&projected), sweep));
        }
        let slot = projected.remove("").unwrap_or_default();
        if !self.cx.track_fresh_cells || inside.starts_with('[') {
            return self.read_cells(slot, inside, sweep);
        }
        let elem = format!("{ANY_INDEX}{inside}");
        let mut out = Paths::new();
        for o in slot.into_keys() {
            if let Some(cell) = self.st.cells.get(&o).cloned() {
                let got = self.project(&cell, &elem, sweep);
                embed(&mut out, "", &got);
                if inside.is_empty() {
                    if let Some(root) = cell.get("") {
                        let mut extra = root.clone();
                        if cell.contains_key(ANY_INDEX) {
                            extra.retain(|&source, mask| {
                                *mask != 0 || self.ids.split(source) != (o, "*")
                            });
                        }
                        embed(&mut out, "", &single_slot(extra));
                    }
                }
            } else {
                let cell = content(&mut self.ids, o);
                let got = self.project(&cell, inside, sweep);
                embed(&mut out, "", &got);
            }
        }
        out
    }

    fn descendants(&mut self, holders: &Slot, sweep: Mask) -> Slot {
        let mut pending: Vec<_> = holders.keys().copied().collect();
        let mut seen = Origins::new();
        let mut out = Slot::new();
        while let Some(o) = pending.pop() {
            if o == ZERO || !seen.insert(o) {
                continue;
            }
            if let Some(held) = self.st.cells.get(&o) {
                for slot in held.values() {
                    join_slot(&mut out, slot);
                    pending.extend(slot.keys().copied());
                }
            } else {
                let tail = self.ids.descendants(o);
                *out.entry(tail).or_default() |= self.ids.killed(tail, &self.st.freed) & !sweep;
            }
        }
        out
    }

    fn read_cells(&mut self, slot: Slot, path: &str, sweep: Mask) -> Paths {
        let mut prov = Paths::new();
        let mut seen = HashSet::new();
        for o in slot.into_keys() {
            if path == ANY_INDEX {
                if let Some((_, shared)) =
                    self.st.cells.get(&o).and_then(|cell| cell.shared.as_ref())
                {
                    if seen.insert(Rc::as_ptr(shared)) {
                        let got = self.ids.project(shared, path, &self.st.freed, sweep);
                        embed(&mut prov, "", &got);
                    }
                    continue;
                }
            }
            let cell = self
                .st
                .cells
                .get(&o)
                .map(|cell| Paths::clone(cell))
                .unwrap_or_else(|| content(&mut self.ids, o));
            let got = self.project(&cell, path, sweep);
            embed(&mut prov, "", &got);
        }
        prov
    }

    fn field_ty(&self, base: Option<&Type>, field: &str) -> Option<Type> {
        match base? {
            Type::Struct(n) => self
                .cx
                .table
                .struct_decl(&self.crate_name, n)
                .and_then(|s| s.fields.iter().find(|(f, _)| f == field))
                .map(|(_, t)| t.clone()),
            Type::Slice(_) if field == "len" => Some(Type::I64),
            _ => None,
        }
    }

    fn varying(&self, e: &Expr) -> Option<Mask> {
        let mut names = BTreeSet::new();
        let pure = names_in(e, &mut names);
        let bits = self
            .loops
            .iter()
            .filter(|l| !pure || names.iter().any(|n| l.assigned.contains(n)))
            .fold(0, |m, l| m | l.bit);
        (bits != 0).then_some(bits)
    }

    fn index(&mut self, e: &Expr) -> (String, Mask) {
        match self.varying(e) {
            Some(bits) => (ANY_INDEX.to_string(), bits),
            None => {
                names_in(e, &mut self.indexed);
                (index_key(e), 0)
            }
        }
    }

    fn swept(prov: &mut Paths, sweep: Mask) {
        if sweep != 0 {
            prov.values_mut()
                .flat_map(BTreeMap::values_mut)
                .for_each(|m| *m &= !sweep);
        }
    }

    fn place(&mut self, e: &Expr) -> Val {
        match &e.kind {
            ExprKind::Var(n) => match self.st.find(n) {
                Some(i) => {
                    let v = &self.st.vars[i].1;
                    Val {
                        prov: v.prov.clone(),
                        roots: v.roots.clone(),
                        borrow: v.borrow.clone(),
                        ty: v.ty.clone(),
                        sweep: v.sweep,
                        counted: v.counted,
                        counter: v.counter,
                        ..Val::default()
                    }
                }
                None => Val::default(),
            },
            ExprKind::FieldAccess(base, field) => {
                let mut v = self.place(base);
                let path = format!(".{field}");
                let ty = self.field_ty(v.ty.as_ref(), field);
                let prov = if matches!(v.ty, Some(Type::Slice(_))) {
                    Paths::new()
                } else {
                    self.project(&v.prov, &path, v.sweep)
                };
                let temp = v.temp && self.needs_drop(ty.as_ref());
                if temp {
                    let mut rest = v.clone();
                    write(&mut rest.prov, &path, &Paths::new(), true);
                    self.drop_value(rest, e.span, "the rest of a temporary");
                }
                v.roots = v.project_roots(&path);
                v.ty = ty;
                v.prov = prov;
                v.temp = temp;
                self.filtered(v)
            }
            ExprKind::Index(base, index) => {
                self.eval(index);
                let mut v = self.place(base);
                self.check(&v, base);
                v.ty = match v.ty {
                    Some(Type::Slice(t))
                    | Some(Type::Array(t, _))
                    | Some(Type::NamedArray(t, _)) => Some(*t),
                    _ => None,
                };
                let (key, sweep) = self.index(index);
                v.roots = v.project_roots(&key);
                v.prov = self.project(&v.prov, &key, v.sweep | sweep);
                Self::swept(&mut v.prov, sweep);
                v.sweep |= sweep;
                v.temp = false;
                self.filtered(v)
            }
            _ => self.inner(e),
        }
    }

    fn eval(&mut self, e: &Expr) -> Val {
        let v = self.inner(e);
        self.check(&v, e);
        v
    }

    fn located(&mut self, e: &Expr) -> Option<(usize, String)> {
        match &e.kind {
            ExprKind::Var(n) => Some((self.st.find(n)?, String::new())),
            ExprKind::FieldAccess(b, f) => {
                let (i, rel) = self.located(b)?;
                Some((i, format!("{rel}.{f}")))
            }
            ExprKind::Index(b, index) => {
                let (i, rel) = self.located(b)?;
                Some((i, format!("{rel}{}", self.index(index).0)))
            }
            _ => None,
        }
    }

    fn vacate(&mut self, e: &Expr) {
        let Some((mut i, mut rel)) = self.located(e) else {
            return;
        };
        loop {
            let v = self.st.var(i);
            if rel.is_empty() {
                v.prov.clear();
            } else {
                write(&mut v.prov, &rel, &Paths::new(), true);
            }
            match &v.source {
                Some((outer, payload)) => (i, rel) = (*outer, format!("{payload}{rel}")),
                None => return,
            }
        }
    }

    fn consume(&mut self, e: &Expr) -> Val {
        let v = self.eval(e);
        if self.needs_drop(v.ty.as_ref()) {
            self.vacate(e);
        }
        v
    }

    fn inner(&mut self, e: &Expr) -> Val {
        if !self.work.charge(e.span, "expression origins", 1) {
            return Val::default();
        }
        match &e.kind {
            ExprKind::Int(0) if self.cx.track => Val {
                prov: single(ZERO),
                counter: counts::Counter::Number(0),
                ..Val::default()
            },
            ExprKind::Int(n) => Val {
                counter: counts::Counter::Number(*n),
                ..Val::default()
            },
            ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::NewResource { .. } => Val::default(),
            ExprKind::Float(_) => Val::of(Some(Type::F64)),
            ExprKind::Quantifier { .. } | ExprKind::Bool(_) => Val::of(Some(Type::Bool)),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..) => self.place(e),
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    rights.push((op, r.as_ref()));
                    cur = l;
                }
                let mut out = self.eval(cur);
                out = Val {
                    prov: single_slot(out.scalar()),
                    sweep: out.sweep,
                    counted: out.counted,
                    counter: out.counter,
                    ..Val::default()
                };
                for (op, r) in rights.into_iter().rev() {
                    let b = self.eval(r);
                    out.sweep |= b.sweep;
                    out.counted |= b.counted;
                    out.counter = out.counter.binary(*op, b.counter);
                    let logical = matches!(
                        op,
                        BinOp::Eq
                            | BinOp::Ne
                            | BinOp::Lt
                            | BinOp::Le
                            | BinOp::Gt
                            | BinOp::Ge
                            | BinOp::And
                            | BinOp::Or
                    );
                    if logical {
                        out.prov.clear();
                    } else {
                        embed(&mut out.prov, "", &single_slot(b.scalar()));
                    }
                }
                out
            }
            ExprKind::UnOp(op, x) => {
                let v = self.eval(x);
                Val {
                    prov: single_slot(v.scalar()),
                    sweep: v.sweep,
                    counted: v.counted,
                    counter: v.counter.unary(*op),
                    ..Val::default()
                }
            }
            ExprKind::Cast(x, ty) => {
                let v = self.eval(x);
                let prov = if holds_pointer(Some(ty)) {
                    v.prov
                } else {
                    Paths::new()
                };
                Val {
                    prov,
                    sweep: v.sweep,
                    counted: v.counted,
                    ty: Some(ty.clone()),
                    ..Val::default()
                }
            }
            ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
                let v = self.consume(x);
                let len = if let ExprKind::ArrayRepeat(_, n) = &e.kind {
                    Some(*n)
                } else {
                    None
                };
                let ty =
                    v.ty.clone()
                        .map(|t| Type::Array(Box::new(t), len.unwrap_or(1)));
                let mut out = Val::of(ty);
                out.embed_roots(ANY_INDEX, &v);
                out.temp = true;
                out.prov = prov::repeat(&v.prov, len);
                out.borrow = v.borrow;
                out
            }
            ExprKind::ArrayLit(es) => {
                let mut elem = None;
                let mut out = Val {
                    temp: true,
                    ..Val::default()
                };
                let base = self.st.vars.len();
                for x in es {
                    let v = self.consume(x);
                    elem = elem.or(v.ty.clone());
                    self.st.push("", v);
                }
                for (i, (_, v)) in self.st.vars.split_off(base).into_iter().enumerate() {
                    out.borrows(&v);
                    out.embed_roots(ANY_INDEX, &v);
                    if !flatten(&v.prov).is_empty() {
                        embed(&mut out.prov, &format!("[|{i}]"), &v.prov);
                    }
                }
                out.ty = elem.map(|t| Type::Array(Box::new(t), es.len()));
                out
            }
            ExprKind::StructLit { name, fields, .. } => {
                let mut out = Val {
                    temp: true,
                    ..Val::of(Some(Type::Struct(name.clone())))
                };
                let base = self.st.vars.len();
                for (_, x) in fields {
                    let v = self.consume(x);
                    self.st.push("", v);
                }
                for ((field, _), (_, v)) in fields.iter().zip(self.st.vars.split_off(base)) {
                    out.borrows(&v);
                    out.embed_roots(&format!(".{field}"), &v);
                    if holds_pointer(self.field_ty(out.ty.as_ref(), field).as_ref()) {
                        embed(&mut out.prov, &format!(".{field}"), &v.prov);
                    }
                }
                out
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                ..
            } => {
                let mut out = Val {
                    temp: true,
                    ..Val::of(Some(Type::Enum(enum_name.clone())))
                };
                if let Some(p) = payload {
                    let v = self.consume(p);
                    out.borrows(&v);
                    out.embed_roots(&format!("?{variant}"), &v);
                    embed(&mut out.prov, &format!("?{variant}"), &v.prov);
                }
                out
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(e, callee, args, type_args),
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.arms(scrutinee, arms, control::Yield::Value).1
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => self.if_value(cond, then_body, else_body, control::Yield::Value),
            ExprKind::Try(x) => {
                let scr = self.consume(x);
                let (decl, args) = match &scr.ty {
                    Some(Type::Enum(n)) => (self.cx.table.enum_decl(&self.crate_name, n), &[][..]),
                    Some(Type::Generic { name: n, args }) => (
                        self.cx.table.enum_decl(&self.crate_name, n),
                        args.as_slice(),
                    ),
                    _ => (None, &[][..]),
                };
                let success = decl.and_then(|d| {
                    d.variants
                        .iter()
                        .find(|v| matches!(v.name.as_str(), "Ok" | "Some"))
                        .or_else(|| d.variants.first())
                        .map(|v| (d, v))
                });
                if let Some((d, variant)) = success {
                    let field = format!("?{}", variant.name);
                    let ty = variant.payload.clone().map(|p| match p {
                        Type::TypeParam(ref tp) => d
                            .type_params
                            .iter()
                            .position(|name| name == tp)
                            .and_then(|idx| args.get(idx))
                            .cloned()
                            .unwrap_or(p),
                        other => other,
                    });
                    let prov = self.project(&scr.prov, &field, scr.sweep);
                    let roots = scr.project_roots(&field);
                    self.filtered(Val {
                        prov,
                        roots,
                        borrow: scr.borrow,
                        owns: scr.owns && self.needs_drop(ty.as_ref()),
                        ty,
                        sweep: scr.sweep,
                        temp: true,
                        ..Val::default()
                    })
                } else {
                    scr
                }
            }
            ExprKind::Closure(_) | ExprKind::MethodCall { .. } => Val::default(),
        }
    }

    fn require_owner(&mut self, e: &Expr, args: &[Expr]) {
        let owned = match args.first().map(|a| &a.kind) {
            Some(ExprKind::Var(n)) => self.st.find(n).is_some_and(|i| self.st.vars[i].1.owner),
            _ => false,
        };
        if !owned {
            self.report.untracked.insert(e.span);
        }
    }

    fn age(&mut self, sites: &BTreeSet<usize>) {
        if sites.is_empty() {
            return;
        }
        let stale = |o: &Origin| !o.1 && sites.contains(&o.0);
        let ids = &mut self.ids;
        let mut moved = |slot: &mut Slot| {
            if slot.keys().any(|o| stale(&ids.split(*o).0)) {
                let mut out = Slot::new();
                for (o, m) in std::mem::take(slot) {
                    *out.entry(ids.aged(o, sites)).or_default() |= m;
                }
                *slot = out;
            }
        };
        let old = |set: &mut Rc<Origins>| {
            if set.iter().any(stale) {
                let aged = set
                    .iter()
                    .map(|o| if stale(o) { (o.0, true) } else { *o })
                    .collect();
                *set = Rc::new(aged);
            }
        };
        for (_, v) in &mut self.st.vars {
            if !v.prov.is_empty() || !v.borrow.is_empty() {
                let v = Rc::make_mut(v);
                v.prov.values_mut().for_each(&mut moved);
                moved(&mut v.borrow);
            }
        }
        if !self.st.cells.is_empty() {
            let mut cells = Cells::new();
            for (o, paths) in self.st.cells.iter() {
                let mut held = Paths::from([(String::new(), Slot::from([(*o, 0)]))]);
                let mut paths = Paths::clone(paths);
                held.values_mut().for_each(&mut moved);
                paths.values_mut().for_each(&mut moved);
                let at = held
                    .into_values()
                    .flat_map(BTreeMap::into_keys)
                    .next()
                    .unwrap_or(*o);
                embed(cells.entry(at).or_default(), "", &paths);
            }
            self.st.cells = Rc::new(cells);
        }
        old(&mut self.st.released);
        old(&mut self.st.pending);
        old(&mut self.st.escaped);
        if self.st.freed.keys().any(stale) {
            let mut freed = Freed::new();
            for (root, paths) in self.st.freed.iter() {
                let root = if stale(root) { (root.0, true) } else { *root };
                join_freed(&mut freed, &Freed::from([(root, paths.clone())]));
            }
            self.st.freed = Rc::new(freed);
        }
    }

    fn expr_site(&mut self, e: &Expr) -> u32 {
        let next = self.sites.len() as u32;
        *self.sites.entry(e as *const Expr).or_insert(next)
    }

    fn fresh(&mut self, span: Span, site: u32, n: u32) -> Origin {
        let source = Source::Site(span, site, n);
        if let Some(known) = self.ids.known(&source) {
            self.age(&BTreeSet::from([known]));
        }
        self.ids.id(source)
    }

    fn check_escaped(&mut self, origins: &Origins, span: Span) {
        if origins.iter().any(|o| self.st.escaped.contains(o)) {
            self.diag(
                span,
                "use-after-free: buffer is freed while a slice of it is stored in memory that outlives this value".to_string(),
            );
        }
    }

    fn release(&mut self, origins: &Origins, span: Span) {
        self.discharge(origins);
        self.check_escaped(origins, span);
        if origins.iter().any(|o| !self.st.released.contains(o)) {
            Rc::make_mut(&mut self.st.released).extend(origins.iter().copied());
        }
    }

    fn discharge<'b>(&mut self, origins: impl IntoIterator<Item = &'b Origin>) {
        if !self.st.pending.is_empty() {
            let before = self.st.pending.len();
            for o in origins {
                Rc::make_mut(&mut self.st.pending).remove(o);
            }
            if self.st.pending.len() < before {
                self.st.live_allocs = self.st.live_allocs.saturating_sub(1);
            }
        }
    }

    fn kill(&mut self, slot: &Slot, sweep: Mask, span: Span, guards: &BTreeSet<(usize, String)>) {
        let set: Origins = slot.keys().copied().filter(|o| *o != ZERO).collect();
        if !self.cx.track {
            self.release(&set, span);
            return;
        }
        let scan = self.st.vars.len() + self.st.cells.len();
        let work = set.iter().fold(set.len().saturating_mul(scan), |cost, &o| {
            cost.saturating_add(self.ids.coverage_work(o))
        });
        if !self.work.charge(span, "resource lifetime", work) {
            return;
        }
        self.check_escaped(&set, span);
        self.discharge(&set);
        let bits = if sweep == 0 { KILLED } else { sweep };
        for &o in &set {
            let Some((i, path)) = self.ids.entry(o) else {
                continue;
            };
            let key = (i, portable(path));
            if !is_exact(&key.1) {
                let prior = self.st.freed.get(&self.ids.split(o).0);
                if prior.is_some_and(|paths| {
                    paths
                        .iter()
                        .any(|(p, mask)| (p != path || mask & sweep != 0) && portable(p) == key.1)
                }) {
                    self.out.multi_kills.insert(key.clone());
                }
            }
            let guards: BTreeSet<_> = guards.iter().chain(&self.guards).cloned().collect();
            self.out
                .kills
                .entry(key)
                .and_modify(|g| g.retain(|x| guards.contains(x)))
                .or_insert(guards);
        }
        for o in set {
            self.log.push(o);
            let hit = self.ids.covered_by(o);
            let mark = |paths: &mut Paths| {
                for slot in paths.values_mut() {
                    slot.iter_mut()
                        .filter(|(o, _)| hit.contains(o))
                        .for_each(|(_, m)| *m |= bits);
                }
            };
            let touched = |paths: &Paths| paths.values().any(|s| s.keys().any(|o| hit.contains(o)));
            for (_, v) in &mut self.st.vars {
                if v.borrow.keys().any(|o| hit.contains(o)) {
                    for (origin, mask) in &mut Rc::make_mut(v).borrow {
                        if hit.contains(origin) {
                            *mask |= KILLED;
                        }
                    }
                }
                let mut hidden: Vec<String> = Vec::new();
                for (k, slot) in &v.prov {
                    hidden.extend(
                        slot.keys()
                            .filter_map(|h| self.ids.below(*h, o))
                            .map(|rest| format!("{k}{rest}")),
                    );
                }
                hidden.retain(|k| !v.prov.contains_key(k));
                for k in hidden {
                    let got = self
                        .ids
                        .project(&v.prov, &k, &self.st.freed, v.sweep)
                        .remove("")
                        .unwrap_or_default();
                    Rc::make_mut(v).prov.insert(k, got);
                }
                if touched(&v.prov) {
                    mark(&mut Rc::make_mut(v).prov);
                }
            }
            if self.st.cells.values().any(|cell| touched(cell)) {
                Rc::make_mut(&mut self.st.cells)
                    .values_mut()
                    .for_each(|cell| mark(cell));
            }
            let (root, path) = self.ids.split(o);
            let path = path.to_string();
            *Rc::make_mut(&mut self.st.freed)
                .entry(root)
                .or_default()
                .entry(path)
                .or_default() |= bits;
        }
    }

    fn access(&mut self, v: &Val, e: &Expr, span: Span) {
        let slot = v.scalar();
        self.live(&slot, span, || {
            format!(
                "use-after-free: `{}` points into a buffer that was (or may have been) freed",
                e.to_source()
            )
        });
        for o in slot.keys() {
            if let Some((i, path)) = self.ids.entry(*o) {
                self.out.uses.insert((i, portable(path)));
            }
        }
    }

    fn free(&mut self, v: &Val, e: &Expr, span: Span) {
        let slot = v.scalar();
        self.live(&slot, span, || {
            format!(
                "double free: the buffer `{}` points to was (or may have been) freed already",
                e.to_source()
            )
        });
        self.kill(&slot, v.sweep, span, &BTreeSet::new());
    }

    fn import(
        &mut self,
        out: &OutSlot,
        args: &[Rc<Val>],
        span: Span,
        site: u32,
        releases: &BTreeMap<Origin, calls::Argument<'_>>,
    ) -> Paths {
        let mut paths = Paths::new();
        for (from, dead) in out {
            let mut got = match from {
                Outside::Zero => single(ZERO),
                Outside::Fresh(n) => single(self.ids.id(Source::Site(span, site, n + 1))),
                Outside::Entry(i, path) => match args.get(*i) {
                    Some(v) => self.project(&v.prov, path, v.sweep),
                    None => continue,
                },
            };
            if *dead {
                for mask in got.values_mut().flat_map(BTreeMap::values_mut) {
                    *mask |= KILLED;
                }
            } else if let Outside::Entry(i, path) = from {
                for (subpath, slot) in &mut got {
                    let aliases =
                        |arg: &calls::Argument<'_>| match (path.as_str(), subpath.as_str()) {
                            ("", rel) | (rel, "") => arg.aliases_entry(*i, rel),
                            _ => arg.aliases_entry(*i, &format!("{path}{subpath}")),
                        };
                    for (origin, mask) in slot {
                        if releases.get(origin).is_some_and(aliases) {
                            *mask |= KILLED;
                        }
                    }
                }
            }
            embed(&mut paths, "", &got);
        }
        paths
    }

    fn apply_kills(
        &mut self,
        callee: &Placement,
        args: &[Expr],
        at: &dyn Fn(usize) -> Option<(usize, String)>,
        span: Span,
        what: &dyn Fn(usize) -> String,
    ) {
        self.count_effects(callee, at);
        if callee.kills.is_empty() {
            return;
        }
        let before: Vec<Option<Paths>> = (0..=callee.kills.keys().map(|k| k.0).max().unwrap_or(0))
            .map(|i| {
                let (v, rel) = at(i)?;
                let prov = self.st.vars[v].1.prov.clone();
                Some(self.project(&prov, &rel, 0))
            })
            .collect();
        let apply_one =
            |this: &mut Self, i: usize, path: &str, guards: &BTreeSet<(usize, String)>| {
                let Some((v, rel)) = at(i) else {
                    return;
                };
                let mut outer = BTreeSet::new();
                let mut skipped = false;
                for (g, test) in guards {
                    if let Some(Some(prov)) = before.get(*g) {
                        let tested = this.project(prov, test, 0);
                        skipped |= is_zero(&tested);
                        let slot = tested.get("").cloned().unwrap_or_default();
                        if let (1, Some(Some((p, q)))) =
                            (slot.len(), slot.keys().next().map(|o| this.ids.entry(*o)))
                        {
                            outer.insert((p, portable(q)));
                        }
                    }
                }
                if skipped {
                    return;
                }
                let (prov, sweep) = (this.st.vars[v].1.prov.clone(), this.st.vars[v].1.sweep);
                let full = match callee
                    .kill_indices
                    .get(&(i, path.to_owned()))
                    .and_then(|arg| args.get(*arg))
                {
                    Some(offset) => format!(
                        "{rel}{}",
                        path.replacen(ANY_INDEX, &this.index(offset).0, 1)
                    ),
                    None => format!("{rel}{path}"),
                };
                if let Some((holder, inside)) = split_deref(&full) {
                    this.kill_content(&prov, holder, inside, sweep, span, &|| what(i));
                    return;
                }
                let slot = flatten(&this.project(&prov, &full, sweep));
                this.live(&slot, span, || what(i));
                this.kill(&slot, sweep, span, &outer);
            };
        type KillEntry<'b> = (&'b str, &'b BTreeSet<(usize, String)>);
        let mut by_param: BTreeMap<usize, BTreeMap<Option<&str>, Vec<KillEntry<'_>>>> =
            BTreeMap::new();
        for ((i, path), guards) in &callee.kills {
            let variant = segments(path)
                .first()
                .copied()
                .filter(|seg| seg.starts_with('?'));
            by_param
                .entry(*i)
                .or_default()
                .entry(variant)
                .or_default()
                .push((path.as_str(), guards));
        }
        let sort_innermost_first = |entries: &mut Vec<(&str, &BTreeSet<(usize, String)>)>| {
            entries.sort_by(|(a, _), (b, _)| {
                (b.matches('*').count(), b.len()).cmp(&(a.matches('*').count(), a.len()))
            });
        };
        for (i, mut groups) in by_param {
            if let Some(mut common) = groups.remove(&None) {
                sort_innermost_first(&mut common);
                for (path, guards) in common {
                    apply_one(self, i, path, guards);
                }
            }
            if groups.len() <= 1 {
                for (_, mut entries) in groups {
                    sort_innermost_first(&mut entries);
                    for (path, guards) in entries {
                        apply_one(self, i, path, guards);
                    }
                }
            } else {
                let pre = self.st.clone();
                let mut ends = Vec::with_capacity(groups.len());
                for (_, mut entries) in groups {
                    sort_innermost_first(&mut entries);
                    self.st = pre.clone();
                    for (path, guards) in entries {
                        apply_one(self, i, path, guards);
                    }
                    ends.push(self.st.clone());
                }
                if let Some(joined) = self.join(ends) {
                    self.st = joined;
                }
            }
        }
    }

    fn kill_content(
        &mut self,
        prov: &Paths,
        holder: &str,
        inside: &str,
        sweep: Mask,
        span: Span,
        what: &dyn Fn() -> String,
    ) {
        let sweep = match &self.unit {
            Some(Type::Struct(name))
                if sweep != 0
                    && self
                        .cx
                        .element_sweeps
                        .contains(&self.cx.table.type_key(&self.crate_name, name)) =>
            {
                sweep
            }
            _ => 0,
        };
        let mut projected = self.project(prov, holder, sweep);
        if inside == "*" {
            let slot = self.descendants(&flatten(&projected), sweep);
            self.live(&slot, span, what);
            self.kill(&slot, sweep, span, &BTreeSet::new());
            return;
        }
        for o in projected.remove("").unwrap_or_default().into_keys() {
            let (held, sweep) = match self.st.cells.get(&o) {
                Some(cell) => (Paths::clone(cell), 0),
                None => (content(&mut self.ids, o), sweep),
            };
            let mut slot = flatten(&self.project(&held, inside, sweep));
            if !is_exact(inside) && !inside.ends_with(prov::DESCENDANTS) {
                slot.retain(|x, _| {
                    self.ids.below(o, *x).is_some() || self.ids.split(*x).0 != self.ids.split(o).0
                });
            }
            self.live(&slot, span, what);
            self.kill(&slot, sweep, span, &BTreeSet::new());
        }
    }

    fn drop_at(&mut self, v: usize, rel: &str, ty: &Type, span: Span, what: &str) {
        if !self.needs_drop(Some(ty)) {
            return;
        }
        match ty {
            Type::Struct(n) | Type::Enum(n) => {
                let key = self.cx.table.type_key(&self.crate_name, n);
                let Some(drop_key) = self.cx.drops.get(&key) else {
                    return;
                };
                self.asked.get_mut().insert(drop_key.clone());
                if let Some(unit) = self.cx.placements.get(drop_key) {
                    let site = u32::MAX;
                    self.age_call(unit, span, site);
                    let mut cells = Vec::new();
                    if !unit.uses.is_empty()
                        || !unit.kills.is_empty()
                        || !unit.cells.is_empty()
                        || !unit.fresh_cells.is_empty()
                    {
                        let mut receiver = self.st.vars[v].1.clone();
                        if !rel.is_empty() {
                            receiver = Rc::new(Val {
                                prov: self.project(&receiver.prov, rel, receiver.sweep),
                                sweep: receiver.sweep,
                                ..Val::default()
                            });
                        }
                        let releases = self.check_arguments(
                            |_, i| (i == 0).then(|| receiver.clone()),
                            drop_key,
                            Some(unit),
                            span,
                            |_| format!("use-after-free: dropping {what} accesses storage that was (or may have been) freed"),
                        );
                        cells = self.import_cells(unit, &[receiver], span, site, &releases);
                    }
                    let at = |i: usize| (i == 0).then(|| (v, rel.to_string()));
                    let pending = self.st.pending.len();
                    let live = self.st.live_allocs;
                    self.apply_kills(unit, &[], &at, span, &|_| {
                        format!("double free: dropping {what} frees a buffer that was (or may have been) freed already")
                    });
                    self.st.live_allocs = live.saturating_sub(pending - self.st.pending.len());
                    self.apply_cells(cells);
                }
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) => {
                let depth = segments(rel).len();
                let prov = &self.st.vars[v].1.prov;
                let mut keys: BTreeSet<String> = prov
                    .keys()
                    .filter(|k| k.starts_with(rel))
                    .filter_map(|k| segments(k).get(depth).map(|s| s.to_string()))
                    .collect();
                if keys.is_empty() {
                    keys.insert(ANY_INDEX.to_string());
                }
                for k in keys {
                    self.drop_at(v, &format!("{rel}{k}"), elem, span, what);
                }
            }
            _ => {}
        }
    }

    fn drop_parts(&mut self, ty: &Type, span: Span) {
        let table = self.cx.table;
        match ty {
            Type::Struct(n) => {
                for (field, fty) in table
                    .struct_decl(&self.crate_name, n)
                    .map(|s| &s.fields)
                    .into_iter()
                    .flatten()
                {
                    self.drop_at(
                        0,
                        &format!(".{field}"),
                        fty,
                        span,
                        &format!("field `{field}`"),
                    );
                }
            }
            Type::Enum(n) => {
                let Some(decl) = table.enum_decl(&self.crate_name, n) else {
                    return;
                };
                let mut payloads = BTreeMap::<_, Vec<_>>::new();
                for variant in &decl.variants {
                    payloads
                        .entry(variant.payload.as_ref())
                        .or_default()
                        .push(variant.name.as_str());
                }
                let entry = self.st.clone();
                let mut exits = None::<State>;
                for (payload, variants) in payloads {
                    self.st = entry.clone();
                    if let Some(ty) = payload {
                        self.drop_at(
                            0,
                            &format!("?{}", variants.join(",")),
                            ty,
                            span,
                            "the payload",
                        );
                    }
                    exits = Some(match exits {
                        Some(prev) => prev.merge(std::mem::take(&mut self.st), &mut self.ids),
                        None => std::mem::take(&mut self.st),
                    });
                }
                self.st = exits.unwrap_or(entry);
            }
            _ => {}
        }
    }

    fn drop_value(&mut self, v: Val, span: Span, what: &str) {
        if let Some(ty) = v.ty.clone().filter(|t| self.needs_drop(Some(t))) {
            let at = self.st.vars.len();
            self.st.push("", v);
            self.drop_at(at, "", &ty, span, what);
            self.st.vars.truncate(at);
        }
    }

    fn drop_from(&mut self, depth: usize, span: Span) {
        for i in (depth..self.st.vars.len()).rev() {
            let (name, v) = &self.st.vars[i];
            if v.owns && !v.prov.is_empty() {
                if let Some(ty) = v.ty.clone() {
                    let what = if name.is_empty() {
                        "a temporary".to_string()
                    } else {
                        format!("`{name}`")
                    };
                    self.drop_at(i, "", &ty, span, &what);
                }
            }
        }
    }

    fn load(&mut self, ptr: &Val, base: Option<&Expr>, offset: Option<&Expr>, span: Span) -> Val {
        if !self.cx.track {
            return Val::default();
        }
        let origins = ptr.scalar();
        let local = origins.len() == 1
            && origins
                .keys()
                .all(|o| !o.1 && self.st.pending.contains(o) && self.st.cells.contains_key(o));
        if !local && base.is_some_and(|b| self.varying(b).is_some()) {
            return Val {
                prov: single(self.fresh(span, u32::MAX, 0)),
                ..Val::default()
            };
        }
        let (key, sweep) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        let mut prov = self.read_cells(origins, &key, sweep);
        Self::swept(&mut prov, sweep);
        Val {
            prov,
            sweep,
            ..Val::default()
        }
    }

    fn write_cell(&mut self, holder: Origin, key: &str, value: &Paths, definite: bool) {
        let strong = definite && is_exact(key) && self.ids.definite_holder(holder);
        let held = Rc::make_mut(&mut self.st.cells)
            .entry(holder)
            .or_insert_with(|| content(&mut self.ids, holder).into());
        if !strong && is_exact(key) && !held.contains_key(key) {
            let prior = self.ids.project(held, key, &self.st.freed, 0);
            embed(held, key, &prior);
        }
        write(held, key, value, strong);
    }

    fn store(&mut self, ptr: &Val, offset: Option<&Expr>, v: &Val, unconditional: bool) {
        if !self.cx.track {
            return;
        }
        let (key, _) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        if let Some(targets) = ptr.prov.get("") {
            let definite = unconditional && targets.len() == 1 && ptr.sweep == 0;
            for &o in targets.keys().filter(|o| **o != ZERO) {
                self.write_cell(o, &key, &v.prov, definite);
            }
        }
    }

    fn merge_cells(&mut self, dst: &Val, src: &Val) {
        let held = self.read_cells(src.scalar(), "", 0);
        let value = single_slot(flatten(&held));
        for o in dst.scalar().into_keys() {
            self.write_cell(o, ANY_INDEX, &value, false);
        }
    }

    fn callee_key<'c>(&self, callee: &'c str) -> &'c str
    where
        't: 'c,
    {
        let keys = self.cx.callee_keys;
        keys.get(&format!("{}::{}", self.crate_name, callee))
            .or_else(|| keys.get(callee))
            .map_or(callee, String::as_str)
    }

    fn statements(&mut self, stmts: &[Stmt]) -> bool {
        self.statements_before(stmts, None)
    }

    fn statements_before(&mut self, stmts: &[Stmt], next: Option<&Stmt>) -> bool {
        for (i, s) in stmts.iter().enumerate() {
            if self.stmt(s, stmts.get(i + 1).or(next)) {
                return true;
            }
            let StmtKind::Expr(Expr {
                kind: ExprKind::Call { callee, args, .. },
                ..
            }) = &s.kind
            else {
                continue;
            };
            if i == 0 || !matches!(stmts[i - 1].kind, StmtKind::LetMatch { .. }) {
                continue;
            }
            let Some((name, v)) = self.st.vars.last() else {
                continue;
            };
            if !v.owns
                || !v.prov.is_empty()
                || !v.borrow.is_empty()
                || !v.roots.is_empty()
                || v.writeback.is_some()
                || v.source.is_some()
            {
                continue;
            }
            if let Some(sig) = self.cx.table.sig(&self.crate_name, callee) {
                if args.iter().zip(sig.params).any(|(arg, p)| {
                    p.ownership == Ownership::Own
                        && temporary_input(&stmts[i - 1], arg) == Some(name.as_ref())
                        && self.needs_drop(Some(&p.ty))
                }) {
                    self.st.vars.pop();
                }
            }
        }
        false
    }

    fn block(&mut self, stmts: &[Stmt], end: Span) -> bool {
        let depth = self.st.vars.len();
        let diverged = self.statements(stmts);
        if !diverged {
            self.drop_from(depth, stmts.last().map_or(end, |s| s.span));
        }
        self.st.vars.truncate(depth);
        if !diverged && self.check_leaks {
            self.check_allocations(None, stmts.last().map_or(Span::new(0, 0), |s| s.span));
        }
        diverged
    }
}

fn single_slot(slot: Slot) -> Paths {
    Paths::from([(String::new(), slot)])
}

pub fn analyze(
    cx: Context<'_, '_>,
    f: &FnDecl,
    unit: bool,
) -> (BorrowReport, Placement, BTreeSet<String>) {
    analyze_with(cx, f, unit, &Budget::new(PLACEMENT_LIMITS))
}

pub const PLACEMENT_LIMITS: Limits = Limits {
    function: 16_777_216,
    obligation: 1_048_576,
};

fn analyze_with(
    cx: Context<'_, '_>,
    f: &FnDecl,
    unit: bool,
    work: &Budget,
) -> (BorrowReport, Placement, BTreeSet<String>) {
    let track = cx.track;
    let mut flow = Flow {
        cx,
        work,
        crate_name: f.crate_name.clone(),
        unit: f.params.first().filter(|_| unit).map(|p| p.ty.clone()),
        asked: RefCell::default(),
        signature: f,
        check_leaks: !f.effects.iter().any(|e| e == "raw_mem"),
        allocations: BTreeMap::new(),
        projection: f.ret_ownership != Ownership::Copy,
        ids: Ids::new(),
        loops: Vec::new(),
        heads: HashMap::new(),
        bits: HashMap::new(),
        sites: HashMap::new(),
        indexed: BTreeSet::new(),
        guards: Vec::new(),
        decrements: HashSet::new(),
        log: Vec::new(),
        exit: None,
        out: Placement::default(),
        st: State::default(),
        report: BorrowReport::default(),
        seen: HashSet::new(),
    };
    for (i, p) in f.params.iter().enumerate() {
        let mut v = Val::of(Some(p.ty.clone()));
        if track && holds_pointer(Some(&p.ty)) {
            v.prov = single(flow.ids.id(Source::Entry(i)));
        }
        let owned = matches!(p.ownership, Ownership::Copy | Ownership::Own);
        v.owns = owned && !unit && flow.needs_drop(Some(&p.ty));
        v.replaces = p.ownership != Ownership::View;
        flow.st.push(&p.name, v);
    }
    let diverged = flow.statements(&f.body);
    if !diverged {
        let end = f.body.last().map_or(f.span, |s| s.span);
        flow.drop_from(f.params.len(), end);
        flow.st.vars.truncate(f.params.len());
        flow.leave(Val::default(), f.span);
    }
    flow.report.exhausted = work.exhausted();
    flow.finish(f)
}

pub const RECURSIVE_ROUND_WORK: usize = 65_536;
const CELL_LIMIT: usize = 32;

pub fn place_all(cx: Context<'_, '_>, bodies: &BTreeMap<String, (&FnDecl, bool)>) -> Placed {
    let mut out = PlacementIndex::default();
    let mut budgets = BTreeMap::new();
    let mut open: BTreeSet<&str> = BTreeSet::new();
    let mut again: BTreeSet<String> = BTreeSet::new();
    for start in bodies.keys() {
        let mut stack: Vec<&str> = vec![start];
        while let Some(&key) = stack.last() {
            if out.asked.contains_key(key) {
                stack.pop();
                continue;
            }
            open.insert(key);
            out.placements.entry(key.to_string()).or_default();
            let (f, unit) = bodies[key];
            let (report, placement, mut asked) = analyze_with(
                Context {
                    placements: &out.placements,
                    ..cx
                },
                f,
                unit,
                budgets
                    .entry(key)
                    .or_insert_with(|| Budget::new(PLACEMENT_LIMITS)),
            );
            asked.retain(|k| bodies.contains_key(k));
            let missing: Vec<&str> = asked
                .iter()
                .filter(|k| !out.asked.contains_key(*k) && !open.contains(k.as_str()))
                .filter_map(|k| bodies.get_key_value(k).map(|(k, _)| k.as_str()))
                .collect();
            if !missing.is_empty() {
                stack.extend(missing);
                continue;
            }
            if asked.iter().any(|k| !out.asked.contains_key(k)) {
                again.insert(key.to_string());
            }
            stack.pop();
            open.remove(key);
            out.placements.insert(key.to_string(), placement);
            out.reports.insert(key.to_string(), report);
            out.asked.insert(key.to_string(), asked);
        }
    }
    let mut users: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (user, asked) in out.asked.iter().filter(|_| !again.is_empty()) {
        for k in asked {
            users.entry(k.clone()).or_default().push(user.clone());
        }
    }
    while !again.is_empty() {
        for key in std::mem::take(&mut again) {
            let (f, unit) = bodies[key.as_str()];
            let work = &budgets[key.as_str()];
            if !work.charge(f.span, "recursive ownership summary", RECURSIVE_ROUND_WORK) {
                out.reports.get_mut(&key).unwrap().exhausted = work.exhausted();
                continue;
            }
            let (report, placement, _) = analyze_with(
                Context {
                    placements: &out.placements,
                    ..cx
                },
                f,
                unit,
                work,
            );
            if report.exhausted.is_none() && out.placements[&key] != placement {
                again.extend(users.get(&key).into_iter().flatten().cloned());
                out.placements.insert(key.clone(), placement);
            }
            out.reports.insert(key, report);
        }
    }
    Placed(out)
}

#[cfg(test)]
mod tests;
