use crate::budget::{Budget, Exhausted, Limits};
use crate::prov::{
    embed, flatten, index_key, is_exact, is_zero, join_freed, join_slot, names_in, portable,
    segments, single, split_deref, write, Freed, Ids, Mask, Origin, Origins, OutSlot, Outside,
    Paths, Placement, Slot, Source, ANY_INDEX, KILLED, ZERO,
};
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

#[derive(Clone, Default, PartialEq)]
struct State {
    credits: BTreeSet<counts::Cell>,
    vars: Vec<(Rc<str>, Rc<Val>)>,
    freed: Rc<Freed>,
    released: Rc<Origins>,
    escaped: Rc<Origins>,
    cells: Rc<BTreeMap<Origin, Paths>>,
    aliases: Rc<BTreeMap<String, BTreeSet<AliasEdge>>>,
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
                        .cloned()
                        .unwrap_or_else(|| content(ids, o))
                };
                let (a, b) = (held(&self, ids), held(&other, ids));
                cells.insert(o, ids.join(&a, &self.freed, &b, &other.freed));
            }
            self.cells = Rc::new(cells);
        }
        if self.freed != other.freed {
            join_freed(Rc::make_mut(&mut self.freed), &other.freed);
        }
        if self.released != other.released {
            Rc::make_mut(&mut self.released).extend(other.released.iter().copied());
        }
        if self.escaped != other.escaped {
            Rc::make_mut(&mut self.escaped).extend(other.escaped.iter().copied());
        }
        if self.aliases != other.aliases {
            let all = Rc::make_mut(&mut self.aliases);
            for (k, vs) in other.aliases.iter() {
                all.entry(k.clone()).or_default().extend(vs.iter().cloned());
            }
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
            i = root;
        }
    }

    fn push(&mut self, name: &str, v: Val) {
        self.vars.push((name.into(), Rc::new(v)));
    }

    fn add_alias(&mut self, a: &str, a_prefix: &str, b: &str, b_prefix: &str) {
        let all = Rc::make_mut(&mut self.aliases);
        all.entry(a.to_string()).or_default().insert(AliasEdge {
            peer: b.to_string(),
            src_prefix: a_prefix.to_string(),
            dst_prefix: b_prefix.to_string(),
        });
        all.entry(b.to_string()).or_default().insert(AliasEdge {
            peer: a.to_string(),
            src_prefix: b_prefix.to_string(),
            dst_prefix: a_prefix.to_string(),
        });
    }

    fn clear_alias_prefix(&mut self, name: &str, prefix: &str) {
        let all = Rc::make_mut(&mut self.aliases);
        let prefix_segs = segments(prefix);
        let removed: Vec<AliasEdge> = all
            .get_mut(name)
            .map(|edges| {
                let mut gone = Vec::new();
                edges.retain(|e| {
                    let drop_edge = segments(&e.src_prefix).starts_with(&prefix_segs);
                    if drop_edge {
                        gone.push(e.clone());
                    }
                    !drop_edge
                });
                gone
            })
            .unwrap_or_default();
        for edge in &removed {
            if let Some(rev) = all.get_mut(&edge.peer) {
                rev.remove(&AliasEdge {
                    peer: name.to_string(),
                    src_prefix: edge.dst_prefix.clone(),
                    dst_prefix: edge.src_prefix.clone(),
                });
            }
        }
        let mut anchors: BTreeMap<&str, &AliasEdge> = BTreeMap::new();
        for edge in &removed {
            if let Some(first) = anchors.get(edge.src_prefix.as_str()) {
                if first.peer != edge.peer {
                    self.add_alias(&first.peer, &first.dst_prefix, &edge.peer, &edge.dst_prefix);
                }
            } else {
                anchors.insert(edge.src_prefix.as_str(), edge);
            }
        }
    }

    fn propagate_aliases(&mut self, name: &str, val: &Val, rel: Option<&str>) {
        let initial = rel.map(|r| (r.to_string(), val.prov.clone()));
        let mut queue = vec![(name.to_string(), initial)];
        let mut seen = BTreeSet::from([(name.to_string(), rel.map(str::to_owned))]);
        let mut visits: BTreeMap<String, usize> = BTreeMap::from([(name.to_string(), 1)]);
        while let Some((cur, cur_write)) = queue.pop() {
            if let Some(peers) = self.aliases.get(&cur).cloned() {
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
                        queue.push((edge.peer, next_write));
                    }
                }
            }
        }
    }
}

fn content(ids: &mut Ids, o: Origin) -> Paths {
    ids.field(o, "*").map(single).unwrap_or_default()
}

#[derive(Clone, Default)]
pub struct BorrowReport {
    pub diags: Vec<(Span, String)>,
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

impl std::ops::Deref for Placed {
    type Target = PlacementIndex;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[derive(Default)]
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
    asked: BTreeSet<String>,
    params: usize,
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

fn collect_from_array_roots(
    e: &Expr,
    aliases: &BTreeMap<String, BTreeSet<AliasEdge>>,
    out: &mut BTreeSet<(String, String, String)>,
) {
    let mut stack: Vec<(&Expr, String)> = vec![(e, String::new())];
    while let Some((cur, dst_prefix)) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(v) => {
                if aliases.contains_key(v) {
                    out.insert((v.clone(), String::new(), dst_prefix));
                }
            }
            ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => {
                if let Some((root, src_path)) = expr_alias_path(cur) {
                    if aliases.contains_key(&root) {
                        out.insert((root, src_path, dst_prefix));
                        continue;
                    }
                }
                stack.push((b, dst_prefix));
            }
            ExprKind::Call { callee, args, .. } => {
                if callee == "slice.from_array" {
                    if let Some((root, src_path)) = args.first().and_then(expr_alias_path) {
                        out.insert((root, src_path, dst_prefix));
                    }
                } else if matches!(
                    callee.as_str(),
                    "slice.sub" | "slice.subslice" | "slice.get"
                ) {
                    if let Some(a0) = args.first() {
                        stack.push((a0, dst_prefix));
                    }
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (f, v) in fields {
                    stack.push((v, format!("{dst_prefix}.{f}")));
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push((x, format!("{dst_prefix}{ANY_INDEX}")));
                }
            }
            ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
                stack.push((x, format!("{dst_prefix}{ANY_INDEX}")));
            }
            ExprKind::Try(x) => stack.push((x, dst_prefix)),
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => stack.push((p, dst_prefix)),
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => {
                for body in [then_body, else_body] {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = body.last()
                    {
                        stack.push((ve, dst_prefix.clone()));
                    }
                }
            }
            ExprKind::MatchExpr { arms, .. } => {
                for a in arms {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(ve),
                        ..
                    }) = a.body.last()
                    {
                        stack.push((ve, dst_prefix.clone()));
                    }
                }
            }
            _ => {}
        }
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

    fn drop_releases(&mut self, ty: Option<&Type>) -> bool {
        self.cx.track && ty.is_some_and(|t| self.drop_releases_rec(t, 0))
    }

    fn drop_releases_rec(&mut self, ty: &Type, depth: usize) -> bool {
        if depth > 8 || !self.cx.table.info.needs_drop(ty) {
            return false;
        }
        match ty {
            Type::Struct(n) | Type::Enum(n) => {
                let key = self.cx.table.type_key(&self.crate_name, n);
                if let Some(unit_key) = self.cx.drops.get(&key).cloned() {
                    self.asked.insert(unit_key.clone());
                    if self
                        .cx
                        .placements
                        .get(&unit_key)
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
                                    .any(|(_, t)| self.drop_releases_rec(t, depth + 1))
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
                                    .any(|t| self.drop_releases_rec(t, depth + 1))
                            })
                    }
                    _ => false,
                }
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) => {
                self.drop_releases_rec(elem, depth + 1)
            }
            _ => false,
        }
    }

    fn diag(&mut self, span: Span, message: String) {
        if self.seen.insert((span, message.clone())) {
            self.report.diags.push((span, message));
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
        let slot = self
            .ids
            .project(prov, holder, &self.st.freed, sweep)
            .remove("")
            .unwrap_or_default();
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
                        embed(&mut out, "", &single_slot(root.clone()));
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

    fn read_cells(&mut self, slot: Slot, path: &str, sweep: Mask) -> Paths {
        let mut prov = Paths::new();
        for o in slot.into_keys() {
            let cell = self
                .st
                .cells
                .get(&o)
                .cloned()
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
                    *n
                } else {
                    1
                };
                let ty = v.ty.clone().map(|t| Type::Array(Box::new(t), len));
                let mut prov = Paths::new();
                if !flatten(&v.prov).is_empty() {
                    embed(&mut prov, ANY_INDEX, &v.prov);
                }
                Val {
                    prov,
                    borrow: v.borrow,
                    ty,
                    temp: true,
                    ..Val::default()
                }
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
                    embed(&mut out.prov, &format!("?{variant}"), &v.prov);
                }
                out
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(e, callee, args, type_args),
            ExprKind::Closure(_)
            | ExprKind::MethodCall { .. }
            | ExprKind::Try(_)
            | ExprKind::IfExpr { .. }
            | ExprKind::MatchExpr { .. } => Val::default(),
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
            let mut cells: BTreeMap<Origin, Paths> = BTreeMap::new();
            for (o, paths) in self.st.cells.iter() {
                let mut held = Paths::from([(String::new(), Slot::from([(*o, 0)]))]);
                let mut paths = paths.clone();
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
        self.check_escaped(origins, span);
        if origins.iter().any(|o| !self.st.released.contains(o)) {
            Rc::make_mut(&mut self.st.released).extend(origins.iter().copied());
        }
    }

    fn kill(&mut self, slot: &Slot, sweep: Mask, span: Span, guards: &BTreeSet<(usize, String)>) {
        let set: Origins = slot.keys().copied().filter(|o| *o != ZERO).collect();
        if !self.cx.track {
            self.release(&set, span);
            return;
        }
        let scan = self.ids.source_count() + self.st.vars.len() + self.st.cells.len();
        if !self
            .work
            .charge(span, "resource lifetime", set.len().saturating_mul(scan))
        {
            return;
        }
        self.check_escaped(&set, span);
        let bits = if sweep == 0 { KILLED } else { sweep };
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
            if self.st.cells.values().any(touched) {
                Rc::make_mut(&mut self.st.cells).values_mut().for_each(mark);
            }
            let (root, path) = self.ids.split(o);
            let path = path.to_string();
            *Rc::make_mut(&mut self.st.freed)
                .entry(root)
                .or_default()
                .entry(path)
                .or_default() |= bits;
            if let Some((i, path)) = self.ids.entry(o) {
                let guards: BTreeSet<_> = guards.iter().chain(&self.guards).cloned().collect();
                self.out
                    .kills
                    .entry((i, portable(path)))
                    .and_modify(|g| g.retain(|x| guards.contains(x)))
                    .or_insert(guards);
            }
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

    fn import(&mut self, out: &OutSlot, args: &[Rc<Val>], span: Span, site: u32) -> Paths {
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
                got.values_mut()
                    .flat_map(BTreeMap::values_mut)
                    .for_each(|m| *m |= KILLED);
            }
            embed(&mut paths, "", &got);
        }
        paths
    }

    fn apply_kills(
        &mut self,
        callee: &Placement,
        at: &dyn Fn(usize) -> Option<(usize, String)>,
        span: Span,
        what: &dyn Fn(usize) -> String,
    ) {
        self.count_effects(callee, at);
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
                let full = format!("{rel}{path}");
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
        let cells = self
            .project(prov, holder, sweep)
            .remove("")
            .unwrap_or_default();
        for o in cells.into_keys() {
            let (held, sweep) = match self.st.cells.get(&o) {
                Some(cell) => (cell.clone(), 0),
                None => (content(&mut self.ids, o), sweep),
            };
            let mut slot = flatten(&self.project(&held, inside, sweep));
            if is_exact(inside) {
                self.live(&slot, span, what);
            } else {
                slot.retain(|x, _| {
                    self.ids.below(o, *x).is_some() || self.ids.split(*x).0 != self.ids.split(o).0
                });
                if let Some(cell) = Rc::make_mut(&mut self.st.cells).get_mut(&o) {
                    cell.values_mut()
                        .for_each(|s| s.retain(|x, _| !slot.contains_key(x)));
                }
            }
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
                let unit = self.cx.drops.get(&key).cloned();
                self.asked.extend(unit.clone());
                let unit = unit.and_then(|k| self.cx.placements.get(&k));
                if let Some(unit) = unit {
                    if self.cx.track {
                        for (i, path) in &unit.uses {
                            if *i == 0 {
                                let full = format!("{rel}{path}");
                                let val = self.st.vars[v].1.clone();
                                let mut projected = self.project(&val.prov, &full, val.sweep);
                                let slot = projected.remove("").unwrap_or_default();
                                self.live(&slot, span, || {
                                    format!(
                                        "use-after-free: dropping {what} accesses storage that was (or may have been) freed"
                                    )
                                });
                                for o in slot.keys() {
                                    if let Some((p, q)) = self.ids.entry(*o) {
                                        self.out.uses.insert((p, portable(q)));
                                    }
                                }
                            }
                        }
                    }
                    let at = |i: usize| (i == 0).then(|| (v, rel.to_string()));
                    self.apply_kills(unit, &at, span, &|_| {
                        format!("double free: dropping {what} frees a buffer that was (or may have been) freed already")
                    });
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
        if base.is_some_and(|b| self.varying(b).is_some()) {
            return Val {
                prov: single(self.fresh(span, u32::MAX, 0)),
                ..Val::default()
            };
        }
        let (key, sweep) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        let mut prov = self.read_cells(ptr.scalar(), &key, sweep);
        Self::swept(&mut prov, sweep);
        Val {
            prov,
            sweep,
            ..Val::default()
        }
    }

    fn store(&mut self, ptr: &Val, offset: Option<&Expr>, v: &Val) {
        if !self.cx.track {
            return;
        }
        let (key, _) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        let targets = ptr.scalar();
        let strong = targets.len() == 1
            && ptr.sweep == 0
            && targets.keys().all(|o| !self.ids.split(*o).0 .1);
        for o in targets.into_keys() {
            let default = content(&mut self.ids, o);
            write(
                Rc::make_mut(&mut self.st.cells).entry(o).or_insert(default),
                &key,
                &v.prov,
                strong,
            );
        }
    }

    fn copy_cells(&mut self, dst: &Val, src: &Val) {
        let mut held = Paths::new();
        for o in src.scalar().into_keys() {
            let cell = self
                .st
                .cells
                .get(&o)
                .cloned()
                .unwrap_or_else(|| content(&mut self.ids, o));
            embed(&mut held, "", &cell);
        }
        for o in dst.scalar().into_keys() {
            Rc::make_mut(&mut self.st.cells).insert(o, held.clone());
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

    fn block(&mut self, stmts: &[Stmt], end: Span) -> bool {
        let depth = self.st.vars.len();
        let diverged = stmts.iter().any(|s| self.stmt(s));
        if !diverged {
            self.drop_from(depth, stmts.last().map_or(end, |s| s.span));
        }
        self.st.vars.truncate(depth);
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
        asked: BTreeSet::new(),
        params: f.params.len(),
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
    let diverged = f.body.iter().any(|s| flow.stmt(s));
    if !diverged {
        let end = f.body.last().map_or(f.span, |s| s.span);
        flow.drop_from(f.params.len(), end);
        flow.st.vars.truncate(f.params.len());
        flow.leave(Val::default(), f.span);
    }
    flow.report.exhausted = work.exhausted();
    let allow_deref = if flow.cx.track_fresh_cells {
        f.ret_ownership != Ownership::Inout && !flow.drop_releases(Some(&f.ret_ty))
    } else {
        f.ret_ty.is_numeric()
    };
    flow.finish(&f.params, allow_deref)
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
