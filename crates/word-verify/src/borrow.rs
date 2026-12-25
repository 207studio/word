use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;

use crate::own::TypeTable;
use crate::prov::{
    embed, flatten, index_key, is_exact, is_zero, join_freed, names_in, portable, reindexed, segments, single, write,
    Freed, Ids, Mask, Origin, Origins, OutSlot, Outside, Paths, Placement, Slot, Source, ANY_INDEX, KILLED, ZERO,
};

#[derive(Clone, Default, PartialEq)]
struct Val {
    prov: Paths,
    borrow: Origins,
    owner: bool,
    ty: Option<Type>,
    sweep: Mask,
    counted: bool,
    temp: bool,
    owns: bool,
    replaces: bool,
    source: Option<usize>,
}

impl Val {
    fn of(ty: Option<Type>) -> Self {
        Val { ty, ..Val::default() }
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
        self.borrow.extend(other.borrow.iter().copied());
    }
}

#[derive(Clone, Default, PartialEq)]
struct State {
    vars: Vec<(Rc<str>, Rc<Val>)>,
    freed: Rc<Freed>,
    released: Rc<Origins>,
    escaped: Rc<Origins>,
    cells: Rc<BTreeMap<Origin, Paths>>,
    aliases: Rc<BTreeMap<String, BTreeSet<String>>>,
}

impl State {
    fn merge(mut self, other: State, ids: &mut Ids) -> State {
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
            a.borrows(b);
            a.owner &= b.owner;
            a.sweep |= b.sweep;
            a.counted &= b.counted;
            if a.ty.is_none() {
                a.ty = b.ty.clone();
            }
        }
        if self.cells != other.cells {
            let mut cells = BTreeMap::new();
            for o in self.cells.keys().chain(other.cells.keys()).copied().collect::<Origins>() {
                let held = |side: &State, ids: &mut Ids| side.cells.get(&o).cloned().unwrap_or_else(|| content(ids, o));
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

    fn push(&mut self, name: &str, v: Val) {
        self.vars.push((name.into(), Rc::new(v)));
    }

    fn add_alias(&mut self, a: &str, b: &str) {
        let all = Rc::make_mut(&mut self.aliases);
        all.entry(a.to_string()).or_default().insert(b.to_string());
        all.entry(b.to_string()).or_default().insert(a.to_string());
    }

    fn propagate_aliases(&mut self, name: &str, val: &Val, rel: Option<&str>) {
        let mut queue = vec![name.to_string()];
        let mut seen = BTreeSet::from([name.to_string()]);
        while let Some(cur) = queue.pop() {
            if let Some(peers) = self.aliases.get(&cur).cloned() {
                for p in peers {
                    if seen.insert(p.clone()) {
                        if let Some(i) = self.find(&p) {
                            let peer = self.var(i);
                            peer.borrows(val);
                            if let Some(rel) = rel {
                                write(&mut peer.prov, rel, &val.prov, false);
                            }
                        }
                        queue.push(p);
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
pub(crate) struct BorrowReport {
    pub(crate) diags: Vec<(Span, String)>,
    pub(crate) untracked: HashSet<Span>,
}

struct Loop {
    bit: Mask,
    assigned: BTreeSet<String>,
}

#[derive(Clone, Copy)]
pub(crate) struct Context<'t, 'a> {
    pub(crate) table: &'t TypeTable<'a>,
    pub(crate) frees: &'t BTreeMap<String, BTreeSet<usize>>,
    pub(crate) returns: &'t BTreeMap<String, BTreeSet<usize>>,
    pub(crate) placements: &'t BTreeMap<String, Rc<Placement>>,
    pub(crate) drops: &'t BTreeMap<String, String>,
    pub(crate) explicit: &'t BTreeMap<String, BTreeSet<usize>>,
    pub(crate) track: bool,
}

#[derive(Default)]
pub(crate) struct Placed {
    pub(crate) placements: BTreeMap<String, Rc<Placement>>,
    pub(crate) reports: BTreeMap<String, BorrowReport>,
    pub(crate) asked: BTreeMap<String, BTreeSet<String>>,
}

struct Exit {
    st: State,
    ret: Paths,
}

struct Flow<'t, 'a> {
    cx: Context<'t, 'a>,
    crate_name: String,
    unit: Option<Type>,
    asked: BTreeSet<String>,
    params: usize,
    ids: Ids,
    breaks: Vec<(usize, Vec<State>)>,
    loops: Vec<Loop>,
    heads: HashMap<*const Stmt, State>,
    bits: HashMap<*const Stmt, Mask>,
    indexed: BTreeSet<String>,
    guards: Vec<(usize, String)>,
    log: Vec<Origin>,
    exit: Option<Exit>,
    out: Placement,
    st: State,
    report: BorrowReport,
    seen: HashSet<(Span, String)>,
}

pub(crate) fn diverges(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
}

fn root_var(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Var(n) => Some(n),
        ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) => root_var(b),
        _ => None,
    }
}

fn collect_from_array_roots(
    e: &Expr,
    aliases: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeSet<String>,
) {
    let mut stack: Vec<&Expr> = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(v) => {
                if aliases.contains_key(v) {
                    out.insert(v.clone());
                }
            }
            ExprKind::Call { callee, args, .. } => {
                if callee == "slice.from_array" {
                    if let Some(r) = args.first().and_then(root_var) {
                        out.insert(r.to_string());
                    }
                } else if matches!(callee.as_str(), "slice.sub" | "slice.subslice" | "slice.get") {
                    if let Some(a0) = args.first() {
                        stack.push(a0);
                    }
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push(v);
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Index(x, _)
            | ExprKind::Try(x) => stack.push(x),
            ExprKind::EnumVariant { payload: Some(p), .. } => stack.push(p),
            ExprKind::IfExpr { then_body, else_body, .. } => {
                for body in [then_body, else_body] {
                    if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = body.last() {
                        stack.push(ve);
                    }
                }
            }
            ExprKind::MatchExpr { arms, .. } => {
                for a in arms {
                    if let Some(Stmt { kind: StmtKind::Expr(ve), .. }) = a.body.last() {
                        stack.push(ve);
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
                StmtKind::FieldAssign { target, .. } => {
                    out.insert(target.clone());
                }
                StmtKind::If { then_body, else_body, .. } => stack.extend([then_body.as_slice(), else_body]),
                StmtKind::Match { arms, .. } => stack.extend(arms.iter().map(|a| a.body.as_slice())),
                StmtKind::While { body, .. } => stack.push(body),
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
        self.cx.table.contains_slice_of_slice(&self.crate_name, ty, 0)
    }

    fn needs_drop(&self, ty: Option<&Type>) -> bool {
        self.cx.track && ty.is_some_and(|t| self.cx.table.info.needs_drop(t))
    }

    fn diag(&mut self, span: Span, message: String) {
        if self.seen.insert((span, message.clone())) {
            self.report.diags.push((span, message));
        }
    }

    fn filtered(&self, mut v: Val) -> Val {
        if v.ty.as_ref().is_some_and(|t| !matches!(t, Type::Infer) && !self.contains_slice(t)) {
            v.borrow.clear();
        }
        if !holds_pointer(v.ty.as_ref()) {
            v.prov.clear();
        }
        v
    }

    fn check(&mut self, v: &Val, e: &Expr) {
        if v.borrow.iter().any(|o| self.st.released.contains(o)) {
            self.diag(
                e.span,
                format!("use-after-free: `{}` borrows a buffer that was (or may have been) freed", e.to_source()),
            );
        }
    }

    fn live(&mut self, slot: &Slot, span: Span, what: impl FnOnce() -> String) {
        if self.cx.track && slot.values().any(|m| *m != 0) {
            self.diag(span, what());
        }
    }

    fn project(&mut self, prov: &Paths, rel: &str, sweep: Mask) -> Paths {
        self.ids.project(prov, rel, &self.st.freed, sweep)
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
            prov.values_mut().flat_map(BTreeMap::values_mut).for_each(|m| *m &= !sweep);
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
                        ..Val::default()
                    }
                }
                None => Val::default(),
            },
            ExprKind::FieldAccess(base, field) => {
                let mut v = self.place(base);
                let length = matches!(v.ty, Some(Type::Slice(_)));
                v.ty = self.field_ty(v.ty.as_ref(), field);
                v.prov = if length { Paths::new() } else { self.project(&v.prov, &format!(".{field}"), v.sweep) };
                v.temp = false;
                self.filtered(v)
            }
            ExprKind::Index(base, index) => {
                self.eval(index);
                let mut v = self.place(base);
                self.check(&v, base);
                v.ty = match v.ty {
                    Some(Type::Slice(t)) | Some(Type::Array(t, _)) | Some(Type::NamedArray(t, _)) => Some(*t),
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
            match v.source {
                Some(outer) => (i, rel) = (outer, format!("?{rel}")),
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
        match &e.kind {
            ExprKind::Int(0) if self.cx.track => Val { prov: single(ZERO), ..Val::default() },
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Unit | ExprKind::NewResource { .. } => Val::default(),
            ExprKind::Float(_) => Val::of(Some(Type::F64)),
            ExprKind::Bool(_) => Val::of(Some(Type::Bool)),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..) => self.place(e),
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    rights.push((op, r.as_ref()));
                    cur = l;
                }
                let mut out = self.eval(cur);
                out = Val { prov: single_slot(out.scalar()), sweep: out.sweep, counted: out.counted, ..Val::default() };
                for (op, r) in rights.into_iter().rev() {
                    let b = self.eval(r);
                    out.sweep |= b.sweep;
                    out.counted |= b.counted;
                    let logical = matches!(
                        op,
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or
                    );
                    if logical {
                        out.prov.clear();
                    } else {
                        embed(&mut out.prov, "", &single_slot(b.scalar()));
                    }
                }
                out
            }
            ExprKind::UnOp(_, x) => {
                let v = self.eval(x);
                Val { prov: single_slot(v.scalar()), sweep: v.sweep, counted: v.counted, ..Val::default() }
            }
            ExprKind::Cast(x, ty) => {
                let v = self.eval(x);
                let prov = if holds_pointer(Some(ty)) { v.prov } else { Paths::new() };
                Val { prov, sweep: v.sweep, counted: v.counted, ty: Some(ty.clone()), ..Val::default() }
            }
            ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
                let v = self.consume(x);
                let len = if let ExprKind::ArrayRepeat(_, n) = &e.kind { *n } else { 1 };
                let ty = v.ty.clone().map(|t| Type::Array(Box::new(t), len));
                let mut prov = Paths::new();
                if !flatten(&v.prov).is_empty() {
                    embed(&mut prov, ANY_INDEX, &v.prov);
                }
                Val { prov, borrow: v.borrow, ty, temp: true, ..Val::default() }
            }
            ExprKind::ArrayLit(es) => {
                let mut elem = None;
                let mut out = Val { temp: true, ..Val::default() };
                let base = self.st.vars.len();
                for x in es {
                    let v = self.consume(x);
                    out.borrows(&v);
                    elem = elem.or(v.ty.clone());
                    self.st.push("", v);
                }
                for (i, (_, v)) in self.st.vars.split_off(base).into_iter().enumerate() {
                    if !flatten(&v.prov).is_empty() {
                        embed(&mut out.prov, &format!("[|{i}]"), &v.prov);
                    }
                }
                out.ty = elem.map(|t| Type::Array(Box::new(t), es.len()));
                out
            }
            ExprKind::StructLit { name, fields, .. } => {
                let mut out = Val { temp: true, ..Val::of(Some(Type::Struct(name.clone()))) };
                let base = self.st.vars.len();
                for (_, x) in fields {
                    let v = self.consume(x);
                    out.borrows(&v);
                    self.st.push("", v);
                }
                for ((field, _), (_, v)) in fields.iter().zip(self.st.vars.split_off(base)) {
                    if holds_pointer(self.field_ty(out.ty.as_ref(), field).as_ref()) {
                        embed(&mut out.prov, &format!(".{field}"), &v.prov);
                    }
                }
                out
            }
            ExprKind::EnumVariant { enum_name, payload, .. } => {
                let mut out = Val { temp: true, ..Val::of(Some(Type::Enum(enum_name.clone()))) };
                if let Some(p) = payload {
                    let v = self.consume(p);
                    out.borrows(&v);
                    embed(&mut out.prov, "?", &v.prov);
                }
                out
            }
            ExprKind::Call { callee, args, type_args } => self.call(e, callee, args, type_args),
            ExprKind::MethodCall { .. }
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
        let mut moved = |paths: &mut Paths| {
            for slot in paths.values_mut() {
                if slot.keys().any(|o| stale(&ids.split(*o).0)) {
                    let mut out = Slot::new();
                    for (o, m) in std::mem::take(slot) {
                        *out.entry(ids.aged(o, sites)).or_default() |= m;
                    }
                    *slot = out;
                }
            }
        };
        let old = |set: &mut Rc<Origins>| {
            if set.iter().any(stale) {
                let aged = set.iter().map(|o| if stale(o) { (o.0, true) } else { *o }).collect();
                *set = Rc::new(aged);
            }
        };
        for (_, v) in &mut self.st.vars {
            if !v.prov.is_empty() || v.borrow.iter().any(stale) {
                let v = Rc::make_mut(v);
                moved(&mut v.prov);
                v.borrow = v.borrow.iter().map(|o| if stale(o) { (o.0, true) } else { *o }).collect();
            }
        }
        if !self.st.cells.is_empty() {
            let mut cells: BTreeMap<Origin, Paths> = BTreeMap::new();
            for (o, paths) in self.st.cells.iter() {
                let mut held = Paths::from([(String::new(), Slot::from([(*o, 0)]))]);
                let mut paths = paths.clone();
                moved(&mut held);
                moved(&mut paths);
                let at = held.into_values().flat_map(BTreeMap::into_keys).next().unwrap_or(*o);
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

    fn fresh(&mut self, span: Span, n: u32) -> Origin {
        let source = Source::Site(span, n);
        if let Some(known) = self.ids.known(&source) {
            self.age(&BTreeSet::from([known]));
        }
        self.ids.id(source)
    }

    fn release(&mut self, origins: &Origins, span: Span) {
        if origins.iter().any(|o| self.st.escaped.contains(o)) {
            self.diag(
                span,
                "use-after-free: buffer is freed while a slice of it is stored in memory that outlives this value".to_string(),
            );
        }
        if origins.iter().any(|o| !self.st.released.contains(o)) {
            Rc::make_mut(&mut self.st.released).extend(origins.iter().copied());
        }
    }

    fn kill(&mut self, slot: &Slot, sweep: Mask, span: Span, guards: &BTreeSet<(usize, String)>) {
        let set: Origins = slot.keys().copied().filter(|o| *o != ZERO).collect();
        self.release(&set, span);
        if !self.cx.track {
            return;
        }
        let bits = if sweep == 0 { KILLED } else { sweep };
        for o in set {
            self.log.push(o);
            let hit = self.ids.covered_by(o);
            let mark = |paths: &mut Paths| {
                for slot in paths.values_mut() {
                    slot.iter_mut().filter(|(o, _)| hit.contains(o)).for_each(|(_, m)| *m |= bits);
                }
            };
            let touched = |paths: &Paths| paths.values().any(|s| s.keys().any(|o| hit.contains(o)));
            for (_, v) in &mut self.st.vars {
                let mut hidden: Vec<String> = Vec::new();
                for (k, slot) in &v.prov {
                    hidden.extend(slot.keys().filter_map(|h| self.ids.below(*h, o)).map(|rest| format!("{k}{rest}")));
                }
                hidden.retain(|k| !v.prov.contains_key(k));
                for k in hidden {
                    let got = self.ids.project(&v.prov, &k, &self.st.freed, v.sweep).remove("").unwrap_or_default();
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
            *Rc::make_mut(&mut self.st.freed).entry(root).or_default().entry(path).or_default() |= bits;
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
            format!("use-after-free: `{}` points into a buffer that was (or may have been) freed", e.to_source())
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
            format!("double free: the buffer `{}` points to was (or may have been) freed already", e.to_source())
        });
        self.kill(&slot, v.sweep, span, &BTreeSet::new());
    }

    fn import(&mut self, out: &OutSlot, args: &[Rc<Val>], span: Span) -> Paths {
        let mut paths = Paths::new();
        for (from, dead) in out {
            let mut got = match from {
                Outside::Zero => single(ZERO),
                Outside::Fresh(n) => single(self.ids.id(Source::Site(span, n + 1))),
                Outside::Entry(i, path) => match args.get(*i) {
                    Some(v) => self.project(&v.prov, path, v.sweep),
                    None => continue,
                },
            };
            if *dead {
                got.values_mut().flat_map(BTreeMap::values_mut).for_each(|m| *m |= KILLED);
            }
            embed(&mut paths, "", &got);
        }
        paths
    }

    fn apply_kills(&mut self, callee: &Placement, at: &dyn Fn(usize) -> Option<(usize, String)>, span: Span, what: &dyn Fn(usize) -> String) {
        let before: Vec<Option<Paths>> = (0..=callee.kills.keys().map(|k| k.0).max().unwrap_or(0))
            .map(|i| {
                let (v, rel) = at(i)?;
                let prov = self.st.vars[v].1.prov.clone();
                Some(self.project(&prov, &rel, 0))
            })
            .collect();
        for ((i, path), guards) in &callee.kills {
            let Some((v, rel)) = at(*i) else {
                continue;
            };
            let mut outer = BTreeSet::new();
            let mut skipped = false;
            for (g, test) in guards {
                if let Some(Some(prov)) = before.get(*g) {
                    let tested = self.project(prov, test, 0);
                    skipped |= is_zero(&tested);
                    let slot = tested.get("").cloned().unwrap_or_default();
                    if let (1, Some(Some((p, q)))) = (slot.len(), slot.keys().next().map(|o| self.ids.entry(*o))) {
                        outer.insert((p, portable(q)));
                    }
                }
            }
            if skipped {
                continue;
            }
            let (prov, sweep) = (self.st.vars[v].1.prov.clone(), self.st.vars[v].1.sweep);
            let full = format!("{rel}{path}");
            if let Some(cut) = full.find('*').filter(|c| *c == 0 || !full[..*c].ends_with('[')) {
                self.kill_content(&prov, &full[..cut], &full[cut + 1..], span, &|| what(*i));
                continue;
            }
            let slot = flatten(&self.project(&prov, &full, sweep));
            self.live(&slot, span, || what(*i));
            self.kill(&slot, sweep, span, &outer);
        }
    }

    fn kill_content(&mut self, prov: &Paths, holder: &str, inside: &str, span: Span, what: &dyn Fn() -> String) {
        let cells = self.project(prov, holder, 0).remove("").unwrap_or_default();
        for o in cells.into_keys() {
            let held = self.st.cells.get(&o).cloned().unwrap_or_else(|| content(&mut self.ids, o));
            let mut slot = flatten(&self.project(&held, inside, 0));
            if is_exact(inside) {
                self.live(&slot, span, what);
            } else {
                slot.retain(|x, _| self.ids.below(o, *x).is_some() || self.ids.split(*x).0 != self.ids.split(o).0);
                if let Some(cell) = Rc::make_mut(&mut self.st.cells).get_mut(&o) {
                    cell.values_mut().for_each(|s| s.retain(|x, _| !slot.contains_key(x)));
                }
            }
            self.kill(&slot, 0, span, &BTreeSet::new());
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
                let unit = unit.and_then(|k| self.cx.placements.get(&k)).cloned();
                if let Some(unit) = unit {
                    let at = |i: usize| (i == 0).then(|| (v, rel.to_string()));
                    self.apply_kills(&unit, &at, span, &|_| {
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
                for (field, fty) in table.struct_decl(&self.crate_name, n).map(|s| &s.fields).into_iter().flatten() {
                    self.drop_at(0, &format!(".{field}"), fty, span, &format!("field `{field}`"));
                }
            }
            Type::Enum(n) => {
                let variants = table.enum_decl(&self.crate_name, n).map(|e| &e.variants);
                for pty in variants.into_iter().flatten().filter_map(|v| v.payload.as_ref()) {
                    self.drop_at(0, "?", pty, span, "the payload");
                }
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
                    let what = if name.is_empty() { "a temporary".to_string() } else { format!("`{name}`") };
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
            return Val { prov: single(self.fresh(span, 0)), ..Val::default() };
        }
        let (key, sweep) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        let mut prov = Paths::new();
        for o in ptr.scalar().into_keys() {
            let cell = self.st.cells.get(&o).cloned().unwrap_or_else(|| content(&mut self.ids, o));
            let got = self.project(&cell, &key, sweep);
            embed(&mut prov, "", &got);
        }
        Self::swept(&mut prov, sweep);
        Val { prov, sweep, ..Val::default() }
    }

    fn store(&mut self, ptr: &Val, offset: Option<&Expr>, v: &Val) {
        if !self.cx.track {
            return;
        }
        let (key, _) = offset.map_or((ANY_INDEX.to_string(), 0), |o| self.index(o));
        let targets = ptr.scalar();
        let strong = targets.len() == 1 && ptr.sweep == 0 && targets.keys().all(|o| !self.ids.split(*o).0 .1);
        for o in targets.into_keys() {
            let default = content(&mut self.ids, o);
            write(Rc::make_mut(&mut self.st.cells).entry(o).or_insert(default), &key, &v.prov, strong);
        }
    }

    fn copy_cells(&mut self, dst: &Val, src: &Val) {
        let mut held = Paths::new();
        for o in src.scalar().into_keys() {
            let cell = self.st.cells.get(&o).cloned().unwrap_or_else(|| content(&mut self.ids, o));
            embed(&mut held, "", &cell);
        }
        for o in dst.scalar().into_keys() {
            Rc::make_mut(&mut self.st.cells).insert(o, held.clone());
        }
    }

    fn summary(&mut self, callee: &str) -> Option<Rc<Placement>> {
        let found = self.keyed(self.cx.placements, callee).cloned();
        if found.is_none() {
            self.asked.insert(format!("{}::{}", self.crate_name, callee));
        }
        self.asked.insert(callee.to_string());
        found
    }

    fn keyed<'m, T>(&self, map: &'m BTreeMap<String, T>, callee: &str) -> Option<&'m T> {
        [format!("{}::{}", self.crate_name, callee), callee.to_string()].iter().find_map(|k| map.get(k))
    }

    fn user_call(&mut self, e: &Expr, callee: &str, args: &[Expr], params: &[Param]) -> (Vec<Rc<Val>>, Paths) {
        let base = self.st.vars.len();
        for a in args {
            let v = self.eval(a);
            self.st.push("", v);
        }
        if let Some(freed) = self.keyed(self.cx.frees, callee) {
            for i in freed {
                if let Some((_, v)) = self.st.vars.get(base + i) {
                    let sites = v.ptr().into_iter().filter(|o| self.ids.is_site(*o)).collect();
                    self.release(&sites, e.span);
                }
            }
        }
        let known = self.summary(callee).filter(|_| self.cx.track);
        let mut ret = Paths::new();
        let mut exits = Vec::new();
        let mut cells = Vec::new();
        if let Some(callee_out) = &known {
            let sites: BTreeSet<usize> = callee_out
                .rets
                .values()
                .chain(callee_out.exits.values())
                .flat_map(BTreeMap::keys)
                .filter_map(|o| match o {
                    Outside::Fresh(n) => self.ids.known(&Source::Site(e.span, n + 1)),
                    _ => None,
                })
                .collect();
            self.age(&sites);
            let before: Vec<Rc<Val>> = self.st.vars[base..].iter().map(|(_, v)| v.clone()).collect();
            for (i, path) in &callee_out.uses {
                if let Some(v) = before.get(*i) {
                    let slot = self.project(&v.prov, path, v.sweep).remove("").unwrap_or_default();
                    self.live(&slot, e.span, || {
                        format!("use-after-free: `{}` accesses memory through `{}` after it was (or may have been) freed", callee, args[*i].to_source())
                    });
                    for o in slot.keys() {
                        if let Some((p, q)) = self.ids.entry(*o) {
                            self.out.uses.insert((p, portable(q)));
                        }
                    }
                }
            }
            for ((i, path), slot) in &callee_out.exits {
                exits.push((*i, path.clone(), self.import(slot, &before, e.span)));
            }
            for ((i, path, key), slot) in &callee_out.cells {
                if let Some(v) = before.get(*i) {
                    let holders = self.project(&v.prov, path, v.sweep).remove("").unwrap_or_default();
                    let got = self.import(slot, &before, e.span);
                    cells.extend(holders.into_keys().filter(|o| *o != ZERO).map(|o| (o, key.clone(), got.clone())));
                }
            }
            for (path, slot) in &callee_out.rets {
                let got = self.import(slot, &before, e.span);
                embed(&mut ret, path, &got);
            }
            self.apply_kills(
                callee_out,
                &|i| (i < args.len()).then(|| (base + i, String::new())),
                e.span,
                &|i| {
                    format!("double free: `{}` frees a buffer of `{}` that was (or may have been) freed already", callee, args[i].to_source())
                },
            );
        } else {
            let all = self.st.vars[base..].iter().map(|(_, v)| flatten(&v.prov)).collect::<Vec<_>>();
            let returned = self.keyed(self.cx.returns, callee);
            let freed = self.keyed(self.cx.explicit, callee).cloned().unwrap_or_default();
            for (i, slot) in all.iter().enumerate() {
                if returned.is_some_and(|r| r.contains(&i)) && params.get(i).is_some_and(|p| p.ty.is_numeric()) {
                    embed(&mut ret, "", &single_slot(slot.clone()));
                }
                if self.cx.track && freed.contains(&i) {
                    self.live(slot, e.span, || {
                        format!("double free: `{}` frees a buffer of `{}` that was (or may have been) freed already", callee, args[i].to_source())
                    });
                    self.kill(slot, 0, e.span, &BTreeSet::new());
                }
            }
        }
        let vals: Vec<Rc<Val>> = self.st.vars.split_off(base).into_iter().map(|(_, v)| v).collect();
        for ((p, a), v) in params.iter().zip(args).zip(&vals) {
            if !self.needs_drop(Some(&p.ty)) {
                continue;
            }
            if matches!(p.ownership, Ownership::Copy | Ownership::Own) {
                self.vacate(a);
            } else if v.temp {
                self.drop_value(Val::clone(v), e.span, "a temporary argument");
            }
        }
        for (o, key, prov) in cells {
            let default = content(&mut self.ids, o);
            write(Rc::make_mut(&mut self.st.cells).entry(o).or_insert(default), &key, &prov, is_exact(&key) && !self.ids.split(o).0 .1);
        }
        for (i, path, prov) in exits {
            let Some((v, rel)) = args.get(i).and_then(|a| self.located(a)) else {
                continue;
            };
            let full = format!("{rel}{path}");
            write(&mut self.st.var(v).prov, &full, &prov, is_exact(&full));
        }
        (vals, ret)
    }

    fn call(&mut self, e: &Expr, callee: &str, args: &[Expr], type_args: &[Type]) -> Val {
        let table = self.cx.table;
        if let Some(sig) = table.sig(&self.crate_name, callee) {
            let (vals, ret) = self.user_call(e, callee, args, sig.params);
            let mut all = Val::default();
            vals.iter().for_each(|v| all.borrows(v));
            let ptr: Origins = vals.iter().flat_map(|v| v.ptr()).collect();
            for (p, a) in sig.params.iter().zip(args) {
                if p.ownership == Ownership::View {
                    continue;
                }
                let carries_sos = self.contains_slice_of_slice(&p.ty);
                if carries_sos {
                    Rc::make_mut(&mut self.st.escaped).extend(all.borrow.iter().copied());
                    let mut embedded = BTreeSet::new();
                    collect_from_array_roots(a, &self.st.aliases, &mut embedded);
                    for r in embedded {
                        if let Some(idx) = self.st.find(&r) {
                            self.st.var(idx).borrows(&all);
                        }
                        self.st.propagate_aliases(&r, &all, None);
                    }
                }
                let Some(i) = root_var(a).and_then(|n| self.st.find(n)) else {
                    continue;
                };
                let root_name = self.st.vars[i].0.clone();
                match &p.ty {
                    _ if carries_sos => {
                        self.st.var(i).borrows(&all);
                        self.st.propagate_aliases(&root_name, &all, None);
                    }
                    Type::Slice(_) => {}
                    t if self.contains_slice(t) => {
                        self.st.var(i).borrows(&all);
                        self.st.propagate_aliases(&root_name, &all, None);
                    }
                    _ if p.ownership == Ownership::Inout => self.st.var(i).owner = false,
                    _ => {}
                }
            }
            let mut out = Val::of(Some(sig.ret_ty.clone()));
            out.prov = ret;
            out.temp = !matches!(sig.projection, Ownership::View | Ownership::Inout);
            if self.contains_slice(sig.ret_ty) {
                out.borrow = all.borrow;
                out.borrow.extend(ptr);
            }
            if !holds_pointer(out.ty.as_ref()) {
                out.prov.clear();
            }
            return out;
        }
        self.builtin(e, callee, args, type_args)
    }

    fn builtin(&mut self, e: &Expr, callee: &str, args: &[Expr], type_args: &[Type]) -> Val {
        if callee == "slice.len" {
            for a in args {
                self.place(a);
            }
            return Val::of(Some(Type::I64));
        }
        if callee == "thread.spawn" {
            if let Some((ExprKind::Var(target), passed)) = args.split_first().map(|(f, rest)| (&f.kind, rest)) {
                let table = self.cx.table;
                if let Some(sig) = table.sig(&self.crate_name, target) {
                    self.user_call(e, target, passed, sig.params);
                    return Val::default();
                }
            }
        }
        if matches!(callee, "mem.free" | "slice.from_buf") || callee.starts_with("mem.load_") || callee.starts_with("mem.store_") {
            self.require_owner(e, args);
        }
        let stored = match callee {
            "mem.put" | "mem.store_i64" | "mem.store_u64" | "atomic.store" | "slice.set" | "slice.store_u8"
            | "slice.store_i64" => Some(2),
            _ => None,
        };
        let base = self.st.vars.len();
        for (i, a) in args.iter().enumerate() {
            let v = if stored == Some(i) { self.consume(a) } else { self.eval(a) };
            self.st.push("", v);
        }
        let vals: Vec<Rc<Val>> = self.st.vars.split_off(base).into_iter().map(|(_, v)| v).collect();
        let none = Rc::new(Val::default());
        let val = |i: usize| vals.get(i).unwrap_or(&none).clone();
        let first = val(0);
        let pointers: &[usize] = match callee {
            "mem.free" | "mem.alloc" | "mem.size_of" => &[],
            "mem.move_bytes" => &[0, 2],
            "slice.from_buf" => &[0],
            _ if callee.starts_with("mem.") || callee.starts_with("atomic.") => &[0],
            _ => &[],
        };
        for i in pointers {
            if let Some(a) = args.get(*i) {
                self.access(&val(*i), a, e.span);
            }
        }
        match callee {
            "mem.alloc" => {
                let site = self.fresh(e.span, 0);
                Val { prov: single(site), owner: true, ty: Some(Type::I64), ..Val::default() }
            }
            "mem.free" => {
                if first.ptr().iter().any(|o| self.st.released.contains(o)) {
                    self.report.untracked.insert(e.span);
                }
                if let Some(a) = args.first() {
                    self.free(&first, a, e.span);
                }
                Val::default()
            }
            "slice.from_buf" | "mem.slice" => {
                let elem = type_args.first().cloned().unwrap_or(Type::U8);
                let mut out = Val::of(Some(Type::Slice(Box::new(elem))));
                out.borrow.extend(first.ptr());
                out.borrow.extend(first.borrow.iter().copied());
                out
            }
            "slice.ptr" => {
                let mut slot = Slot::new();
                for o in &first.borrow {
                    slot.insert(*o, self.ids.killed(*o, &self.st.freed));
                }
                Val { prov: single_slot(slot), ty: Some(Type::I64), ..Val::default() }
            }
            "slice.from_array" => {
                let elem = match first.ty.clone() {
                    Some(Type::Array(t, _)) | Some(Type::NamedArray(t, _)) => Some(Type::Slice(t)),
                    other => other,
                };
                self.filtered(Val { prov: first.prov.clone(), borrow: first.borrow.clone(), ty: elem, ..Val::default() })
            }
            "slice.sub" | "slice.subslice" => {
                let mut prov = Paths::new();
                if !flatten(&first.prov).is_empty() {
                    let held = self.project(&first.prov, ANY_INDEX, first.sweep);
                    embed(&mut prov, ANY_INDEX, &held);
                }
                self.filtered(Val { prov, borrow: first.borrow.clone(), ty: first.ty.clone(), ..Val::default() })
            }
            "slice.get" | "slice.load_i64" => {
                let (key, sweep) = args.get(1).map_or((ANY_INDEX.to_string(), 0), |i| self.index(i));
                let mut prov = self.project(&first.prov, &key, first.sweep | sweep);
                Self::swept(&mut prov, sweep);
                let ty = match first.ty.clone() {
                    Some(Type::Slice(t)) => Some(*t),
                    _ => None,
                };
                self.filtered(Val { prov, borrow: first.borrow.clone(), ty, sweep, ..Val::default() })
            }
            "slice.set" | "slice.store_u8" | "slice.store_i64" => {
                let v = val(2);
                Rc::make_mut(&mut self.st.escaped).extend(v.borrow.iter().copied());
                if let Some((i, rel)) = args.first().and_then(|a| self.located(a)) {
                    let key = args.get(1).map_or(ANY_INDEX.to_string(), |i| self.index(i).0);
                    let name = self.st.vars[i].0.clone();
                    write(&mut self.st.var(i).prov, &format!("{rel}{key}"), &v.prov, false);
                    let only = Val { prov: v.prov.clone(), ..Val::default() };
                    self.st.propagate_aliases(&name, &only, Some(ANY_INDEX));
                }
                Val::default()
            }
            "mem.load_i64" | "mem.load_u64" | "mem.take" | "mem.copy" | "mem.place" | "atomic.load" => {
                let mut out = self.load(&first, args.first(), args.get(1), e.span);
                let typed = type_args.first().cloned().filter(|_| !callee.contains("load"));
                out.temp = callee != "mem.place";
                out.ty = typed.or(callee.contains("load").then_some(Type::I64));
                out
            }
            "mem.put" | "mem.store_i64" | "mem.store_u64" | "atomic.store" => {
                self.store(&first, args.get(1), &val(2));
                Val::default()
            }
            "mem.move_bytes" => {
                self.copy_cells(&first, &val(2));
                Val::default()
            }
            "atomic.fetch_add" | "atomic.cas" => Val { counted: true, ty: Some(Type::I64), ..Val::default() },
            "os.env" => Val::of(Some(Type::Slice(Box::new(Type::U8)))),
            _ => Val::default(),
        }
    }

    fn renamed(&mut self, name: &str, step: Option<i64>) {
        if !self.indexed.contains(name) {
            return;
        }
        let step = step.filter(|_| !self.loops.iter().any(|l| l.assigned.contains(name)));
        let ids = &mut self.ids;
        let mut shift = |paths: &mut Paths| {
            let mut out = Paths::new();
            for (k, slot) in std::mem::take(paths) {
                let mut moved = Slot::new();
                for (o, m) in slot {
                    let (root, path) = ids.split(o);
                    let to = match reindexed(path, name, step) {
                        Some(p) => ids.field(root, &p),
                        None => Some(o),
                    };
                    if let Some(to) = to {
                        *moved.entry(to).or_default() |= m;
                    }
                }
                let key = reindexed(&k, name, step).unwrap_or(k);
                crate::prov::join_slot(out.entry(key).or_default(), &moved);
            }
            *paths = out;
        };
        for (_, v) in &mut self.st.vars {
            if !v.prov.is_empty() {
                shift(&mut Rc::make_mut(v).prov);
            }
        }
        if !self.st.cells.is_empty() {
            Rc::make_mut(&mut self.st.cells).values_mut().for_each(shift);
        }
        let freed = self
            .st
            .freed
            .iter()
            .map(|(root, paths)| {
                let mut out: BTreeMap<String, Mask> = BTreeMap::new();
                for (k, m) in paths {
                    *out.entry(reindexed(k, name, step).unwrap_or_else(|| k.clone())).or_default() |= m;
                }
                (*root, out)
            })
            .collect();
        self.st.freed = Rc::new(freed);
    }

    fn bind(&mut self, name: &str, ownership: Ownership, declared: &Type, mut v: Val) {
        if !matches!(declared, Type::Infer | Type::I64) && (v.ty.is_none() || !holds_pointer(Some(declared))) {
            v.ty = Some(declared.clone());
        }
        self.renamed(name, None);
        let borrowed = matches!(ownership, Ownership::View | Ownership::Inout) && !v.temp;
        v.owns = !borrowed && self.needs_drop(v.ty.as_ref());
        v.replaces = ownership != Ownership::View;
        v.temp = false;
        let v = self.filtered(v);
        self.st.push(name, v);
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

    fn exit_check(&mut self, span: Span) {
        let dangling: Vec<Rc<str>> = self.st.vars[..self.params]
            .iter()
            .filter(|(_, v)| v.borrow.iter().any(|o| self.st.released.contains(o)))
            .map(|(n, _)| n.clone())
            .collect();
        for n in dangling {
            self.diag(span, format!("use-after-free: parameter `{}` still borrows a freed buffer on return", n));
        }
    }

    fn leave(&mut self, ret: Val, span: Span) {
        self.exit_check(span);
        if !self.cx.track {
            return;
        }
        self.st.push("", Val { owns: false, ..ret });
        self.drop_from(0, span);
        if let Some(ty) = self.unit.clone() {
            self.drop_parts(&ty, span);
        }
        let ret = self.st.vars.pop().map(|(_, v)| v.prov.clone()).unwrap_or_default();
        let mut st = self.st.clone();
        st.vars.truncate(self.params);
        self.exit = Some(match self.exit.take() {
            Some(prev) => Exit {
                ret: self.ids.join(&prev.ret, &prev.st.freed, &ret, &st.freed),
                st: prev.st.merge(st, &mut self.ids),
            },
            None => Exit { st, ret },
        });
    }

    fn refine(&mut self, cond: &Expr, truth: bool) -> (bool, usize) {
        let mut parts = Vec::new();
        conjuncts(cond, &mut parts);
        if !self.cx.track || (!truth && parts.len() > 1) {
            return (true, 0);
        }
        let mut pushed = 0;
        for part in parts {
            let Some((e, zero_when_true)) = zero_test(part) else {
                continue;
            };
            let Some((i, rel)) = self.located(e) else {
                continue;
            };
            let prov = self.st.vars[i].1.prov.clone();
            let tested = self.project(&prov, &rel, 0);
            if zero_when_true == truth {
                if is_exact(&rel) {
                    write(&mut self.st.var(i).prov, &rel, &single(ZERO), true);
                }
            } else if is_zero(&tested) {
                return (false, pushed);
            } else if let Some(slot) = tested.get("").filter(|s| s.len() == 1) {
                if let Some((p, path)) = slot.keys().next().and_then(|o| self.ids.entry(*o)) {
                    self.guards.push((p, portable(path)));
                    pushed += 1;
                }
            }
        }
        (true, pushed)
    }

    fn branch(&mut self, cond: &Expr, truth: bool, counted: bool, body: &[Stmt], span: Span) -> Option<State> {
        let kills = counted.then(|| (self.out.kills.clone(), self.log.len(), self.st.freed.clone()));
        let (feasible, pushed) = self.refine(cond, truth);
        let ended = feasible && !self.block(body, span);
        self.guards.truncate(self.guards.len() - pushed);
        if let Some((kills, mark, freed)) = kills {
            self.out.kills = kills;
            let killed: Origins = self.log[mark..].iter().flat_map(|o| self.ids.covered_by(*o)).collect();
            for (_, v) in &mut self.st.vars {
                if v.prov.values().any(|s| s.keys().any(|o| killed.contains(o))) {
                    let revived = |s: &mut Slot| {
                        s.iter_mut().filter(|(o, _)| killed.contains(o)).for_each(|(o, m)| *m = self.ids.killed(*o, &freed));
                    };
                    Rc::make_mut(v).prov.values_mut().for_each(revived);
                }
            }
            self.st.freed = freed;
        }
        ended.then(|| self.st.clone())
    }

    fn arms(&mut self, scrutinee: &Expr, arms: &[MatchArm], value: bool) -> (bool, Val) {
        let mut scr = self.eval(scrutinee);
        let decl = match &scr.ty {
            Some(Type::Enum(n)) => self.cx.table.enum_decl(&self.crate_name, n),
            _ => None,
        };
        let outer = self.st.vars.len();
        let mut source = self.located(scrutinee).filter(|(_, rel)| rel.is_empty()).map(|(i, _)| i);
        scr.owns = scr.temp && self.needs_drop(scr.ty.as_ref());
        scr.temp = false;
        if scr.owns {
            source = Some(outer);
        }
        self.st.push("", scr.clone());
        let pre = self.st.clone();
        let mut ends = Vec::new();
        let mut result: Option<Val> = None;
        let mut freed = Rc::new(Freed::new());
        let mut variants = BTreeSet::new();
        let mut wildcard = false;
        for arm in arms {
            self.st = pre.clone();
            let variant = match arm.pattern.as_ref().map(|p| &p.kind) {
                Some(ExprKind::EnumVariant { variant, .. }) => Some(variant.clone()),
                None => {
                    wildcard = true;
                    None
                }
                _ => None,
            };
            if let Some(b) = &arm.binding {
                let payload = decl.and_then(|d| {
                    d.variants
                        .iter()
                        .find(|x| Some(&x.name) == variant.as_ref())
                        .and_then(|x| x.payload.clone())
                });
                self.renamed(b, None);
                let prov = self.project(&scr.prov, "?", scr.sweep);
                let v = Val { prov, borrow: scr.borrow.clone(), ty: payload, sweep: scr.sweep, source, ..Val::default() };
                let v = self.filtered(v);
                self.st.push(b, v);
            }
            variants.extend(variant);
            let tail = match arm.body.last() {
                Some(Stmt { kind: StmtKind::Expr(t), .. }) if value && !diverges(t) => Some(t),
                _ => None,
            };
            let body = if tail.is_some() { &arm.body[..arm.body.len() - 1] } else { &arm.body[..] };
            let diverged = body.iter().any(|s| self.stmt(s));
            if !diverged {
                let end = arm.body.last().map_or(scrutinee.span, |s| s.span);
                let got = tail.map(|t| self.consume(t));
                let held = self.st.vars.len();
                self.st.push("", Val { owns: false, ..got.clone().unwrap_or_default() });
                self.drop_from(outer, end);
                if let Some(v) = got {
                    let v = Val { prov: self.st.vars[held].1.prov.clone(), ..v };
                    result = Some(match result.take() {
                        Some(r) => Val {
                            prov: self.ids.join(&r.prov, &freed, &v.prov, &self.st.freed),
                            borrow: r.borrow.union(&v.borrow).copied().collect(),
                            owner: r.owner && v.owner,
                            ty: r.ty.or(v.ty),
                            sweep: r.sweep | v.sweep,
                            counted: r.counted && v.counted,
                            temp: r.temp || v.temp,
                            ..Val::default()
                        },
                        None => v,
                    });
                    join_freed(Rc::make_mut(&mut freed), &self.st.freed);
                }
                self.st.vars.truncate(outer);
                ends.push(self.st.clone());
            }
        }
        if !wildcard && !decl.is_some_and(|d| d.variants.iter().all(|v| variants.contains(&v.name))) {
            self.st = pre.clone();
            self.drop_from(outer, scrutinee.span);
            self.st.vars.truncate(outer);
            ends.push(self.st.clone());
        }
        let result = result.unwrap_or_default();
        match self.join(ends) {
            Some(st) => {
                self.st = st;
                (false, result)
            }
            None => {
                self.st = pre;
                self.st.vars.truncate(outer);
                (true, result)
            }
        }
    }

    fn join(&mut self, states: Vec<State>) -> Option<State> {
        let ids = &mut self.ids;
        states.into_iter().reduce(|a, b| a.merge(b, ids))
    }

    fn alias_roots(&mut self, name: &str, value: &Expr) {
        let mut roots = BTreeSet::new();
        collect_from_array_roots(value, &self.st.aliases, &mut roots);
        for root in roots {
            if root != *name {
                self.st.add_alias(&root, name);
            }
        }
    }

    fn retire(&mut self, bit: Mask) {
        let settle = |m: &mut Mask| {
            if *m & bit != 0 {
                *m = (*m & !bit) | KILLED;
            }
        };
        let stale = |p: &Paths| p.values().any(|s| s.values().any(|m| m & bit != 0));
        for (_, v) in &mut self.st.vars {
            if stale(&v.prov) {
                Rc::make_mut(v).prov.values_mut().flat_map(BTreeMap::values_mut).for_each(settle);
            }
        }
        if self.st.cells.values().any(stale) {
            let cells = Rc::make_mut(&mut self.st.cells);
            cells.values_mut().flat_map(BTreeMap::values_mut).flat_map(BTreeMap::values_mut).for_each(settle);
        }
        if self.st.freed.values().flat_map(BTreeMap::values).any(|m| m & bit != 0) {
            Rc::make_mut(&mut self.st.freed).values_mut().flat_map(BTreeMap::values_mut).for_each(settle);
        }
    }

    fn looping(&mut self, s: &Stmt, cond: &Expr, body: &[Stmt]) {
        let next = 1 << (1 + self.bits.len().min(62));
        let bit = *self.bits.entry(s).or_insert(next);
        self.retire(bit);
        let mut assigned = BTreeSet::new();
        assigned_names(body, &mut assigned);
        let mut head = self.st.clone();
        if let Some(prev) = self.heads.remove(&(s as *const Stmt)) {
            if prev.vars.len() == head.vars.len() {
                head = head.merge(prev, &mut self.ids);
            }
        }
        self.loops.push(Loop { bit, assigned });
        loop {
            self.st = head.clone();
            let counted = self.eval(cond).counted;
            let entered = self.st.clone();
            self.refine_exit(cond);
            let exit = std::mem::replace(&mut self.st, entered);
            self.breaks.push((exit.vars.len(), Vec::new()));
            let end = self.branch(cond, true, counted, body, cond.span);
            let next = match end {
                Some(end) => head.clone().merge(end, &mut self.ids),
                None => head.clone(),
            };
            let breaks = self.breaks.pop().map(|b| b.1).unwrap_or_default();
            if next == head {
                self.loops.pop();
                self.heads.insert(s, head);
                let ids = &mut self.ids;
                self.st = breaks.into_iter().fold(exit, |a, b| a.merge(b, ids));
                return;
            }
            head = next;
        }
    }

    fn refine_exit(&mut self, cond: &Expr) {
        let (_, pushed) = self.refine(cond, false);
        self.guards.truncate(self.guards.len() - pushed);
    }

    fn stmt(&mut self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Let { name, ty, value, ownership, .. } => {
                let mut v = self.consume(value);
                v.owner = matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "mem.alloc");
                self.bind(name, *ownership, ty, v);
                self.alias_roots(name, value);
                false
            }
            StmtKind::LetMatch { name, ty, scrutinee, arms, ownership, .. } => {
                let (diverged, v) = self.arms(scrutinee, arms, true);
                if !diverged {
                    self.bind(name, *ownership, ty, v);
                }
                diverged
            }
            StmtKind::Assign { name, value } => {
                let mut v = self.consume(value);
                v.owner = matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "mem.alloc");
                if let Some(i) = self.st.find(name) {
                    let old = self.st.vars[i].1.clone();
                    if v.ty.is_none() || !holds_pointer(old.ty.as_ref()) {
                        v.ty = old.ty.clone();
                    }
                    if old.replaces {
                        if let Some(ty) = old.ty.clone() {
                            let held = self.st.vars.len();
                            self.st.push("", v);
                            self.drop_at(i, "", &ty, s.span, &format!("the old value of `{name}`"));
                            v = Val::clone(&self.st.vars[held].1);
                            self.st.vars.truncate(held);
                        }
                    }
                    let step = match &value.kind {
                        ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) => match (&l.kind, &r.kind) {
                            (ExprKind::Var(n), ExprKind::Int(by)) if n == name => {
                                Some(if *op == BinOp::Add { *by } else { by.wrapping_neg() })
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    self.renamed(name, step);
                    (v.owns, v.replaces, v.temp, v.source) = (old.owns, old.replaces, false, None);
                    let v = self.filtered(v);
                    *self.st.var(i) = v.clone();
                    self.st.propagate_aliases(name, &v, None);
                }
                self.alias_roots(name, value);
                false
            }
            StmtKind::FieldAssign { target, fields, value } => {
                let v = self.consume(value);
                if let Some(i) = self.st.find(target) {
                    let rel: String = fields.iter().map(|f| format!(".{f}")).collect();
                    let ty = fields.iter().fold(self.st.vars[i].1.ty.clone(), |t, f| self.field_ty(t.as_ref(), f));
                    self.st.push("", v);
                    if let Some(ty) = ty.as_ref().filter(|_| self.st.vars[i].1.replaces) {
                        self.drop_at(i, &rel, ty, s.span, &format!("the old value of `{target}{rel}`"));
                    }
                    let v = self.st.vars.pop().map(|(_, v)| Val::clone(&v)).unwrap_or_default();
                    let var = self.st.var(i);
                    var.borrows(&v);
                    if holds_pointer(ty.as_ref()) {
                        write(&mut var.prov, &rel, &v.prov, true);
                    }
                    self.st.propagate_aliases(target, &v, None);
                    self.renamed(target, None);
                }
                false
            }
            StmtKind::IndexAssign { array, index, value } => {
                self.eval(index);
                let v = self.consume(value);
                if let Some(i) = self.st.find(array) {
                    let base_v = self.st.vars[i].1.clone();
                    self.check(&base_v, &Expr { kind: ExprKind::Var(array.clone()), span: s.span });
                    if matches!(base_v.ty, Some(Type::Slice(_)) | None) {
                        Rc::make_mut(&mut self.st.escaped).extend(v.borrow.iter().copied());
                    }
                    let (key, sweep) = self.index(index);
                    let elem = match &base_v.ty {
                        Some(Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t)) => Some((**t).clone()),
                        _ => None,
                    };
                    if let Some(ty) = elem.as_ref().filter(|_| base_v.replaces && sweep == 0) {
                        self.drop_at(i, &key, ty, s.span, &format!("the old value of `{array}[{}]`", index.to_source()));
                    }
                    let var = self.st.var(i);
                    var.borrows(&v);
                    if holds_pointer(elem.as_ref()) {
                        write(&mut var.prov, &key, &v.prov, true);
                    }
                    self.st.propagate_aliases(array, &v, holds_pointer(elem.as_ref()).then_some(ANY_INDEX));
                }
                false
            }
            StmtKind::If { cond, then_body, else_body } => {
                let counted = self.eval(cond).counted;
                let pre = self.st.clone();
                let mut ends = Vec::new();
                for (truth, body) in [(true, then_body), (false, else_body)] {
                    self.st = pre.clone();
                    ends.extend(self.branch(cond, truth, counted, body, s.span));
                }
                match self.join(ends) {
                    Some(st) => {
                        self.st = st;
                        false
                    }
                    None => true,
                }
            }
            StmtKind::Match { scrutinee, arms } => self.arms(scrutinee, arms, false).0,
            StmtKind::While { cond, body, .. } => {
                self.looping(s, cond, body);
                false
            }
            StmtKind::Break => {
                if let Some(depth) = self.breaks.last().map(|b| b.0) {
                    self.drop_from(depth, s.span);
                    let mut snap = self.st.clone();
                    snap.vars.truncate(depth);
                    if let Some((_, states)) = self.breaks.last_mut() {
                        states.push(snap);
                    }
                }
                true
            }
            StmtKind::Return(value) => {
                let v = self.consume(value);
                self.leave(v, s.span);
                true
            }
            StmtKind::Expr(x) => {
                let v = self.eval(x);
                if v.temp {
                    self.drop_value(v, s.span, "an unused value");
                }
                diverges(x)
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
        }
    }

    fn outside(&self, slot: &Slot, fresh: &mut BTreeMap<Origin, u32>) -> OutSlot {
        let mut out = OutSlot::new();
        for (o, m) in slot {
            let from = match self.ids.entry(*o) {
                _ if *o == ZERO => Outside::Zero,
                Some((i, path)) if is_exact(&portable(path)) && !segments(path).contains(&"*") => {
                    Outside::Entry(i, portable(path))
                }
                _ => {
                    let next = fresh.len() as u32;
                    Outside::Fresh(*fresh.entry(*o).or_insert(next))
                }
            };
            *out.entry(from).or_default() |= *m != 0;
        }
        out
    }

    fn finish(mut self, params: &[Param]) -> (BorrowReport, Placement, BTreeSet<String>) {
        if let Some(exit) = self.exit.take() {
            let mut fresh = BTreeMap::new();
            for (k, slot) in &exit.ret {
                let slot = self.outside(slot, &mut fresh);
                if !slot.is_empty() {
                    let into = self.out.rets.entry(portable(k)).or_default();
                    slot.into_iter().for_each(|(o, dead)| *into.entry(o).or_default() |= dead);
                }
            }
            for (o, held) in exit.st.cells.iter() {
                let Some((i, path)) = self.ids.entry(*o).filter(|(_, p)| !segments(p).contains(&"*")) else {
                    continue;
                };
                let path = portable(path);
                for (k, slot) in held.iter().filter(|(k, _)| !k.is_empty()) {
                    let key = portable(k);
                    let mut out = self.outside(slot, &mut BTreeMap::new());
                    out.retain(|o, _| !matches!(o, Outside::Fresh(_)));
                    if out.is_empty() && !is_exact(&key) {
                        continue;
                    }
                    let key = if self.out.cells.len() < CELL_LIMIT { key } else { ANY_INDEX.to_string() };
                    let into = self.out.cells.entry((i, path.clone(), key)).or_default();
                    out.into_iter().for_each(|(o, dead)| *into.entry(o).or_default() |= dead);
                }
            }
            for (i, (p, (_, v))) in params.iter().zip(&exit.st.vars).enumerate() {
                let by_value = p.ownership != Ownership::Inout && (p.ty.is_numeric() || v.owns);
                if by_value || p.ownership == Ownership::View {
                    continue;
                }
                for (k, slot) in &v.prov {
                    let path = portable(k);
                    let out = self.outside(slot, &mut fresh);
                    if out != OutSlot::from([(Outside::Entry(i, path.clone()), false)]) {
                        let into = self.out.exits.entry((i, path)).or_default();
                        out.into_iter().for_each(|(o, dead)| *into.entry(o).or_default() |= dead);
                    }
                }
            }
        }
        self.out.coarsen();
        (self.report, self.out, self.asked)
    }
}

fn single_slot(slot: Slot) -> Paths {
    Paths::from([(String::new(), slot)])
}

pub(crate) fn analyze(cx: Context<'_, '_>, f: &FnDecl, unit: bool) -> (BorrowReport, Placement, BTreeSet<String>) {
    let track = cx.track;
    let mut flow = Flow {
        cx,
        crate_name: f.crate_name.clone(),
        unit: f.params.first().filter(|_| unit).map(|p| p.ty.clone()),
        asked: BTreeSet::new(),
        params: f.params.len(),
        ids: Ids::new(),
        breaks: Vec::new(),
        loops: Vec::new(),
        heads: HashMap::new(),
        bits: HashMap::new(),
        indexed: BTreeSet::new(),
        guards: Vec::new(),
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
    flow.finish(&f.params)
}

const CYCLE_ROUNDS: usize = 8;
const CELL_LIMIT: usize = 32;

pub(crate) fn place_all(cx: Context<'_, '_>, bodies: &BTreeMap<String, (&FnDecl, bool)>) -> Placed {
    let mut out = Placed::default();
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
            let (f, unit) = bodies[key];
            let (report, placement, mut asked) = analyze(Context { placements: &out.placements, ..cx }, f, unit);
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
            out.placements.insert(key.to_string(), Rc::new(placement));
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
    for _ in 0..CYCLE_ROUNDS {
        for key in std::mem::take(&mut again) {
            let (f, unit) = bodies[key.as_str()];
            let (report, placement, _) = analyze(Context { placements: &out.placements, ..cx }, f, unit);
            if *out.placements[&key] != placement {
                again.extend(users.get(&key).into_iter().flatten().cloned());
                out.placements.insert(key.clone(), Rc::new(placement));
            }
            out.reports.insert(key, report);
        }
    }
    out
}
