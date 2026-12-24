use std::collections::{BTreeMap, BTreeSet, HashSet};
use word_ast::ast::*;

use crate::own::TypeTable;

type Origin = (usize, bool);
type Origins = BTreeSet<Origin>;

#[derive(Clone, Default, PartialEq)]
struct Val {
    ptr: Origins,
    borrow: Origins,
    owner: bool,
    ty: Option<Type>,
}

impl Val {
    fn of(ty: Option<Type>) -> Self {
        Val { ty, ..Val::default() }
    }

    fn absorb(&mut self, other: &Val) {
        self.ptr.extend(other.ptr.iter().copied());
        self.borrow.extend(other.borrow.iter().copied());
    }
}

#[derive(Clone, Default, PartialEq)]
struct State {
    vars: Vec<(String, Val)>,
    freed: Origins,
    escaped: Origins,
    aliases: BTreeMap<String, BTreeSet<String>>,
}

impl State {
    fn merge(mut self, other: State) -> State {
        for ((_, a), (_, b)) in self.vars.iter_mut().zip(other.vars) {
            a.absorb(&b);
            a.owner &= b.owner;
            if a.ty.is_none() {
                a.ty = b.ty;
            }
        }
        self.freed.extend(other.freed);
        self.escaped.extend(other.escaped);
        for (k, vs) in other.aliases {
            self.aliases.entry(k).or_default().extend(vs);
        }
        self
    }

    fn find(&self, name: &str) -> Option<usize> {
        self.vars.iter().rposition(|(n, _)| n == name)
    }

    fn add_alias(&mut self, a: &str, b: &str) {
        self.aliases.entry(a.to_string()).or_default().insert(b.to_string());
        self.aliases.entry(b.to_string()).or_default().insert(a.to_string());
    }

    fn propagate_aliases(&mut self, name: &str, val: &Val) {
        let mut queue = vec![name.to_string()];
        let mut seen = BTreeSet::from([name.to_string()]);
        while let Some(cur) = queue.pop() {
            if let Some(peers) = self.aliases.get(&cur).cloned() {
                for p in peers {
                    if seen.insert(p.clone()) {
                        if let Some(i) = self.find(&p) {
                            self.vars[i].1.absorb(val);
                        }
                        queue.push(p);
                    }
                }
            }
        }
    }
}

fn join(states: Vec<State>) -> Option<State> {
    states.into_iter().reduce(State::merge)
}

#[derive(Default)]
pub(crate) struct BorrowReport {
    pub(crate) diags: Vec<(Span, String)>,
    pub(crate) untracked: HashSet<Span>,
}

struct Flow<'t, 'a> {
    table: &'t TypeTable<'a>,
    frees: &'t BTreeMap<String, BTreeSet<usize>>,
    crate_name: String,
    params: usize,
    sites: Vec<Span>,
    breaks: Vec<(usize, Vec<State>)>,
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

impl<'t, 'a> Flow<'t, 'a> {
    fn contains_slice(&self, ty: &Type) -> bool {
        self.table.contains_slice(&self.crate_name, ty, 0)
    }

    fn contains_slice_of_slice(&self, ty: &Type) -> bool {
        self.table.contains_slice_of_slice(&self.crate_name, ty, 0)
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
        v
    }

    fn check(&mut self, v: &Val, e: &Expr) {
        if v.borrow.iter().any(|o| self.st.freed.contains(o)) {
            self.diag(
                e.span,
                format!("use-after-free: `{}` borrows a buffer that was (or may have been) freed", e.to_source()),
            );
        }
    }

    fn field_ty(&self, base: Option<&Type>, field: &str) -> Option<Type> {
        match base? {
            Type::Struct(n) => self
                .table
                .struct_decl(&self.crate_name, n)
                .and_then(|s| s.fields.iter().find(|(f, _)| f == field))
                .map(|(_, t)| t.clone()),
            Type::Slice(_) if field == "len" => Some(Type::I64),
            _ => None,
        }
    }

    fn place(&mut self, e: &Expr) -> Val {
        match &e.kind {
            ExprKind::Var(n) => match self.st.find(n) {
                Some(i) => {
                    let mut v = self.st.vars[i].1.clone();
                    v.owner = false;
                    v
                }
                None => Val::default(),
            },
            ExprKind::FieldAccess(base, field) => {
                let mut v = self.place(base);
                v.ty = self.field_ty(v.ty.as_ref(), field);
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

    fn inner(&mut self, e: &Expr) -> Val {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Unit | ExprKind::NewResource { .. } => Val::default(),
            ExprKind::Float(_) => Val::of(Some(Type::F64)),
            ExprKind::Bool(_) => Val::of(Some(Type::Bool)),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Index(..) => self.place(e),
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(_, l, r) = &cur.kind {
                    rights.push(r.as_ref());
                    cur = l;
                }
                let mut out = Val::default();
                let a = self.eval(cur);
                out.ptr.extend(a.ptr);
                for r in rights.into_iter().rev() {
                    let b = self.eval(r);
                    out.ptr.extend(b.ptr);
                }
                out
            }
            ExprKind::UnOp(_, x) => {
                let v = self.eval(x);
                Val { ptr: v.ptr, ..Val::default() }
            }
            ExprKind::Cast(x, ty) => {
                let v = self.eval(x);
                Val { ptr: v.ptr, ty: Some(ty.clone()), ..Val::default() }
            }
            ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) => {
                let v = self.eval(x);
                let ty = v.ty.clone().map(|t| Type::Array(Box::new(t), 1));
                Val { ty, owner: false, ..v }
            }
            ExprKind::ArrayLit(es) => {
                let mut elem = None;
                let mut out = Val::default();
                for x in es {
                    let v = self.eval(x);
                    out.absorb(&v);
                    elem = elem.or(v.ty);
                }
                out.ty = elem.map(|t| Type::Array(Box::new(t), es.len()));
                out
            }
            ExprKind::StructLit { name, fields, .. } => {
                let mut out = Val::of(Some(Type::Struct(name.clone())));
                for (_, x) in fields {
                    let v = self.eval(x);
                    out.absorb(&v);
                }
                out
            }
            ExprKind::EnumVariant { enum_name, payload, .. } => {
                let mut out = Val::of(Some(Type::Enum(enum_name.clone())));
                if let Some(p) = payload {
                    let v = self.eval(p);
                    out.absorb(&v);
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

    fn alloc(&mut self, span: Span) -> Val {
        let site = match self.sites.iter().position(|s| *s == span) {
            Some(i) => i,
            None => {
                self.sites.push(span);
                self.sites.len() - 1
            }
        };
        let (cur, old) = ((site, false), (site, true));
        let age = |set: &mut Origins| {
            if set.remove(&cur) {
                set.insert(old);
            }
        };
        for (_, v) in &mut self.st.vars {
            age(&mut v.ptr);
            age(&mut v.borrow);
        }
        age(&mut self.st.freed);
        age(&mut self.st.escaped);
        Val { ptr: Origins::from([cur]), owner: true, ty: Some(Type::I64), ..Val::default() }
    }

    fn release(&mut self, origins: &Origins, span: Span) {
        if origins.iter().any(|o| self.st.escaped.contains(o)) {
            self.diag(
                span,
                "use-after-free: buffer is freed while a slice of it is stored in memory that outlives this value".to_string(),
            );
        }
        self.st.freed.extend(origins.iter().copied());
    }

    fn call(&mut self, e: &Expr, callee: &str, args: &[Expr], type_args: &[Type]) -> Val {
        let table = self.table;
        if let Some(sig) = table.sig(&self.crate_name, callee) {
            let mut all = Val::default();
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                let v = self.eval(a);
                all.absorb(&v);
                vals.push(v);
            }
            let key = [format!("{}::{}", self.crate_name, callee), callee.to_string()]
                .into_iter()
                .find_map(|k| self.frees.get(&k));
            if let Some(freed) = key {
                for &i in freed {
                    if let Some(v) = vals.get(i) {
                        self.release(&v.ptr.clone(), e.span);
                    }
                }
            }
            for (p, a) in sig.params.iter().zip(args) {
                if p.ownership == Ownership::View {
                    continue;
                }
                let carries_sos = self.contains_slice_of_slice(&p.ty);
                if carries_sos {
                    self.st.escaped.extend(all.borrow.iter().copied());
                    let mut embedded = BTreeSet::new();
                    collect_from_array_roots(a, &self.st.aliases, &mut embedded);
                    for r in embedded {
                        if let Some(idx) = self.st.find(&r) {
                            self.st.vars[idx].1.absorb(&all);
                        }
                        self.st.propagate_aliases(&r, &all);
                    }
                }
                let Some(i) = root_var(a).and_then(|n| self.st.find(n)) else {
                    continue;
                };
                let root_name = self.st.vars[i].0.clone();
                match &p.ty {
                    _ if carries_sos => {
                        self.st.vars[i].1.absorb(&all);
                        self.st.propagate_aliases(&root_name, &all);
                    }
                    Type::Slice(_) => {}
                    t if self.contains_slice(t) => {
                        self.st.vars[i].1.absorb(&all);
                        self.st.propagate_aliases(&root_name, &all);
                    }
                    _ if p.ownership == Ownership::Inout => {
                        let ptr = all.ptr.clone();
                        let v = &mut self.st.vars[i].1;
                        v.ptr.extend(ptr);
                        v.owner = false;
                    }
                    _ => {}
                }
            }
            let mut out = Val::of(Some(sig.ret_ty.clone()));
            out.ptr = all.ptr.clone();
            if self.contains_slice(sig.ret_ty) {
                out.borrow = all.borrow;
                out.borrow.extend(all.ptr);
            }
            return out;
        }
        match callee {
            "mem.alloc" => {
                for a in args {
                    self.eval(a);
                }
                self.alloc(e.span)
            }
            "mem.free" => {
                self.require_owner(e, args);
                let mut ptr = Origins::new();
                for (i, a) in args.iter().enumerate() {
                    let v = self.eval(a);
                    if i == 0 {
                        if v.ptr.iter().any(|o| self.st.freed.contains(o)) {
                            self.report.untracked.insert(e.span);
                        }
                        ptr = v.ptr;
                    }
                }
                self.release(&ptr, e.span);
                Val::default()
            }
            "slice.len" => {
                for a in args {
                    self.place(a);
                }
                Val::of(Some(Type::I64))
            }
            "slice.from_buf" | "mem.slice" => {
                if callee == "slice.from_buf" {
                    self.require_owner(e, args);
                }
                let elem = type_args.first().cloned().unwrap_or(Type::U8);
                let mut out = Val::of(Some(Type::Slice(Box::new(elem))));
                for (i, a) in args.iter().enumerate() {
                    let v = self.eval(a);
                    if i == 0 {
                        out.borrow.extend(v.ptr);
                        out.borrow.extend(v.borrow);
                    }
                }
                out
            }
            "slice.from_array" => {
                let mut out = Val::default();
                for (i, a) in args.iter().enumerate() {
                    let v = self.eval(a);
                    if i == 0 {
                        let elem = match v.ty {
                            Some(Type::Array(t, _)) | Some(Type::NamedArray(t, _)) => Some(Type::Slice(t)),
                            other => other,
                        };
                        out = Val {
                            ptr: v.ptr,
                            borrow: v.borrow,
                            owner: false,
                            ty: elem,
                        };
                    }
                }
                self.filtered(out)
            }
            "slice.sub" | "slice.subslice" | "slice.get" => {
                let mut out = Val::default();
                for (i, a) in args.iter().enumerate() {
                    let v = self.eval(a);
                    if i == 0 {
                        out = v;
                        out.owner = false;
                    }
                }
                if callee == "slice.get" {
                    out.ty = match out.ty {
                        Some(Type::Slice(t)) => Some(*t),
                        _ => None,
                    };
                }
                self.filtered(out)
            }
            "slice.set" | "slice.store_u8" | "slice.store_i64" => {
                for (i, a) in args.iter().enumerate() {
                    let v = self.eval(a);
                    if i == 2 {
                        self.st.escaped.extend(v.borrow);
                    }
                }
                Val::default()
            }
            "mem.load_u8" | "mem.store_u8" | "mem.load_i64" | "mem.store_i64" | "mem.load_u64" | "mem.store_u64" => {
                self.require_owner(e, args);
                for a in args {
                    self.eval(a);
                }
                Val::default()
            }
            "os.env" => {
                for a in args {
                    self.eval(a);
                }
                Val::of(Some(Type::Slice(Box::new(Type::U8))))
            }
            "mem.take" | "mem.copy" => {
                for a in args {
                    self.eval(a);
                }
                Val::of(type_args.first().cloned())
            }
            _ => {
                for a in args {
                    self.eval(a);
                }
                Val::default()
            }
        }
    }

    fn bind(&mut self, name: &str, declared: &Type, mut v: Val) {
        if v.ty.is_none() && !matches!(declared, Type::Infer | Type::I64) {
            v.ty = Some(declared.clone());
        }
        let v = self.filtered(v);
        self.st.vars.push((name.to_string(), v));
    }

    fn block(&mut self, stmts: &[Stmt]) -> bool {
        let depth = self.st.vars.len();
        let diverged = stmts.iter().any(|s| self.stmt(s));
        self.st.vars.truncate(depth);
        diverged
    }

    fn exit_check(&mut self, span: Span) {
        let dangling: Vec<String> = self.st.vars[..self.params]
            .iter()
            .filter(|(_, v)| v.borrow.iter().any(|o| self.st.freed.contains(o)))
            .map(|(n, _)| n.clone())
            .collect();
        for n in dangling {
            self.diag(span, format!("use-after-free: parameter `{}` still borrows a freed buffer on return", n));
        }
    }

    fn arms(&mut self, scrutinee: &Expr, arms: &[MatchArm], value: bool) -> (bool, Val) {
        let scr = self.eval(scrutinee);
        let decl = match &scr.ty {
            Some(Type::Enum(n)) => self.table.enum_decl(&self.crate_name, n),
            _ => None,
        };
        let pre = self.st.clone();
        let mut ends = Vec::new();
        let mut result = Val { owner: true, ..Val::default() };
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
                let mut v = scr.clone();
                v.owner = false;
                v.ty = decl.and_then(|d| {
                    d.variants
                        .iter()
                        .find(|x| Some(&x.name) == variant.as_ref())
                        .and_then(|x| x.payload.clone())
                });
                let v = self.filtered(v);
                self.st.vars.push((b.clone(), v));
            }
            variants.extend(variant);
            let tail = match arm.body.last() {
                Some(Stmt { kind: StmtKind::Expr(t), .. }) if value && !diverges(t) => Some(t),
                _ => None,
            };
            let body = if tail.is_some() { &arm.body[..arm.body.len() - 1] } else { &arm.body[..] };
            let diverged = body.iter().any(|s| self.stmt(s));
            if !diverged {
                if let Some(t) = tail {
                    let v = self.eval(t);
                    result.absorb(&v);
                    result.owner &= v.owner;
                    result.ty = result.ty.take().or(v.ty);
                }
                self.st.vars.truncate(pre.vars.len());
                ends.push(self.st.clone());
            }
        }
        if !wildcard && !decl.is_some_and(|d| d.variants.iter().all(|v| variants.contains(&v.name))) {
            ends.push(pre.clone());
        }
        match join(ends) {
            Some(st) => {
                self.st = st;
                (false, result)
            }
            None => {
                self.st = pre;
                (true, result)
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Let { name, ty, value, .. } => {
                let mut v = self.eval(value);
                v.owner = matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "mem.alloc");
                self.bind(name, ty, v);
                let mut roots = BTreeSet::new();
                collect_from_array_roots(value, &self.st.aliases, &mut roots);
                for root in roots {
                    if root != *name {
                        self.st.add_alias(&root, name);
                    }
                }
                false
            }
            StmtKind::LetMatch { name, ty, scrutinee, arms, .. } => {
                let (diverged, v) = self.arms(scrutinee, arms, true);
                if !diverged {
                    self.bind(name, ty, v);
                }
                diverged
            }
            StmtKind::Assign { name, value } => {
                let mut v = self.eval(value);
                v.owner = matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "mem.alloc");
                if let Some(i) = self.st.find(name) {
                    if v.ty.is_none() {
                        v.ty = self.st.vars[i].1.ty.clone();
                    }
                    let v = self.filtered(v);
                    self.st.vars[i].1 = v.clone();
                    self.st.propagate_aliases(name, &v);
                }
                let mut roots = BTreeSet::new();
                collect_from_array_roots(value, &self.st.aliases, &mut roots);
                for root in roots {
                    if root != *name {
                        self.st.add_alias(&root, name);
                    }
                }
                false
            }
            StmtKind::FieldAssign { target, value, .. } => {
                let v = self.eval(value);
                if let Some(i) = self.st.find(target) {
                    self.st.vars[i].1.absorb(&v);
                    self.st.propagate_aliases(target, &v);
                }
                false
            }
            StmtKind::IndexAssign { array, index, value } => {
                self.eval(index);
                let v = self.eval(value);
                if let Some(i) = self.st.find(array) {
                    let base_v = self.st.vars[i].1.clone();
                    self.check(&base_v, &Expr { kind: ExprKind::Var(array.clone()), span: s.span });
                    if matches!(self.st.vars[i].1.ty, Some(Type::Slice(_)) | None) {
                        self.st.escaped.extend(v.borrow.iter().copied());
                    }
                    self.st.vars[i].1.absorb(&v);
                    self.st.propagate_aliases(array, &v);
                }
                false
            }
            StmtKind::If { cond, then_body, else_body } => {
                self.eval(cond);
                let pre = self.st.clone();
                let mut ends = Vec::new();
                if !self.block(then_body) {
                    ends.push(self.st.clone());
                }
                self.st = pre.clone();
                if !self.block(else_body) {
                    ends.push(self.st.clone());
                }
                match join(ends) {
                    Some(st) => {
                        self.st = st;
                        false
                    }
                    None => true,
                }
            }
            StmtKind::Match { scrutinee, arms } => self.arms(scrutinee, arms, false).0,
            StmtKind::While { cond, body, .. } => {
                let mut head = self.st.clone();
                loop {
                    self.st = head.clone();
                    self.eval(cond);
                    let exit = self.st.clone();
                    self.breaks.push((exit.vars.len(), Vec::new()));
                    let diverged = self.block(body);
                    let next = if diverged { head.clone() } else { head.clone().merge(self.st.clone()) };
                    let breaks = self.breaks.pop().map(|b| b.1).unwrap_or_default();
                    if next == head {
                        self.st = breaks.into_iter().fold(exit, State::merge);
                        return false;
                    }
                    head = next;
                }
            }
            StmtKind::Break => {
                if let Some((depth, states)) = self.breaks.last_mut() {
                    let mut snap = self.st.clone();
                    snap.vars.truncate(*depth);
                    states.push(snap);
                }
                true
            }
            StmtKind::Return(value) => {
                self.eval(value);
                self.exit_check(s.span);
                true
            }
            StmtKind::Expr(x) => {
                self.eval(x);
                diverges(x)
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
        }
    }
}

pub(crate) fn analyze(
    table: &TypeTable<'_>,
    frees: &BTreeMap<String, BTreeSet<usize>>,
    f: &FnDecl,
) -> BorrowReport {
    let mut flow = Flow {
        table,
        frees,
        crate_name: f.crate_name.clone(),
        params: f.params.len(),
        sites: Vec::new(),
        breaks: Vec::new(),
        st: State::default(),
        report: BorrowReport::default(),
        seen: HashSet::new(),
    };
    for p in &f.params {
        flow.st.vars.push((p.name.clone(), Val::of(Some(p.ty.clone()))));
    }
    if !flow.block(&f.body) {
        flow.exit_check(f.span);
    }
    flow.report
}
