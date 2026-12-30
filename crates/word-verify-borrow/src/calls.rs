use super::{
    content, expr_alias_path, holds_pointer, root_var, single_slot, slice_path, AliasEdge, Flow,
    Val,
};
use crate::counts::Counter;
use crate::prov::{
    embed, flatten, is_exact, is_zero, join_slot, portable, reindexed, single, write, Mask, Origin,
    Outside, Paths, Placement, Slot, Source, ANY_INDEX, ZERO,
};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use word_ast::ast::*;

#[derive(Clone, Copy)]
struct Argument<'a> {
    index: usize,
    path: &'a str,
}

impl Argument<'_> {
    fn separate(self, other: Self) -> bool {
        if self.index != other.index {
            return true;
        }
        let field = |p: &str| p.starts_with('.') && !p.contains(['?', '[', '*']);
        field(self.path)
            && field(other.path)
            && self
                .path
                .split('.')
                .zip(other.path.split('.'))
                .any(|(l, r)| l != r)
    }
}

impl<'t, 'a> Flow<'t, 'a> {
    fn released_arguments<'p>(
        &mut self,
        base: usize,
        key: &str,
        known: Option<&'p Placement>,
        span: Span,
    ) -> BTreeMap<Origin, Argument<'p>> {
        let mut releases = BTreeMap::new();
        if !self.cx.track {
            return releases;
        }
        let mut record = |flow: &mut Self, arg: Argument<'p>, origins: Slot| {
            for origin in origins.into_keys().filter(|o| *o != ZERO) {
                if let Some(previous) = releases.insert(origin, arg).filter(|p| p.separate(arg)) {
                    flow.alias_conflict(span, key, previous, arg);
                }
            }
        };
        if let Some(placement) = known {
            for ((i, path), guards) in &placement.kills {
                if guards.iter().any(|(g, test)| {
                    let Some((_, v)) = self.st.vars.get(base + g).cloned() else {
                        return false;
                    };
                    is_zero(&self.project(&v.prov, test, v.sweep))
                }) {
                    continue;
                }
                if let Some((_, v)) = self.st.vars.get(base + i).cloned() {
                    let projected = self.project(&v.prov, path, v.sweep);
                    record(self, Argument { index: *i, path }, flatten(&projected));
                }
            }
        } else if let Some(indices) = self.cx.explicit.get(key) {
            for i in indices {
                if let Some((_, v)) = self.st.vars.get(base + i) {
                    record(
                        self,
                        Argument {
                            index: *i,
                            path: "",
                        },
                        flatten(&v.prov),
                    );
                }
            }
        }
        releases
    }

    fn alias_conflict(
        &mut self,
        span: Span,
        key: &str,
        release: Argument<'_>,
        other: Argument<'_>,
    ) {
        self.diag(
            span,
            format!(
                "`{key}` may release argument {}{} and access or release argument {}{} from the same allocation",
                release.index + 1, release.path,
                other.index + 1, other.path
            ),
        );
    }

    pub(super) fn user_call(
        &mut self,
        e: &Expr,
        callee: &str,
        args: &[Expr],
        params: &[Param],
    ) -> (Vec<Rc<Val>>, Paths) {
        let base = self.st.vars.len();
        for a in args {
            let v = self.eval(a);
            self.st.push("", v);
        }
        let key = self.callee_key(callee);
        self.asked.insert(key.to_owned());
        let known = self.cx.placements.get(key).filter(|_| self.cx.track);
        if let Some(placement) = known {
            let inputs = self.st.vars[base..]
                .iter()
                .flat_map(|(_, v)| v.prov.values())
                .map(Slot::len)
                .sum::<usize>();
            let outputs = placement
                .rets
                .values()
                .chain(placement.exits.values())
                .chain(placement.cells.values())
                .chain(placement.fresh_cells.values())
                .map(BTreeMap::len)
                .sum::<usize>();
            let projections = placement.uses.len()
                + placement.kills.len()
                + placement.cells.len()
                + placement.fresh_cells.len();
            let cost = inputs
                .saturating_mul(projections + 1)
                .saturating_add(outputs);
            if !self
                .work
                .charge(e.span, "call argument and result origins", cost)
            {
                self.st.vars.truncate(base);
                return (Vec::new(), Paths::new());
            }
        }
        let releases = self.released_arguments(base, key, known, e.span);
        if let Some(freed) = self.cx.frees.get(key).filter(|_| known.is_none()) {
            for i in freed {
                if let Some((_, v)) = self.st.vars.get(base + i) {
                    let sites = v
                        .ptr()
                        .into_iter()
                        .filter(|o| self.ids.is_site(*o))
                        .collect();
                    self.release(&sites, e.span);
                }
            }
        }
        let mut ret = Paths::new();
        let mut exits = Vec::new();
        let mut cells = Vec::new();
        let accesses = known.map(|p| &p.uses).or_else(|| self.cx.derefs.get(key));
        if let Some(accesses) = accesses.filter(|_| self.cx.track) {
            for (i, path) in accesses {
                if let Some((_, v)) = self.st.vars.get(base + i).cloned() {
                    let mut projected = self.project(&v.prov, path, v.sweep);
                    let slot = if known.is_some() {
                        projected.remove("").unwrap_or_default()
                    } else {
                        flatten(&projected)
                    };
                    self.live(&slot, e.span, || {
                        format!(
                            "`{}` accesses reclaimed storage through `{}`",
                            callee,
                            args[*i].to_source()
                        )
                    });
                    for o in slot.keys() {
                        let arg = Argument { index: *i, path };
                        if let Some(&release) = releases.get(o).filter(|p| p.separate(arg)) {
                            self.alias_conflict(e.span, key, release, arg);
                        }
                        if let Some((p, q)) = self.ids.entry(*o) {
                            self.out.uses.insert((p, portable(q)));
                        }
                    }
                }
            }
        }
        if let Some(callee_out) = known {
            let site = self.expr_site(e);
            let sites: BTreeSet<usize> = callee_out
                .rets
                .values()
                .chain(callee_out.exits.values())
                .flat_map(BTreeMap::keys)
                .filter_map(|o| match o {
                    Outside::Fresh(n) => self.ids.known(&Source::Site(e.span, site, n + 1)),
                    _ => None,
                })
                .collect();
            self.age(&sites);
            let before: Vec<Rc<Val>> = self.st.vars[base..]
                .iter()
                .map(|(_, v)| v.clone())
                .collect();
            for ((i, path), slot) in &callee_out.exits {
                exits.push((*i, path.clone(), self.import(slot, &before, e.span, site)));
            }
            for ((i, path, key), slot) in &callee_out.cells {
                if let Some(v) = before.get(*i) {
                    let holders = self
                        .project(&v.prov, path, v.sweep)
                        .remove("")
                        .unwrap_or_default();
                    let got = self.import(slot, &before, e.span, site);
                    cells.extend(
                        holders
                            .into_keys()
                            .filter(|o| *o != ZERO)
                            .map(|o| (o, key.clone(), got.clone())),
                    );
                }
            }
            for ((fresh_id, key), slot) in &callee_out.fresh_cells {
                let holder = self.ids.id(Source::Site(e.span, site, *fresh_id + 1));
                let got = self.import(slot, &before, e.span, site);
                cells.push((holder, key.clone(), got));
            }
            for (path, slot) in &callee_out.rets {
                let got = self.import(slot, &before, e.span, site);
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
            let all = self.st.vars[base..]
                .iter()
                .map(|(_, v)| flatten(&v.prov))
                .collect::<Vec<_>>();
            let returned = self.cx.returns.get(key);
            let freed = self.cx.explicit.get(key);
            for (i, slot) in all.iter().enumerate() {
                if returned.is_some_and(|r| r.contains(&i))
                    && params.get(i).is_some_and(|p| p.ty.is_numeric())
                {
                    embed(&mut ret, "", &single_slot(slot.clone()));
                }
                if self.cx.track && freed.is_some_and(|f| f.contains(&i)) {
                    self.live(slot, e.span, || {
                        format!("double free: `{}` frees a buffer of `{}` that was (or may have been) freed already", callee, args[i].to_source())
                    });
                    self.kill(slot, 0, e.span, &BTreeSet::new());
                }
            }
        }
        let vals: Vec<Rc<Val>> = self
            .st
            .vars
            .split_off(base)
            .into_iter()
            .map(|(_, v)| v)
            .collect();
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
            write(
                Rc::make_mut(&mut self.st.cells).entry(o).or_insert(default),
                &key,
                &prov,
                is_exact(&key) && !self.ids.split(o).0 .1,
            );
        }
        for (i, path, prov) in exits {
            let Some((v, rel)) = args.get(i).and_then(|a| self.located(a)) else {
                continue;
            };
            let full = format!("{rel}{path}");
            write(&mut self.st.var(v).prov, &full, &prov, is_exact(&full));
            self.st.write_back(v);
        }
        (vals, ret)
    }

    pub(super) fn call(
        &mut self,
        e: &Expr,
        callee: &str,
        args: &[Expr],
        type_args: &[Type],
    ) -> Val {
        let table = self.cx.table;
        if let Some(sig) = table.sig(&self.crate_name, callee) {
            let (vals, ret) = self.user_call(e, callee, args, sig.params);
            let mut all = Val::default();
            vals.iter().for_each(|v| all.borrows(v));
            for ((p, a), val) in sig.params.iter().zip(args).zip(&vals) {
                if p.ownership == Ownership::View {
                    continue;
                }
                let carries_sos = self.contains_slice_of_slice(&p.ty);
                if carries_sos {
                    Rc::make_mut(&mut self.st.escaped).extend(all.borrow.keys().copied());
                    for edge in &val.roots {
                        let r = &edge.peer;
                        if let Some(idx) = self.st.find(r) {
                            self.st.var(idx).borrows(&all);
                            self.st.write_back(idx);
                        }
                        self.st.propagate_aliases(r, &all, None);
                    }
                }
                let Some(i) = root_var(a).and_then(|n| self.st.find(n)) else {
                    continue;
                };
                let root_name = self.st.vars[i].0.clone();
                match &p.ty {
                    _ if carries_sos => {
                        self.st.var(i).borrows(&all);
                        self.st.write_back(i);
                        self.st.propagate_aliases(&root_name, &all, None);
                    }
                    Type::Slice(_) => {}
                    t if self.contains_slice(t) => {
                        self.st.var(i).borrows(&all);
                        self.st.write_back(i);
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
                for val in &vals {
                    join_slot(&mut out.borrow, &flatten(&val.prov));
                }
            }
            if let Some(sources) = table.slice_sources(sig) {
                for source in sources {
                    let Some(val) = vals.get(source.param) else {
                        continue;
                    };
                    out.borrows(val);
                    let input = slice_path(&source.projection);
                    let output = slice_path(&source.holder);
                    let projected = self.project(&val.prov, &input, val.sweep);
                    join_slot(&mut out.borrow, &flatten(&projected));
                    let mut roots = val.project_roots(&input);
                    if matches!(val.ty, Some(Type::Array(..) | Type::NamedArray(..))) {
                        if let Some((peer, dst_prefix)) =
                            args.get(source.param).and_then(expr_alias_path)
                        {
                            roots.insert(AliasEdge {
                                peer,
                                dst_prefix,
                                src_prefix: String::new(),
                            });
                        }
                    }
                    out.roots.extend(roots.into_iter().map(|mut edge| {
                        edge.src_prefix.insert_str(0, &output);
                        edge
                    }));
                }
            } else if !self.contains_slice(sig.ret_ty) && sig.projection != Ownership::Copy {
                out.borrow = flatten(&out.prov);
            }
            if !holds_pointer(out.ty.as_ref()) {
                out.prov.clear();
            }
            return out;
        }
        self.builtin(e, callee, args, type_args)
    }

    pub(super) fn builtin(
        &mut self,
        e: &Expr,
        callee: &str,
        args: &[Expr],
        type_args: &[Type],
    ) -> Val {
        if callee == "slice.len" {
            for a in args {
                self.place(a);
            }
            return Val::of(Some(Type::I64));
        }
        if callee == "thread.spawn" {
            if let Some((ExprKind::Var(target), passed)) =
                args.split_first().map(|(f, rest)| (&f.kind, rest))
            {
                let table = self.cx.table;
                if let Some(sig) = table.sig(&self.crate_name, target) {
                    let (arg_vals, _) = self.user_call(e, target, passed, sig.params);
                    let mut origins = Slot::new();
                    for v in &arg_vals {
                        join_slot(&mut origins, &flatten(&v.prov));
                    }
                    let mut out = Val::default();
                    if !origins.is_empty() {
                        embed(&mut out.prov, ".thread", &single_slot(origins));
                    }
                    return out;
                }
            }
        }
        if callee == "thread.join" {
            let base = self.st.vars.len();
            for a in args {
                let v = self.consume(a);
                self.st.push("", v);
            }
            if let Some((_, handle)) = self.st.vars.get(base).cloned() {
                let held = flatten(&handle.prov);
                if !held.is_empty() {
                    self.live(&held, e.span, || {
                        "use-after-free: spawned thread may access storage freed before `thread.join`"
                            .to_string()
                    });
                }
            }
            self.st.vars.truncate(base);
            return Val::of(Some(Type::I64));
        }
        if matches!(callee, "mem.free" | "mem.realloc" | "slice.from_buf")
            || callee.starts_with("mem.load_")
            || callee.starts_with("mem.store_")
        {
            self.require_owner(e, args);
        }
        let stored = match callee {
            "mem.put" | "mem.store_i64" | "mem.store_u64" | "atomic.store" | "slice.set"
            | "slice.store_u8" | "slice.store_i64" => Some(2),
            _ => None,
        };
        let base = self.st.vars.len();
        for (i, a) in args.iter().enumerate() {
            let v = if stored == Some(i) {
                self.consume(a)
            } else {
                self.eval(a)
            };
            self.st.push("", v);
        }
        let allocation =
            matches!(callee, "mem.alloc" | "mem.try_alloc" | "mem.realloc").then(|| {
                let site = self.expr_site(e);
                self.fresh(e.span, site, 0)
            });
        let vals: Vec<Rc<Val>> = self
            .st
            .vars
            .split_off(base)
            .into_iter()
            .map(|(_, v)| v)
            .collect();
        let none = Rc::new(Val::default());
        let val = |i: usize| vals.get(i).unwrap_or(&none).clone();
        let first = val(0);
        if let Some(transform) = IntegerTransform::from_name(callee) {
            let mut value = Val::of(Some(transform.result(first.ty.clone())));
            let mut origins = Slot::new();
            for arg in &vals {
                join_slot(&mut origins, &arg.scalar());
                value.sweep |= arg.sweep;
                value.counted |= arg.counted;
            }
            if !origins.is_empty() {
                value.prov = single_slot(origins);
            }
            return value;
        }
        let pointers: &[usize] = match callee {
            "mem.free" | "mem.alloc" | "mem.try_alloc" | "mem.realloc" | "mem.size_of" => &[],
            "mem.move_bytes" => &[0, 2],
            "slice.from_buf" | "sync.wait" | "sync.wake_one" => &[0],
            _ if callee.starts_with("mem.") || callee.starts_with("atomic.") => &[0],
            _ => &[],
        };
        for i in pointers {
            if let Some(a) = args.get(*i) {
                self.access(&val(*i), a, e.span);
            }
        }
        if let Some(site) = allocation {
            let new = Val {
                prov: single(site),
                owner: true,
                ty: Some(Type::I64),
                ..Val::default()
            };
            if callee == "mem.realloc" {
                if let Some(a) = args.first() {
                    self.free(&first, a, e.span);
                }
                self.copy_cells(&new, &first);
            }
            return new;
        }
        match callee {
            "mem.free" => {
                if flatten(&first.prov)
                    .iter()
                    .any(|(o, mask)| *mask != 0 || self.st.released.contains(o))
                {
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
                out.borrow = flatten(&first.prov);
                out.borrows(&first);
                out
            }
            "slice.ptr" => Val {
                prov: single_slot(first.borrow.clone()),
                ty: Some(Type::I64),
                ..Val::default()
            },
            "slice.from_array" => {
                let elem = match first.ty.clone() {
                    Some(Type::Array(t, _)) | Some(Type::NamedArray(t, _)) => Some(Type::Slice(t)),
                    other => other,
                };
                let mut roots = first.roots.clone();
                if let Some((peer, dst_prefix)) = args.first().and_then(expr_alias_path) {
                    roots.insert(AliasEdge {
                        peer,
                        dst_prefix,
                        src_prefix: String::new(),
                    });
                }
                self.filtered(Val {
                    roots,
                    prov: first.prov.clone(),
                    borrow: first.borrow.clone(),
                    ty: elem,
                    ..Val::default()
                })
            }
            "slice.sub" | "slice.subslice" => {
                let mut prov = Paths::new();
                if !flatten(&first.prov).is_empty() {
                    let held = self.project(&first.prov, ANY_INDEX, first.sweep);
                    embed(&mut prov, ANY_INDEX, &held);
                }
                self.filtered(Val {
                    prov,
                    borrow: first.borrow.clone(),
                    roots: first.roots.clone(),
                    ty: first.ty.clone(),
                    ..Val::default()
                })
            }
            "slice.get" | "slice.load_i64" => {
                let (key, sweep) = args
                    .get(1)
                    .map_or((ANY_INDEX.to_string(), 0), |i| self.index(i));
                let mut prov = self.project(&first.prov, &key, first.sweep | sweep);
                Self::swept(&mut prov, sweep);
                let ty = match first.ty.clone() {
                    Some(Type::Slice(t)) => Some(*t),
                    _ => None,
                };
                self.filtered(Val {
                    prov,
                    borrow: first.borrow.clone(),
                    roots: first.project_roots(&key),
                    ty,
                    sweep,
                    ..Val::default()
                })
            }
            "slice.set" | "slice.store_u8" | "slice.store_i64" => {
                let v = val(2);
                Rc::make_mut(&mut self.st.escaped).extend(v.borrow.keys().copied());
                if let Some((i, rel)) = args.first().and_then(|a| self.located(a)) {
                    let key = args
                        .get(1)
                        .map_or(ANY_INDEX.to_string(), |i| self.index(i).0);
                    let name = self.st.vars[i].0.clone();
                    write(
                        &mut self.st.var(i).prov,
                        &format!("{rel}{key}"),
                        &v.prov,
                        false,
                    );
                    let only = Val {
                        prov: v.prov.clone(),
                        ..Val::default()
                    };
                    self.st.write_back(i);
                    let alias = format!("{rel}{ANY_INDEX}");
                    self.st.propagate_aliases(&name, &only, Some(&alias));
                }
                Val::default()
            }
            "mem.load_i64" | "mem.load_u64" | "mem.take" | "mem.copy" | "mem.place"
            | "atomic.load" => {
                let mut out = self.load(&first, args.first(), args.get(1), e.span);
                let typed = type_args
                    .first()
                    .cloned()
                    .filter(|_| !callee.contains("load"));
                out.temp = callee != "mem.place";
                out.ty = typed.or(callee.contains("load").then_some(Type::I64));
                out
            }
            "mem.put" | "mem.store_i64" | "mem.store_u64" | "atomic.store" => {
                let offset = if callee == "mem.put" {
                    Counter::Unknown
                } else {
                    val(1).counter
                };
                self.counter_write(&first, offset);
                self.store(&first, args.get(1), &val(2));
                Val::default()
            }
            "mem.move_bytes" => {
                self.counter_write(&first, Counter::Unknown);
                self.copy_cells(&first, &val(2));
                Val::default()
            }
            "atomic.fetch_add" | "atomic.cas" => {
                let mut out = self.load(&first, args.first(), args.get(1), e.span);
                out.counted = true;
                out.counter = if callee == "atomic.fetch_add" {
                    self.counter_change(&first, val(1).counter, val(2).counter, e.span)
                } else {
                    self.counter_write(&first, val(1).counter);
                    if let Some(new_val) = vals.get(3) {
                        self.store(&first, args.get(1), new_val);
                    }
                    Counter::Unknown
                };
                out.ty = Some(Type::I64);
                out
            }
            "os.env" => Val::of(Some(Type::Slice(Box::new(Type::U8)))),
            _ => {
                if self.cx.track_fresh_cells && self.st.find(callee).is_some() {
                    let mut origins = Slot::new();
                    for arg in &vals {
                        join_slot(&mut origins, &flatten(&arg.prov));
                    }
                    if !origins.is_empty() {
                        return Val {
                            prov: single_slot(origins),
                            ..Val::default()
                        };
                    }
                }
                Val::default()
            }
        }
    }

    pub(super) fn renamed(&mut self, name: &str, step: Option<i64>) {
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
            if let Some((root, rel)) = &v.writeback {
                if let Some(path) = reindexed(rel, name, step) {
                    Rc::make_mut(v).writeback = Some((*root, path));
                }
            }
            if !v.prov.is_empty() {
                shift(&mut Rc::make_mut(v).prov);
            }
        }
        if !self.st.cells.is_empty() {
            Rc::make_mut(&mut self.st.cells)
                .values_mut()
                .for_each(shift);
        }
        let freed = self
            .st
            .freed
            .iter()
            .map(|(root, paths)| {
                let mut out: BTreeMap<String, Mask> = BTreeMap::new();
                for (k, m) in paths {
                    *out.entry(reindexed(k, name, step).unwrap_or_else(|| k.clone()))
                        .or_default() |= m;
                }
                (*root, out)
            })
            .collect();
        self.st.freed = Rc::new(freed);
    }

    pub(super) fn bind(&mut self, name: &str, ownership: Ownership, declared: &Type, mut v: Val) {
        if !matches!(declared, Type::Infer | Type::I64)
            && (v.ty.is_none() || !holds_pointer(Some(declared)))
        {
            v.ty = Some(declared.clone());
        }
        self.renamed(name, None);
        let borrowed = matches!(ownership, Ownership::View | Ownership::Inout);
        v.owns = !borrowed && self.needs_drop(v.ty.as_ref());
        v.replaces = ownership != Ownership::View;
        v.temp = false;
        let v = self.filtered(v);
        self.st.push(name, v);
    }
}
