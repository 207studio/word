use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::LinExpr;

use crate::array_ssa::{flat_element, written_marker};
use crate::call::CallCx;
use crate::call_user::UserCall;
use crate::cap::fn_canonical_key;
use crate::hir_view::Callee;
use crate::quantified::cells;
use crate::state::VerifyState;
use crate::summary::{field_path, paths_overlap, place_root_var};
use crate::UnitCx;

#[derive(Debug, Default)]
pub(crate) struct ParamWrites {
    pub(crate) bits: Vec<bool>,
    pub(crate) callees: BTreeSet<String>,
}

pub(crate) type WriteTable = BTreeMap<String, ParamWrites>;

pub(crate) struct CellWriteback<'a> {
    key: String,
    before: String,
    index: LinExpr,
    param: &'a str,
}

#[derive(Debug, Clone, Copy, Default)]
struct Touch {
    payload: bool,
    written: bool,
    bare: bool,
    copied: bool,
    part: bool,
}

#[derive(Default)]
struct Scan<'s> {
    slices: Vec<(&'s str, &'s str)>,
    touched: BTreeMap<&'s str, Touch>,
    rebound: BTreeSet<&'s str>,
    callees: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Read,
    Value,
}

enum Item<'s> {
    Stmt(&'s Stmt),
    Expr(&'s Expr, Mode),
}

#[derive(Clone, PartialEq)]
enum Place {
    Path(String),
    Within(String),
    Anywhere,
}

impl Place {
    fn overlaps(&self, other: &Place) -> bool {
        let root = |path: &str| path.split('.').next().unwrap_or(path).to_string();
        match (self, other) {
            (Place::Anywhere, _) | (_, Place::Anywhere) => true,
            (Place::Path(a), Place::Path(b)) => paths_overlap(a, b),
            (Place::Within(a), Place::Within(b)) => a == b,
            (Place::Within(a), Place::Path(b)) | (Place::Path(b), Place::Within(a)) => {
                *a == root(b)
            }
        }
    }
}

fn scalar(ty: &Type) -> bool {
    ty.is_numeric() || *ty == Type::Bool
}

fn flat_array(ty: &Type) -> bool {
    matches!(ty, Type::Array(elem, _) | Type::NamedArray(elem, _) if flat_element(elem))
}

fn scalar_slice(ty: &Type) -> bool {
    matches!(ty, Type::Slice(elem) if scalar(elem))
}

impl<'s> Scan<'s> {
    fn touch(&mut self, name: &'s str) -> &mut Touch {
        self.touched.entry(name).or_default()
    }

    fn of(&self, name: &str) -> Touch {
        self.touched.get(name).copied().unwrap_or_default()
    }

    fn place(&mut self, e: &'s Expr, mode: Mode, stack: &mut Vec<Item<'s>>) {
        let mut cur = e;
        loop {
            match &cur.kind {
                ExprKind::Index(base, index) => {
                    stack.push(Item::Expr(index, Mode::Read));
                    cur = base;
                }
                ExprKind::FieldAccess(base, _) => cur = base,
                ExprKind::Var(name) => {
                    if mode == Mode::Value {
                        self.touch(name).part = true;
                    }
                    return;
                }
                _ => {
                    stack.push(Item::Expr(cur, Mode::Read));
                    return;
                }
            }
        }
    }

    fn expr(&mut self, e: &'s Expr, mode: Mode, stack: &mut Vec<Item<'s>>) {
        match &e.kind {
            ExprKind::Var(name) => {
                if mode == Mode::Value {
                    self.touch(name).copied = true;
                }
            }
            ExprKind::Index(..) | ExprKind::FieldAccess(..) => self.place(e, mode, stack),
            ExprKind::BinOp(_, l, r) => {
                stack.extend([Item::Expr(l, Mode::Read), Item::Expr(r, Mode::Read)])
            }
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) => stack.push(Item::Expr(x, Mode::Read)),
            ExprKind::ArrayRepeat(x, _) | ExprKind::ArrayRepeatConst(x, _) | ExprKind::Try(x) => {
                stack.push(Item::Expr(x, Mode::Value))
            }
            ExprKind::ArrayLit(es) => stack.extend(es.iter().map(|x| Item::Expr(x, Mode::Value))),
            ExprKind::StructLit { fields, .. } => {
                stack.extend(fields.iter().map(|(_, x)| Item::Expr(x, Mode::Value)))
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => stack.push(Item::Expr(p, Mode::Value)),
            ExprKind::MethodCall { receiver, args, .. } => {
                for x in std::iter::once(receiver.as_ref()).chain(args) {
                    self.escape(x, stack);
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                stack.push(Item::Expr(cond, Mode::Read));
                stack.extend(then_body.iter().chain(else_body).map(Item::Stmt));
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                stack.push(Item::Expr(scrutinee, Mode::Value));
                self.arms(arms, stack);
            }
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => stack.extend([lower, upper, body].map(|e| Item::Expr(e, Mode::Read))),
            ExprKind::Closure(_)
            | ExprKind::Int(_)
            | ExprKind::RefSubject(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::EnumVariant { payload: None, .. }
            | ExprKind::Call { .. }
            | ExprKind::NewResource { .. } => {}
        }
    }

    fn escape(&mut self, e: &'s Expr, stack: &mut Vec<Item<'s>>) {
        match &e.kind {
            ExprKind::Var(name) => self.touch(name).bare = true,
            _ => stack.push(Item::Expr(e, Mode::Value)),
        }
    }

    fn arms(&mut self, arms: &'s [MatchArm], stack: &mut Vec<Item<'s>>) {
        for arm in arms {
            if let Some(binding) = &arm.binding {
                if arm.inout {
                    self.rebound.insert(binding);
                } else {
                    self.touch(binding).payload = true;
                }
            }
            stack.extend(arm.body.iter().map(Item::Stmt));
        }
    }

    fn stmt(&mut self, s: &'s Stmt, stack: &mut Vec<Item<'s>>) {
        match &s.kind {
            StmtKind::Let {
                name,
                value:
                    Expr {
                        kind: ExprKind::Call { callee, args, .. },
                        ..
                    },
                ..
            } if callee == "slice.from_array"
                && matches!(args.first().map(|a| &a.kind), Some(ExprKind::Var(_))) =>
            {
                if let ExprKind::Var(root) = &args[0].kind {
                    self.slices.push((name, root));
                }
                stack.extend(args.iter().map(|arg| Item::Expr(arg, Mode::Read)));
            }
            StmtKind::GhostLet { value, .. }
            | StmtKind::Let { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => stack.push(Item::Expr(value, Mode::Value)),
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                ..
            } => {
                self.rebound.insert(name);
                stack.push(Item::Expr(scrutinee, Mode::Value));
                self.arms(arms, stack);
            }
            StmtKind::Assign { name, value } => {
                self.touch(name).written = true;
                stack.push(Item::Expr(value, Mode::Value));
            }
            StmtKind::FieldAssign { target, value, .. } => {
                self.touch(target).written = true;
                stack.push(Item::Expr(value, Mode::Value));
            }
            StmtKind::PlaceAssign { target, value } => {
                if let Some(root) = crate::summary::place_root_var(target) {
                    self.touch(root).written = true;
                }
                stack.extend([
                    Item::Expr(target, Mode::Read),
                    Item::Expr(value, Mode::Value),
                ]);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                self.touch(array).written = true;
                stack.extend([
                    Item::Expr(index, Mode::Read),
                    Item::Expr(value, Mode::Value),
                ]);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                stack.push(Item::Expr(cond, Mode::Read));
                stack.extend(then_body.iter().chain(else_body).map(Item::Stmt));
            }
            StmtKind::Match { scrutinee, arms } => {
                stack.push(Item::Expr(scrutinee, Mode::Value));
                self.arms(arms, stack);
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                stack.extend(test_prefix.iter().map(Item::Stmt));
                stack.push(Item::Expr(cond, Mode::Read));
                stack.extend(body.iter().map(Item::Stmt));
            }
            StmtKind::Continue
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn copies_aggregate(&self, ownership: Ownership, ty: &Type) -> bool {
        ownership == Ownership::Copy
            && matches!(
                ty,
                Type::Array(..)
                    | Type::NamedArray(..)
                    | Type::Struct(_)
                    | Type::Enum(_)
                    | Type::Generic { .. }
            )
            && !self.drop_info.is_move_only(ty)
    }

    pub(crate) fn isolated_copy(&self, sig: &FnDecl, p: &Param) -> bool {
        sig.ret_ownership == Ownership::Copy
            && self.copies_aggregate(p.ownership, &p.ty)
            && !self.types.contains_slice_or_tp(&sig.crate_name, &p.ty, 0)
    }

    fn writes_position(
        &self,
        table: &WriteTable,
        target: &Callee,
        sig: &FnDecl,
        at: usize,
    ) -> bool {
        if sig
            .params
            .get(at)
            .is_some_and(|p| p.ownership == Ownership::View || self.isolated_copy(sig, p))
        {
            return false;
        }
        if !matches!(target, Callee::Direct(_)) {
            return true;
        }
        table
            .get(&fn_canonical_key(sig))
            .and_then(|w| w.bits.get(at).copied())
            .unwrap_or(true)
    }

    fn scan_call<'s>(
        &self,
        f: &FnDecl,
        table: &WriteTable,
        call: &'s Expr,
        scan: &mut Scan<'s>,
        stack: &mut Vec<Item<'s>>,
    ) {
        let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &call.kind
        else {
            return;
        };
        let target = self.callee_of(f, None, callee);
        let Some(sig) = self.target_sig(f, &target, callee, type_args) else {
            let reads = matches!(callee.as_str(), "slice.len" | "seq_view" | "perm")
                || callee.starts_with("slice.load")
                || word_hir::IntrinsicKind::from_name(callee) == word_hir::IntrinsicKind::Wrapping;
            let skipped = usize::from(callee == "thread.spawn");
            for arg in args.iter().skip(skipped) {
                if reads {
                    stack.push(Item::Expr(arg, Mode::Read));
                } else {
                    scan.escape(arg, stack);
                }
            }
            return;
        };
        scan.callees.insert(fn_canonical_key(&sig));
        for (at, arg) in args.iter().enumerate() {
            let Some(param) = sig.params.get(at) else {
                scan.escape(arg, stack);
                continue;
            };
            let root = place_root_var(arg);
            if sig.ret_ownership != Ownership::Copy {
                match root {
                    Some(root) => scan.touch(root).bare = true,
                    None => stack.push(Item::Expr(arg, Mode::Value)),
                }
            } else if param.ownership == Ownership::Inout {
                if let Some(root) = root {
                    scan.touch(root).written = true;
                }
                stack.push(Item::Expr(arg, Mode::Read));
            } else if param.ownership == Ownership::View || scalar(&param.ty) {
                stack.push(Item::Expr(arg, Mode::Read));
            } else if let Some(root) = root {
                if self.writes_position(table, &target, &sig, at) {
                    scan.touch(root).written = true;
                }
                stack.push(Item::Expr(arg, Mode::Read));
            } else {
                stack.push(Item::Expr(arg, Mode::Value));
            }
        }
    }

    fn scan_body<'s>(&self, f: &FnDecl, body: &'s [Stmt], table: &WriteTable) -> Scan<'s> {
        let mut scan = Scan::default();
        let mut stack: Vec<Item<'s>> = body.iter().map(Item::Stmt).collect();
        while let Some(item) = stack.pop() {
            match item {
                Item::Stmt(s) => scan.stmt(s, &mut stack),
                Item::Expr(
                    Expr {
                        kind: ExprKind::Call { callee, args, .. },
                        ..
                    },
                    mode,
                ) if callee == "slice.from_array"
                    && (mode == Mode::Read
                        || args.first().and_then(place_root_var).is_some_and(|name| {
                            f.params
                                .iter()
                                .any(|p| p.name == name && p.ownership == Ownership::View)
                        })) =>
                {
                    stack.extend(args.iter().map(|arg| Item::Expr(arg, Mode::Read)));
                }
                Item::Expr(e, _) if matches!(e.kind, ExprKind::Call { .. }) => {
                    self.scan_call(f, table, e, &mut scan, &mut stack)
                }
                Item::Expr(e, mode) => scan.expr(e, mode, &mut stack),
            }
        }
        for (slice, root) in std::mem::take(&mut scan.slices) {
            let usage = scan.of(slice);
            if usage.written
                || usage.bare
                || usage.copied
                || usage.part
                || scan.rebound.contains(slice)
            {
                scan.touch(root).bare = true;
            }
        }
        scan
    }

    fn may_carry_slice(&self, f: &FnDecl, ty: &Type) -> bool {
        match ty {
            Type::Slice(_) | Type::TypeParam(_) | Type::Generic { .. } => true,
            Type::Struct(name) => {
                !self.structs.contains_key(name)
                    || self.types.contains_slice_or_tp(&f.crate_name, ty, 0)
            }
            Type::Enum(_) => self.types.contains_slice_or_tp(&f.crate_name, ty, 0),
            Type::Array(elem, _) | Type::NamedArray(elem, _) => self.may_carry_slice(f, elem),
            _ => false,
        }
    }

    fn has_visible_body(&self, f: &FnDecl) -> bool {
        let root = &self.cap_policy.crate_name;
        let stripped = f.body.is_empty()
            && !root.is_empty()
            && !f.crate_name.is_empty()
            && f.crate_name != *root;
        !f.is_extern_c && !stripped && !self.open_dispatch(f)
    }

    pub(crate) fn compute_param_writes(&self) -> WriteTable {
        let units: Vec<&FnDecl> = self
            .program
            .functions
            .iter()
            .chain(self.items.units.iter().map(|u| &u.function))
            .filter(|f| self.has_visible_body(f))
            .collect();
        let mut table = WriteTable::new();
        for f in &units {
            let bits = f
                .params
                .iter()
                .map(|p| p.ownership == Ownership::Inout)
                .collect();
            table.insert(
                fn_canonical_key(f),
                ParamWrites {
                    bits,
                    callees: BTreeSet::new(),
                },
            );
        }
        let mut first = true;
        loop {
            let mut changed = false;
            for f in &units {
                let borrowable = f
                    .params
                    .iter()
                    .any(|p| !scalar(&p.ty) && p.ownership != Ownership::View);
                if !first && !borrowable {
                    continue;
                }
                let scan = self.scan_body(f, &f.body, &table);
                let Some(entry) = table.get_mut(&fn_canonical_key(f)) else {
                    continue;
                };
                for (bit, p) in entry.bits.iter_mut().zip(&f.params) {
                    if *bit
                        || p.ownership == Ownership::View
                        || scalar(&p.ty)
                        || self.isolated_copy(f, p)
                    {
                        continue;
                    }
                    let t = scan.of(&p.name);
                    if t.written
                        || t.bare
                        || (!flat_array(&p.ty) && (t.copied || (t.part && !scalar_slice(&p.ty))))
                    {
                        *bit = true;
                        changed = true;
                    }
                }
                entry.callees = scan.callees;
            }
            first = false;
            if !changed {
                break;
            }
        }
        table
    }

    pub(crate) fn array_escapes(&mut self, f: &FnDecl, body: &[Stmt]) -> BTreeSet<String> {
        let table = &self.param_writes;
        let scan = self.scan_body(f, body, table);
        let mut out: BTreeSet<String> = scan
            .touched
            .iter()
            .filter(|(_, t)| t.bare || t.payload && t.written)
            .map(|(name, _)| name.to_string())
            .chain(scan.rebound.iter().map(|name| name.to_string()))
            .collect();
        let aliasing: Vec<&str> = f
            .params
            .iter()
            .filter(|q| q.ownership != Ownership::View && self.may_carry_slice(f, &q.ty))
            .filter(|q| {
                let t = scan.of(&q.name);
                t.written || t.bare || t.copied || (t.part && !scalar_slice(&q.ty))
            })
            .map(|q| q.name.as_str())
            .collect();
        for p in &f.params {
            if !self.isolated_copy(f, p) && aliasing.iter().any(|q| *q != p.name) {
                out.insert(p.name.clone());
            }
        }
        out
    }

    pub(crate) fn mark_written_arrays(
        &self,
        target: &Callee,
        sig: &FnDecl,
        args: &[Expr],
        out: &mut BTreeSet<String>,
    ) {
        let table = &self.param_writes;
        for (at, (param, arg)) in sig.params.iter().zip(args).enumerate() {
            let aggregate = !scalar(&param.ty);
            let writes = param.ownership == Ownership::Inout
                || (aggregate && self.writes_position(table, target, sig, at));
            if let Some(root) = place_root_var(arg).filter(|_| writes) {
                out.insert(written_marker(root));
            }
        }
    }

    fn bind_argument_cells(
        &self,
        st: &VerifyState,
        param: &Param,
        arg: &Expr,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let Some(path) = field_path(arg) else {
            return;
        };
        let prefix = format!("{path}.");
        for (key, version) in &st.ssa_map {
            if let Some(suffix) = key
                .strip_prefix(&prefix)
                .filter(|_| key.ends_with(".$cells"))
            {
                subst.insert(format!("{}.{suffix}", param.name), LinExpr::var(version));
            }
        }
    }

    pub(crate) fn pass_array_args(
        &self,
        call: &UserCall<'_>,
        st: &VerifyState,
        subst: &mut HashMap<String, LinExpr>,
    ) {
        let CallCx {
            f, args, arg_infos, ..
        } = *call.cx;
        for (at, ((param, arg), info)) in
            call.sig.params.iter().zip(args).zip(arg_infos).enumerate()
        {
            if scalar(&param.ty) {
                continue;
            }
            if self.copies_aggregate(param.ownership, &param.ty) {
                if let Some(root) = place_root_var(arg) {
                    let mut later = BTreeSet::new();
                    for value in &args[at + 1..] {
                        self.collect_expr_mutated_structs(f, value, None, &mut later);
                    }
                    if later.iter().any(|key| paths_overlap(root, key)) {
                        continue;
                    }
                }
            }
            self.bind_argument_cells(st, param, arg, subst);
            if matches!(param.ty, Type::Slice(_)) {
                if let Some(id) = info.struct_field_ssas.get("$cells") {
                    subst.insert(cells(&param.name), LinExpr::var(id));
                }
            }
            if matches!(&param.ty,Type::Slice(t) if **t==Type::U8) {
                if let Some(id) = self.byte_cells(arg) {
                    subst.insert(cells(&param.name), LinExpr::var(id));
                }
            }
            if matches!(
                arg.kind,
                ExprKind::ArrayLit(_) | ExprKind::ArrayRepeat(..) | ExprKind::ArrayRepeatConst(..)
            ) {
                if let Some(id) = self.literal_cells(info) {
                    subst.insert(cells(&param.name), LinExpr::var(id));
                }
            }
        }
    }

    pub(crate) fn may_write_argument(&self, call: &UserCall<'_>, at: usize, p: &Param) -> bool {
        p.ownership == Ownership::Inout
            || (!scalar(&p.ty)
                && self.writes_position(&self.param_writes, call.cx.target, call.sig, at))
    }

    pub(crate) fn cell_writeback<'call>(
        &self,
        call: &UserCall<'call>,
        st: &VerifyState,
    ) -> Option<CellWriteback<'call>> {
        if call.sig.ret_ownership != Ownership::Copy || call.sig.effects.iter().any(|e| e == "mem")
        {
            return None;
        }
        let mut writes = call
            .sig
            .params
            .iter()
            .enumerate()
            .filter(|(i, p)| self.may_write_argument(call, *i, p));
        let (at, p) = writes.next()?;
        if writes.next().is_some() || p.ownership != Ownership::Inout || !flat_element(&p.ty) {
            return None;
        }
        let ExprKind::Index(base, _) = &call.cx.args.get(at)?.kind else {
            return None;
        };
        let path = field_path(base)?;
        let index = call.cx.arg_infos.get(at)?.index_value.clone()?;
        Some(CellWriteback {
            key: cells(&path),
            before: self.array_snapshot(st, &path)?,
            index,
            param: &p.name,
        })
    }

    pub(crate) fn havoc_written_arrays(
        &self,
        call: &UserCall<'_>,
        st: &mut VerifyState,
        subst: &mut HashMap<String, LinExpr>,
        cell: Option<CellWriteback<'_>>,
    ) {
        let CallCx { args, f, .. } = *call.cx;
        let writes = |at, p: &Param| self.may_write_argument(call, at, p);
        let independent = |at: usize, p: &Param| {
            if !scalar(&p.ty) || !call.sig.effects.is_empty() {
                return false;
            }
            let Some(ExprKind::Var(name)) = args.get(at).map(|a| &a.kind) else {
                return false;
            };
            st.var_ownership.get(name) == Some(&Ownership::Copy)
                || f.params
                    .iter()
                    .any(|arg| arg.name == *name && arg.ownership == Ownership::Inout)
        };
        let readonly = matches!(call.cx.target, Callee::Direct(_))
            && self.has_visible_body(call.sig)
            && call.sig.effects.iter().all(|e| e == "mem")
            && call.sig.params.iter().all(|p| {
                p.ownership == Ownership::View || (p.ownership == Ownership::Copy && scalar(&p.ty))
            })
            && self
                .view
                .program
                .summaries
                .by_key
                .get(call.callee_key)
                .is_some_and(|s| {
                    s.transitive_effects.iter().all(|e| e == "mem")
                        && s.mutates_params.is_empty()
                        && s.frees_params.is_empty()
                        && s.memory.indirect_writes.is_empty()
                });
        let may_write_cells = !readonly && call.sig.effects.iter().any(|e| e == "mem")
            || call
                .sig
                .params
                .iter()
                .enumerate()
                .any(|(at, p)| writes(at, p) && !independent(at, p));
        if !may_write_cells {
            return;
        }
        self.invalidate_cells(st);
        for (at, (param, arg)) in call.sig.params.iter().zip(args).enumerate() {
            if let Some(root) = place_root_var(arg).filter(|_| writes(at, param)) {
                self.havoc_aliases(st, root);
                self.havoc_array(st, root);
            }
        }
        if let Some(cell) = cell {
            if let Some(value) = subst.get(cell.param) {
                let next = self.store(&cell.before, cell.index, value.clone());
                st.bind_ssa(cell.key, next);
            }
        }
        for (param, arg) in call.sig.params.iter().zip(args) {
            if scalar(&param.ty) || self.copies_aggregate(param.ownership, &param.ty) {
                continue;
            }
            let prefix = format!("{}.", param.name);
            subst.retain(|key, _| !(key.starts_with(&prefix) && key.ends_with(".$cells")));
            self.bind_argument_cells(st, param, arg, subst);
        }
    }

    fn argument_place(&self, f: &FnDecl, st: &VerifyState, arg: &Expr) -> Option<Place> {
        if let Some(path) = field_path(arg) {
            return Some(Place::Path(path));
        }
        match &arg.kind {
            ExprKind::Index(..) | ExprKind::FieldAccess(..) => Some(match place_root_var(arg) {
                Some(root) if !matches!(st.var_types.get(root), Some(Type::Slice(_))) => {
                    Place::Within(root.to_string())
                }
                _ => Place::Anywhere,
            }),
            ExprKind::Call { .. } => self
                .resolve_call_sig(f, arg)
                .filter(|sig| sig.ret_ownership != Ownership::Copy)
                .map(|_| Place::Anywhere),
            _ => None,
        }
    }

    pub(crate) fn check_array_aliases(&mut self, call: &UserCall<'_>, st: &VerifyState) {
        let CallCx {
            f,
            expr,
            callee,
            args,
            arg_infos,
            target,
            ..
        } = *call.cx;
        let table = &self.param_writes;
        let sites: Vec<(usize, Place, bool, bool)> = call
            .sig
            .params
            .iter()
            .zip(args)
            .enumerate()
            .filter(|(_, (param, _))| !scalar(&param.ty) && !self.isolated_copy(call.sig, param))
            .filter_map(|(at, (_, arg))| {
                let place = self.argument_place(f, st, arg)?;
                let flat = arg_infos
                    .get(at)
                    .and_then(|i| i.ty.as_ref())
                    .is_some_and(flat_array);
                Some((
                    at,
                    place,
                    flat,
                    self.writes_position(table, target, call.sig, at),
                ))
            })
            .collect();
        for (n, (first, a, a_flat, a_writes)) in sites.iter().enumerate() {
            for (second, b, b_flat, b_writes) in sites.iter().skip(n + 1) {
                if !(*a_flat || *b_flat) || !(*a_writes || *b_writes) || !a.overlaps(b) {
                    continue;
                }
                let reported = self.diagnostics.iter().any(|d| {
                    d.code == "E_ALIAS_CONFLICT"
                        && d.function == f.name
                        && d.span.line == expr.span.line
                });
                if reported {
                    continue;
                }
                self.emit_fn_diag(
                    f,
                    "E_ALIAS_CONFLICT",
                    &args[*second].span,
                    format!(
                        "array alias conflict: `{}` and `{}` share storage passed to `{}`, which writes through it",
                        args[*first].to_source(),
                        args[*second].to_source(),
                        callee
                    ),
                    Some(format!("no writable aliasing of {}", args[*first].to_source())),
                    "copy the array into a separate variable with `let` before the call".to_string(),
                );
            }
        }
    }
}
