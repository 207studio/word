use crate::array_ssa::{is_element, ArrayState, Element};
use crate::confirm::{Range, Term, TermTable};
use crate::facts::{Facts, Meaning};
use crate::float_order::FloatValue;
use crate::shared::Shared;
use crate::MAX_SLICE_LEN;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::{BinOp, Ownership, Type};
use word_smt::{Formula, LinExpr};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstVal {
    Int(i128),
    Bool(bool),
    Float(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstEvalMark {
    Visiting,
    Done,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResourceStatus {
    Live(String),
    Consumed(usize),
}

impl ResourceStatus {
    /// Line-agnostic linear state comparison (DX #3): two `Consumed(_)` states match
    /// regardless of which source line consumed the resource in each branch.
    pub(crate) fn same_state(&self, other: &Self) -> bool {
        match (self, other) {
            (ResourceStatus::Live(a), ResourceStatus::Live(b)) => a == b,
            (ResourceStatus::Consumed(_), ResourceStatus::Consumed(_)) => true,
            _ => false,
        }
    }
}

pub(crate) use word_verify_logic::prove::single_var;

#[derive(Debug, Clone, Default)]
pub(crate) struct ExprInfo {
    pub(crate) hir_id: Option<word_hir::HirExprId>,
    pub(crate) hir_ty: Option<word_hir::HirTy>,
    pub(crate) lin: Option<LinExpr>,
    pub(crate) projection: Option<Rc<crate::content::Slot>>,
    pub(crate) index_value: Option<LinExpr>,
    pub(crate) alloc_bytes: Option<LinExpr>,
    pub(crate) ty: Option<Type>,
    pub(crate) slice_len: Option<LinExpr>,
    pub(crate) is_view: bool,
    /// Relative field paths within a returned/evaluated struct that hold a read-only `view` slice.
    pub(crate) ro_struct_fields: BTreeSet<String>,
    /// Relative field paths within a returned struct expression (e.g. from a call) -> fresh SSA var.
    pub(crate) struct_field_ssas: BTreeMap<String, String>,
    pub(crate) buffer_fields: BTreeMap<String, String>,
    /// Backing `mem.alloc` buffer variable(s) from which this slice expression was derived.
    pub(crate) buf_origins: BTreeSet<String>,
    /// True if this slice expression derives from a buffer that has already been freed (or may be freed).
    pub(crate) is_freed_slice: bool,
    /// True if this slice/enum expression derives from a local stack array (`slice.from_array`).
    pub(crate) is_stack_slice: bool,
    /// Relative field paths within a struct expression holding a stack-backed slice.
    pub(crate) stack_struct_fields: BTreeSet<String>,
    pub(crate) elements: Option<Rc<Vec<Element>>>,
    pub(crate) float_value: Option<FloatValue>,
}

impl ExprInfo {
    pub(crate) fn none() -> Self {
        Self::default()
    }

    pub(crate) fn with_lin(lin: LinExpr, ty: Type) -> Self {
        Self {
            lin: Some(lin),
            ..Self::with_ty(ty)
        }
    }

    pub(crate) fn with_ty(ty: Type) -> Self {
        Self {
            ty: Some(ty),
            ..Self::default()
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct OpTerm {
    pub(crate) op: BinOp,
    pub(crate) ty: Type,
    pub(crate) operands: Vec<LinExpr>,
    pub(crate) value: LinExpr,
}

#[derive(Debug, Clone)]
pub(crate) struct KeySource {
    pub(crate) guard: Formula,
    pub(crate) token: LinExpr,
    pub(crate) array: String,
    pub(crate) length: LinExpr,
}

#[derive(Debug, Clone)]
pub(crate) struct PayloadRecord {
    pub(crate) ty: Type,
    pub(crate) fields: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
struct AppendRun {
    statement: u32,
    receiver: String,
    from: usize,
    extent: String,
    entry: Shared<HashSet<String>>,
    counter: usize,
}

pub(crate) struct AppendInput<'a> {
    statement: u32,
    receiver: &'a str,
    consumed: &'a str,
    format: Option<(&'a str, &'a str)>,
    entry: HashSet<String>,
    temporaries: HashSet<String>,
    start: usize,
}

#[derive(Default)]
struct DifferenceBounds<'a> {
    bounds: BTreeMap<(Option<&'a str>, Option<&'a str>), i128>,
}

impl<'a> DifferenceBounds<'a> {
    fn constrain(&mut self, x: Option<&'a str>, y: Option<&'a str>, c: i128) -> Option<()> {
        if x == y {
            return (c <= 0).then_some(());
        }
        let bound = self.bounds.entry((x, y)).or_insert(c);
        *bound = (*bound).max(c);
        Some(())
    }

    fn insert(&mut self, fact: &'a Formula) -> Option<()> {
        match fact {
            Formula::True => Some(()),
            Formula::And(parts) => parts.iter().try_for_each(|part| self.insert(part)),
            Formula::Le(lin) => {
                let (mut x, mut y) = (None, None);
                for (name, coeff) in &lin.coeffs {
                    match coeff {
                        1 if x.is_none() => x = Some(name.as_str()),
                        -1 if y.is_none() => y = Some(name.as_str()),
                        _ => return None,
                    }
                }
                self.constrain(x, y, lin.constant)
            }
            _ => None,
        }
    }

    fn eliminate(&mut self, name: &str) -> Option<()> {
        let mut lower = Vec::new();
        let mut upper = Vec::new();
        self.bounds.retain(|&(x, y), &mut c| {
            if x == Some(name) {
                upper.push((y, c));
            } else if y == Some(name) {
                lower.push((x, c));
            } else {
                return true;
            }
            false
        });
        for (x, a) in lower {
            for &(y, b) in &upper {
                self.constrain(x, y, a.checked_add(b)?)?;
            }
        }
        Some(())
    }
}

impl AppendInput<'_> {
    fn format_local(&self, st: &VerifyState, run: &AppendRun, var: &str) -> bool {
        let Some((buffer, constructor)) = self.format else {
            return false;
        };
        let Some((path, serial)) = var.split_once('#') else {
            return false;
        };
        let root = path.split('.').next().unwrap_or(path);
        (root == buffer || root == "cond" || root.strip_prefix("ret_") == Some(constructor))
            && !st.var_types.contains_key(root)
            && serial
                .split('.')
                .next()
                .and_then(|n| n.parse::<usize>().ok())
                .is_some_and(|n| n > run.counter && n <= st.ssa_counter)
    }

    fn retained_facts(
        &self,
        st: &VerifyState,
        run: &AppendRun,
        live: &HashSet<&str>,
        extent: (&str, i128),
    ) -> Option<(Vec<Formula>, Vec<Formula>)> {
        let mut diffs = DifferenceBounds::default();
        for fact in st.path_conds.iter().skip(run.from) {
            diffs.insert(fact)?;
        }
        let (id, n) = extent;
        diffs.constrain(Some(id), None, n.checked_neg()?)?;
        diffs.constrain(None, Some(id), n)?;
        let retained = |name: &str| live.contains(name) || run.entry.contains(name);
        let dead: BTreeSet<_> = diffs
            .bounds
            .keys()
            .flat_map(|&(x, y)| [x, y])
            .flatten()
            .filter(|name| {
                !retained(name)
                    && (self.entry.contains(*name)
                        || self.temporaries.contains(*name)
                        || self.format_local(st, run, name))
            })
            .collect();
        let size = diffs.bounds.len();
        for name in dead {
            diffs.eliminate(name)?;
            if diffs.bounds.len() > size {
                return None;
            }
        }
        let mut saved = Vec::new();
        let mut current = Vec::new();
        while let Some(((x, y), c)) = diffs.bounds.pop_last() {
            let mut lin = LinExpr::constant(c);
            if let Some(v) = x {
                lin.coeffs.insert(v.into(), 1);
            }
            if let Some(v) = y {
                lin.coeffs.insert(v.into(), -1);
            }
            let fact = if diffs.bounds.get(&(y, x)) == Some(&c.checked_neg()?) {
                diffs.bounds.remove(&(y, x));
                Formula::eq(lin, LinExpr::constant(0))
            } else {
                Formula::Le(lin)
            };
            if [x, y].into_iter().flatten().any(retained) {
                current.push(fact);
            } else {
                saved.push(fact);
            }
        }
        Some((saved, current))
    }
}

#[derive(Debug, Clone)]
pub(crate) struct VerifyState {
    pub(crate) crate_name: String,
    pub(crate) floats: Shared<BTreeMap<String, FloatValue>>,
    /// SSA names holding a `bool` (0 or 1).
    pub(crate) bool_ssas: Shared<BTreeSet<String>>,
    /// What a `bool` SSA means: (holds when it is true, holds when it is false).
    pub(crate) bool_defs: Shared<BTreeMap<String, Meaning>>,
    pub(crate) ssa_map: Shared<HashMap<String, String>>,
    pub(crate) derived_paths: bool,
    pub(crate) var_types: Shared<HashMap<String, Type>>,
    pub(crate) var_ownership: Shared<HashMap<String, Ownership>>,
    /// Tracks keys in `ssa_map` that represent `Slice<T>` lengths (`*.len`) so merges/havocs
    /// preserve `0 <= len <= MAX_SLICE_LEN`.
    pub(crate) slice_len_keys: Shared<HashSet<String>>,
    /// Tracks struct field paths (e.g. `pkt.data`) initialized/assigned from a read-only `view` slice
    /// so storing a `view Slice<T>` in a struct cannot launder mutability.
    pub(crate) view_fields: Shared<HashSet<String>>,
    /// Tracks enum variables carrying a read-only (`view`/`.rodata`) slice payload (directly or
    /// via a struct/nested enum/function return) to prevent mutability laundering via `match`.
    pub(crate) ro_enum_vars: Shared<HashSet<String>>,
    pub(crate) buf_caps: Shared<HashMap<String, LinExpr>>,
    /// Maps slice variables / field paths to the backing buffer variable(s) they derive from.
    pub(crate) slice_buf_origin: Shared<BTreeMap<String, BTreeSet<String>>>,
    pub(crate) arrays: Shared<BTreeMap<String, ArrayState>>,
    pub(crate) content: Shared<BTreeMap<String, String>>,
    pub(crate) observed_fields: Shared<BTreeSet<(String, String, String)>>,
    pub(crate) observations: Shared<BTreeMap<(word_hir::DefId, String), String>>,
    pub(crate) sequences: Shared<BTreeMap<String, (String, LinExpr)>>,
    pub(crate) key_sources: Shared<BTreeMap<Type, BTreeMap<String, KeySource>>>,
    pub(crate) payload_records: Shared<BTreeMap<String, PayloadRecord>>,
    pub(crate) array_escapes: Option<Rc<BTreeSet<String>>>,
    pub(crate) element_joins: usize,
    /// Buffer variables that have been freed (or possibly freed along a branch/loop).
    pub(crate) freed_bufs: Shared<BTreeSet<String>>,
    /// Slice variables / field paths invalidated because a backing buffer was freed.
    pub(crate) freed_slices: Shared<BTreeSet<String>>,
    /// Slice/enum variables & struct field paths backed by a local stack array (`slice.from_array`).
    pub(crate) stack_slices: Shared<BTreeSet<String>>,
    pub(crate) array_slice_aliases: Shared<BTreeMap<String, BTreeSet<String>>>,
    /// Entry termination measure `dec` for the current function (for recursive call verification).
    pub(crate) fn_dec_entry: Option<LinExpr>,
    pub(crate) argc_ssa: Option<String>,
    pub(crate) linear_state: Shared<HashMap<String, (String, Ownership, ResourceStatus)>>,
    pub(crate) path_conds: Facts,
    append_run: Option<AppendRun>,
    pub(crate) join_bounds: Shared<BTreeMap<String, (i128, i128)>>,
    pub(crate) join_run: Option<(Vec<u32>, usize)>,
    pub(crate) terms: TermTable,
    pub(crate) ranges: Shared<Vec<Range>>,
    pub(crate) persistent: Shared<BTreeMap<String, crate::ranges::FrozenRange>>,
    pub(crate) result_range: Option<Rc<crate::ranges::FrozenRange>>,
    pub(crate) witness_guards: Shared<Vec<Formula>>,
    pub(crate) loop_entries: Shared<BTreeMap<String, String>>,
    pub(crate) nonneg: Shared<BTreeSet<String>>,
    pub(crate) mul_terms: Shared<Vec<(LinExpr, LinExpr, String)>>,
    pub(crate) op_terms: Shared<Vec<OpTerm>>,
    pub(crate) break_states: Vec<Rc<BreakExitState>>,
    pub(crate) active_loop_invs: Shared<Vec<crate::loop_plan::Frame>>,
    pub(crate) locals: Shared<HashMap<String, word_hir::LocalId>>,
    pub(crate) ssa_counter: usize,
    pub(crate) proven_obligations: usize,
    pub(crate) eliminated_bounds_checks: usize,
    pub(crate) eliminated_div_checks: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct BreakExitState {
    pub(crate) continuing: bool,
    pub(crate) linear_state: Shared<HashMap<String, (String, Ownership, ResourceStatus)>>,
    pub(crate) view_vars: BTreeSet<String>,
    pub(crate) view_fields: BTreeSet<String>,
    pub(crate) ro_enum_vars: BTreeSet<String>,
    pub(crate) freed_bufs: Shared<BTreeSet<String>>,
    pub(crate) freed_slices: Shared<BTreeSet<String>>,
    pub(crate) stack_slices: Shared<BTreeSet<String>>,
    pub(crate) slice_buf_origin: Shared<BTreeMap<String, BTreeSet<String>>>,
    pub(crate) array_slice_aliases: Shared<BTreeMap<String, BTreeSet<String>>>,
}

impl VerifyState {
    pub(crate) fn isolated(&self) -> Self {
        let path_conds = self.path_conds.isolated();
        Self {
            terms: Rc::clone(&path_conds.terms),
            path_conds,
            ..self.clone()
        }
    }

    pub(crate) fn new() -> Self {
        let path_conds = Facts::default();
        Self {
            crate_name: String::new(),
            floats: Shared::default(),
            bool_ssas: Shared::default(),
            bool_defs: Shared::default(),
            ssa_map: Shared::default(),
            derived_paths: false,
            var_types: Shared::default(),
            var_ownership: Shared::default(),
            slice_len_keys: Shared::default(),
            view_fields: Shared::default(),
            ro_enum_vars: Shared::default(),
            buf_caps: Shared::default(),
            slice_buf_origin: Shared::default(),
            arrays: Shared::default(),
            content: Shared::default(),
            observed_fields: Shared::default(),
            observations: Shared::default(),
            sequences: Shared::default(),
            key_sources: Shared::default(),
            payload_records: Shared::default(),
            array_escapes: None,
            element_joins: 0,
            freed_bufs: Shared::default(),
            freed_slices: Shared::default(),
            stack_slices: Shared::default(),
            array_slice_aliases: Shared::default(),
            fn_dec_entry: None,
            argc_ssa: None,
            linear_state: Shared::default(),
            terms: Rc::clone(&path_conds.terms),
            path_conds,
            append_run: None,
            join_bounds: Shared::default(),
            join_run: None,
            ranges: Shared::default(),
            persistent: Shared::default(),
            result_range: None,
            witness_guards: Shared::default(),
            loop_entries: Shared::default(),
            nonneg: Shared::default(),
            mul_terms: Shared::default(),
            op_terms: Shared::default(),
            break_states: Vec::new(),
            active_loop_invs: Shared::default(),
            locals: Shared::default(),
            ssa_counter: 0,
            proven_obligations: 0,
            eliminated_bounds_checks: 0,
            eliminated_div_checks: 0,
        }
    }

    pub(crate) fn assume_guard(&mut self, guard: Formula) {
        self.witness_guards.push(guard.clone());
        self.path_conds.push(guard);
    }

    pub(crate) fn scope_index_read(
        &mut self,
        args: &[word_ast::Expr],
        values: &[Option<LinExpr>],
    ) -> Option<Facts> {
        let ([base, _], [_, Some(index)]) = (args, values) else {
            return None;
        };
        if self.sequences.is_empty()
            || self.path_conds.len() <= word_smt::SolverConfig::default().coi_dead_branch_limit
        {
            return None;
        }
        let root = crate::summary::field_path(base)?;
        let prefix = format!("{root}.");
        let mut inputs = vec![Formula::Le(index.clone())];
        let mut sequence = false;
        for (path, ssa) in self.ssa_map.iter() {
            if path == &root || path.starts_with(&prefix) {
                sequence |= self.sequences.contains_key(ssa);
                inputs.push(Formula::Le(LinExpr::var(ssa)));
            }
        }
        if !sequence {
            return None;
        }
        let cone = self
            .path_conds
            .cone(&Formula::And(inputs), &Default::default());
        if !cone.omitted {
            return None;
        }
        let mut local = Facts::default();
        local.terms = Rc::clone(&self.terms);
        local.extend(cone.facts);
        Some(std::mem::replace(&mut self.path_conds, local))
    }

    pub(crate) fn pin_sequence_extents(&mut self, start: usize) {
        for fact in self.path_conds.iter().skip(start) {
            let Formula::And(parts) = fact else { continue };
            let [Formula::Le(diff), Formula::Le(reverse)] = parts.as_slice() else {
                continue;
            };
            if diff.coeffs.len() > 2 || diff.checked_scale(-1).as_ref() != Some(reverse) {
                continue;
            }
            let Some((id, _)) = diff.coeffs.iter().find(|(_, c)| **c == 1) else {
                continue;
            };
            let Some((_, extent)) = self.sequences.get(id) else {
                continue;
            };
            if single_var(extent) != Some(id.as_str()) {
                continue;
            }
            let Some(rhs) = extent.checked_sub(diff) else {
                continue;
            };
            let value = rhs.as_const().or_else(|| {
                if rhs.coeffs.keys().any(|v| self.sequences.contains_key(v)) {
                    return None;
                }
                crate::numeric::fixed_int(self, &rhs)
            });
            if let Some(n) = value {
                if let Some((_, length)) = self.sequences.get_mut(id) {
                    *length = LinExpr::constant(n);
                }
                self.join_bounds.insert(id.clone(), (n, n));
            }
        }
    }

    pub(crate) fn append_input<'a>(
        &self,
        statement: u32,
        receiver: &'a str,
        consumed: &'a str,
        format: Option<(&'a str, &'a str)>,
    ) -> AppendInput<'a> {
        let mut input = AppendInput {
            statement,
            receiver,
            consumed,
            format,
            entry: HashSet::new(),
            temporaries: HashSet::new(),
            start: self.path_conds.len(),
        };
        for (path, id) in &self.ssa_map {
            let root = path.split('.').next().unwrap_or(path);
            if root == receiver && !self.arrays.contains_key(root) && !is_element(path) {
                input.entry.insert(id.clone());
            } else if root == consumed && !self.arrays.contains_key(root) && !is_element(path) {
                input.temporaries.insert(id.clone());
            }
        }
        input
    }

    pub(crate) fn compact_append(&mut self, mut input: AppendInput<'_>) {
        let AppendInput {
            statement,
            receiver,
            consumed,
            start,
            ..
        } = input;
        let belongs = |path: &str, root: &str| {
            path.strip_prefix(root)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        let mut live = HashSet::new();
        let previous = self.append_run.take();
        let mut pinned = None;
        for (path, id) in self.ssa_map.iter() {
            if belongs(path, consumed) && !self.arrays.contains_key(consumed) && !is_element(path) {
                input.temporaries.insert(id.clone());
                continue;
            }
            live.insert(id.as_str());
            if belongs(path, receiver) {
                if let Some((array, n)) = self.sequences.get(id) {
                    if self.content.get(&format!("$append:{array}")) == Some(id) {
                        let Some(n) = n.as_const() else { return };
                        if pinned.is_some() || self.join_bounds.get(id) != Some(&(n, n)) {
                            return;
                        }
                        pinned = Some((id.clone(), n));
                    }
                }
            }
        }
        let Some((id, n)) = pinned else { return };
        let mut from = start;
        let mut entry = None;
        if let Some(run) = previous.filter(|run| {
            run.statement.checked_add(2) == Some(statement)
                && run.receiver == receiver
                && run.from <= start
                && !live.contains(run.extent.as_str())
        }) {
            if let Some((saved, current)) = input.retained_facts(self, &run, &live, (&id, n)) {
                entry = Some(run.entry);
                self.path_conds.truncate(run.from);
                self.path_conds.extend(saved);
                from = self.path_conds.len();
                self.path_conds.extend(current);
                self.join_bounds.remove(&run.extent);
                self.sequences.remove(&run.extent);
            }
        }
        self.append_run = Some(AppendRun {
            statement,
            receiver: receiver.into(),
            entry: entry.unwrap_or_else(|| input.entry.into()),
            counter: self.ssa_counter,
            from,
            extent: id,
        });
        self.ssa_map.retain(|path, _| !belongs(path, consumed));
        self.var_types.remove(consumed);
        self.var_ownership.remove(consumed);
        self.locals.remove(consumed);
    }

    pub(crate) fn proved_by_join_bounds(&self, goal: &Formula) -> bool {
        match goal {
            Formula::And(parts) => parts.iter().all(|part| self.proved_by_join_bounds(part)),
            Formula::Le(lin) => lin
                .coeffs
                .iter()
                .try_fold(lin.constant, |sum, (name, coefficient)| {
                    let &(lo, hi) = self.join_bounds.get(name)?;
                    let endpoint = if *coefficient < 0 { lo } else { hi };
                    sum.checked_add(coefficient.checked_mul(endpoint)?)
                })
                .is_some_and(|upper| upper <= 0),
            _ => false,
        }
    }

    pub(crate) fn assume_bool_range(&mut self, var: &str) {
        self.bool_ssas.insert(var.to_string());
        self.path_conds
            .push(Formula::ge(LinExpr::var(var), LinExpr::constant(0)));
        self.path_conds
            .push(Formula::le(LinExpr::var(var), LinExpr::constant(1)));
    }

    /// Records `ssa == value`, carrying over what a boolean `value` means.
    pub(crate) fn bind_value(&mut self, ssa: &str, value: &LinExpr) {
        if let Some(meaning) = single_var(value)
            .and_then(|v| self.bool_defs.get(v))
            .cloned()
        {
            self.bool_defs.insert(ssa.to_string(), meaning);
        }
        self.equate(ssa, value.clone());
    }

    pub(crate) fn equate(&mut self, ssa: &str, value: LinExpr) {
        self.copy_float(ssa, &value);
        self.define(ssa, Term::Linear(value.clone()));
        self.path_conds.push(Formula::eq(LinExpr::var(ssa), value));
    }

    pub(crate) fn define(&self, ssa: &str, term: Term) {
        self.terms.borrow_mut().define(ssa, term);
    }

    pub(crate) fn fresh_input(&mut self, base: &str) -> String {
        let name = self.fresh(base);
        self.define(&name, Term::Input);
        name
    }

    pub(crate) fn bool_meaning(&self, value: &LinExpr) -> (Formula, Formula) {
        if let Some(c) = value.as_const() {
            return if c == 0 {
                (Formula::False, Formula::True)
            } else {
                (Formula::True, Formula::False)
            };
        }
        if let Some(meaning) = single_var(value).and_then(|v| self.bool_defs.get(v)) {
            return (**meaning).clone();
        }
        (
            Formula::eq(value.clone(), LinExpr::constant(1)),
            Formula::eq(value.clone(), LinExpr::constant(0)),
        )
    }

    pub(crate) fn fresh(&mut self, base: &str) -> String {
        self.ssa_counter += 1;
        let name = format!("{}#{}", base, self.ssa_counter);
        self.terms.borrow_mut().issue(&name);
        name
    }

    pub(crate) fn current_ssa(&self, var: &str) -> String {
        if let Some(ssa) = self.ssa_map.get(var) {
            return ssa.clone();
        }
        if self.derived_paths {
            for (at, _) in var.rmatch_indices('.') {
                let (parent, rest) = var.split_at(at);
                if let Some(ssa) = self.ssa_map.get(parent).filter(|ssa| *ssa != parent) {
                    return format!("{}{}", ssa, rest);
                }
            }
        }
        var.to_string()
    }

    pub(crate) fn bind_ssa(&mut self, key: String, ssa: String) {
        if self.derived_paths {
            let below = format!("{}.", key);
            self.ssa_map
                .retain(|k, _| !k.starts_with(&below) || is_element(k));
        }
        self.ssa_map.insert(key, ssa);
    }

    pub(crate) fn scoped_for_contract(&self, allowed_roots: &HashSet<String>) -> VerifyState {
        let allowed =
            |k: &String| allowed_roots.contains(k.split('.').next().unwrap_or(k.as_str()));
        let mut view = self.clone();
        view.var_types = self
            .var_types
            .iter()
            .filter(|(k, _)| allowed(k))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        view.ssa_map = self
            .ssa_map
            .iter()
            .filter(|(k, _)| allowed(k))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        view
    }

    pub(crate) fn release_buffer(&mut self, buf: &str) {
        if let Some(aliases) = self.slice_buf_origin.get(buf).cloned() {
            for alias in aliases {
                self.mark_buf_freed(&alias);
            }
        }
        self.mark_buf_freed(buf);
    }

    pub(crate) fn mark_buf_freed(&mut self, buf: &str) {
        self.buf_caps.remove(buf);
        self.freed_bufs.insert(buf.to_string());
        let derived: Vec<String> = self
            .slice_buf_origin
            .iter()
            .filter_map(|(slice_key, origins)| {
                if origins.contains(buf) {
                    Some(slice_key.clone())
                } else {
                    None
                }
            })
            .collect();
        for sk in derived {
            self.freed_slices.insert(sk.clone());
            self.propagate_alias_taint(&sk, false, false, &BTreeSet::new(), true);
        }
    }

    pub(crate) fn record_array_slice_alias(&mut self, arr_key: &str, slice_var: &str) {
        self.array_slice_aliases
            .entry(arr_key.to_string())
            .or_default()
            .insert(slice_var.to_string());
        self.array_slice_aliases
            .entry(slice_var.to_string())
            .or_default()
            .insert(arr_key.to_string());
    }

    pub(crate) fn propagate_alias_taint(
        &mut self,
        key: &str,
        ro: bool,
        stack: bool,
        origins: &BTreeSet<String>,
        freed: bool,
    ) {
        if !ro && !stack && origins.is_empty() && !freed {
            return;
        }
        let dot = format!("{}.", key);
        let mut queue: Vec<String> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        for (k, peers) in &self.array_slice_aliases {
            if k == key
                || k.starts_with(&dot)
                || (key.len() > k.len()
                    && key.as_bytes().get(k.len()) == Some(&b'.')
                    && key.starts_with(k))
            {
                for p in peers {
                    if visited.insert(p.clone()) {
                        queue.push(p.clone());
                    }
                }
            }
        }
        while let Some(peer) = queue.pop() {
            if ro {
                if peer.contains('.') {
                    self.view_fields.insert(peer.clone());
                } else if matches!(self.var_types.get(&peer), Some(Type::Slice(_))) {
                    self.var_ownership.insert(peer.clone(), Ownership::View);
                } else {
                    self.ro_enum_vars.insert(peer.clone());
                }
            }
            if stack {
                self.stack_slices.insert(peer.clone());
            }
            if !origins.is_empty() {
                self.slice_buf_origin
                    .entry(peer.clone())
                    .or_default()
                    .extend(origins.iter().cloned());
            }
            if freed || origins.iter().any(|b| self.freed_bufs.contains(b)) {
                self.freed_slices.insert(peer.clone());
            }
            if let Some(next_peers) = self.array_slice_aliases.get(&peer).cloned() {
                for np in next_peers {
                    if visited.insert(np.clone()) {
                        queue.push(np);
                    }
                }
            }
        }
    }

    pub(crate) fn is_slice_freed(&self, key: &str) -> bool {
        if self.freed_slices.contains(key) {
            return true;
        }
        if let Some(origins) = self.slice_buf_origin.get(key) {
            if origins.iter().any(|b| self.freed_bufs.contains(b)) {
                return true;
            }
        }
        false
    }

    pub(crate) fn clear_struct_prefix_meta(&mut self, prefix: &str) {
        let dot = format!("{}.", prefix);
        self.view_fields
            .retain(|k| k != prefix && !k.starts_with(&dot));
        self.slice_buf_origin
            .retain(|k, _| k != prefix && !k.starts_with(&dot));
        self.freed_slices
            .retain(|k| k != prefix && !k.starts_with(&dot));
        self.stack_slices
            .retain(|k| k != prefix && !k.starts_with(&dot));
    }

    pub(crate) fn collect_struct_stack_fields(&self, prefix: &str) -> BTreeSet<String> {
        let dot = format!("{}.", prefix);
        let mut out = BTreeSet::new();
        for k in &self.stack_slices {
            if let Some(rel) = k.strip_prefix(&dot) {
                out.insert(rel.to_string());
            }
        }
        out
    }

    pub(crate) fn collect_struct_ro_fields(&self, prefix: &str) -> BTreeSet<String> {
        let dot = format!("{}.", prefix);
        let mut out = BTreeSet::new();
        for k in &self.view_fields {
            if let Some(rel) = k.strip_prefix(&dot) {
                out.insert(rel.to_string());
            }
        }
        out
    }

    pub(crate) fn collect_struct_buf_origins(&self, prefix: &str) -> (BTreeSet<String>, bool) {
        let dot = format!("{}.", prefix);
        let mut origins = BTreeSet::new();
        let mut freed = false;
        for (k, origs) in &self.slice_buf_origin {
            if k == prefix || k.starts_with(&dot) {
                for b in origs {
                    if self.freed_bufs.contains(b) {
                        freed = true;
                    }
                    origins.insert(b.clone());
                }
            }
        }
        for k in &self.freed_slices {
            if k == prefix || k.starts_with(&dot) {
                freed = true;
            }
        }
        (origins, freed)
    }

    pub(crate) fn snapshot_break_state(&self, continuing: bool) -> BreakExitState {
        let view_vars: BTreeSet<String> = self
            .var_ownership
            .iter()
            .filter_map(|(k, o)| {
                if *o == Ownership::View {
                    Some(k.clone())
                } else {
                    None
                }
            })
            .collect();
        BreakExitState {
            continuing,
            linear_state: self.linear_state.clone(),
            view_vars,
            view_fields: self.view_fields.iter().cloned().collect(),
            ro_enum_vars: self.ro_enum_vars.iter().cloned().collect(),
            freed_bufs: self.freed_bufs.clone(),
            freed_slices: self.freed_slices.clone(),
            stack_slices: self.stack_slices.clone(),
            slice_buf_origin: self.slice_buf_origin.clone(),
            array_slice_aliases: self.array_slice_aliases.clone(),
        }
    }

    pub(crate) fn restore_shadowed_var(&mut self, outer: &VerifyState, bname: &str) {
        let dot = format!("{}.", bname);
        self.ssa_map
            .retain(|k, _| k != bname && !k.starts_with(&dot));
        for (k, v) in &outer.ssa_map {
            if k == bname || k.starts_with(&dot) {
                self.ssa_map.insert(k.clone(), v.clone());
            }
        }
        self.arrays.remove(bname);
        if let Some(a) = outer.arrays.get(bname) {
            self.arrays.insert(bname.to_string(), a.clone());
        }
        self.var_types.remove(bname);
        if let Some(t) = outer.var_types.get(bname) {
            self.var_types.insert(bname.to_string(), t.clone());
        }
        self.var_ownership.remove(bname);
        if let Some(o) = outer.var_ownership.get(bname) {
            self.var_ownership.insert(bname.to_string(), *o);
        }
        self.ro_enum_vars.remove(bname);
        if outer.ro_enum_vars.contains(bname) {
            self.ro_enum_vars.insert(bname.to_string());
        }
        self.view_fields
            .retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.view_fields {
            if k == bname || k.starts_with(&dot) {
                self.view_fields.insert(k.clone());
            }
        }
        self.slice_len_keys
            .retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.slice_len_keys {
            if k == bname || k.starts_with(&dot) {
                self.slice_len_keys.insert(k.clone());
            }
        }
        self.buf_caps.remove(bname);
        if let Some(c) = outer.buf_caps.get(bname) {
            self.buf_caps.insert(bname.to_string(), c.clone());
        }
        self.freed_bufs.remove(bname);
        if outer.freed_bufs.contains(bname) {
            self.freed_bufs.insert(bname.to_string());
        }
        self.slice_buf_origin
            .retain(|k, _| k != bname && !k.starts_with(&dot));
        for (k, v) in &outer.slice_buf_origin {
            if k == bname || k.starts_with(&dot) {
                self.slice_buf_origin.insert(k.clone(), v.clone());
            }
        }
        self.freed_slices
            .retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.freed_slices {
            if k == bname || k.starts_with(&dot) {
                self.freed_slices.insert(k.clone());
            }
        }
        self.stack_slices
            .retain(|k| k != bname && !k.starts_with(&dot));
        for k in &outer.stack_slices {
            if k == bname || k.starts_with(&dot) {
                self.stack_slices.insert(k.clone());
            }
        }
        self.linear_state.remove(bname);
        if let Some(l) = outer.linear_state.get(bname) {
            self.linear_state.insert(bname.to_string(), l.clone());
        }
    }

    pub(crate) fn assume_i64_range(&mut self, var: &str) {
        self.path_conds.push(Formula::ge(
            LinExpr::var(var),
            LinExpr::constant(i64::MIN as i128),
        ));
        self.path_conds.push(Formula::le(
            LinExpr::var(var),
            LinExpr::constant(i64::MAX as i128),
        ));
    }

    pub(crate) fn assume_nonneg(&mut self, var: &str) {
        self.nonneg.insert(var.to_string());
        self.path_conds
            .push(Formula::ge(LinExpr::var(var), LinExpr::constant(0)));
    }

    pub(crate) fn assume_u8_range(&mut self, var: &str) {
        self.assume_nonneg(var);
        self.path_conds
            .push(Formula::le(LinExpr::var(var), LinExpr::constant(255)));
    }

    pub(crate) fn assume_slice_len_range(&mut self, var: &str) {
        self.assume_nonneg(var);
        self.path_conds.push(Formula::le(
            LinExpr::var(var),
            LinExpr::constant(MAX_SLICE_LEN),
        ));
    }
}

#[cfg(test)]
fn test_append(st: &mut VerifyState, n: u32) -> Formula {
    let tmp = format!("item{n}");
    st.bind_ssa(tmp.clone(), tmp.clone());
    st.assume_i64_range(&tmp);
    let input = st.append_input(2 * n, "v", &tmp, None);
    let start = input.start;
    let id = st.fresh("v.len");
    let array = format!("array{n}");
    st.content.insert(format!("$append:{array}"), id.clone());
    st.bind_ssa("v.len".into(), id.clone());
    st.sequences.insert(id.clone(), (array, LinExpr::var(&id)));
    let current = Formula::eq(LinExpr::var(&id), LinExpr::constant(n.into()));
    st.path_conds.push(current.clone());
    st.pin_sequence_extents(start);
    st.compact_append(input);
    current
}

#[test]
fn tests_m2_compact_appends_preserve_unrelated_facts() {
    for fact in [
        Formula::False,
        Formula::Unknown("opaque".into()),
        Formula::Le(LinExpr::constant(1)),
        Formula::Le(LinExpr::var("?cmp:nan:x#1")),
        Formula::Le(LinExpr::var("a.[0]#2")),
        Formula::Le(LinExpr::var("unmapped#3")),
        Formula::Le(LinExpr::var("v.unrelated#4")),
        Formula::Le(LinExpr::var("$smt_read5")),
    ] {
        let mut st = VerifyState::new();
        test_append(&mut st, 1);
        st.path_conds.push(fact.clone());
        test_append(&mut st, 2);
        test_append(&mut st, 3);
        assert!(st.path_conds.iter().any(|f| f == &fact), "{fact:?}");
    }
}

#[test]
fn tests_m2_compact_appends_keep_entry_facts_and_current_extent() {
    let mut st = VerifyState::new();
    let entry = Formula::eq(LinExpr::var("input"), LinExpr::constant(17));
    st.assume_guard(entry.clone());
    for n in 1..=300 {
        let current = test_append(&mut st, n);
        assert!(st.path_conds.len() <= 5);
        assert_eq!(st.path_conds.iter().next(), Some(&entry));
        assert!(st.path_conds.iter().any(|f| f == &current));
        assert_eq!(st.sequences.len(), 1);
        assert_eq!(st.join_bounds.len(), 1);
    }
}
