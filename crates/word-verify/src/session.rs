use super::*;
use std::ops::Deref;

pub(crate) struct UnitCx<'s, 'p> {
    pub(crate) aliases: word_hash::ProofTypes,
    pub(crate) runtime_checks: word_hir::RuntimeChecks,
    pub(crate) frozen: &'s Frozen<'p>,
    pub(crate) fresh_queries: std::rc::Rc<std::cell::Cell<usize>>,
    pub(crate) work: std::rc::Rc<crate::budget::WorkBudget>,
    pub(crate) work_span: Span,
    pub(crate) used_z3: std::rc::Rc<std::cell::Cell<bool>>,
    pub(crate) accepted_plans: Vec<String>,
    pub(crate) discovery: crate::loop_plan::Discovery,
    pub(crate) written_first: bool,
    pub(crate) deferred_discovery: bool,
    pub(crate) rejected: BTreeSet<usize>,
    pub(crate) facts: hir_view::FnFacts<'s>,
    pub(crate) fallbacks: usize,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
    pub(crate) untracked: HashSet<Span>,
    pub(crate) entry_ssa: HashMap<String, String>,
    pub(crate) entry_facts: crate::facts::Facts,
    pub(crate) opaque_counter: std::cell::Cell<usize>,
    pub(crate) lemma: bool,
    pub(crate) theory: std::cell::RefCell<word_smt::bounded::Theory>,
    pub(crate) slice_offsets: HashMap<String, (String, word_smt::LinExpr)>,
    pub(crate) nonlinear_quantifiers: std::cell::RefCell<BTreeSet<String>>,
    pub(crate) named_bools: usize,
    pub(crate) shapes: shapes::Shapes,
    pub(crate) defaults: defaults::Defaults,
    pub(crate) definitions: BTreeMap<String, word_smt::Formula>,
    pub(crate) unmodeled_assumption: bool,
    pub(crate) wanted: std::cell::RefCell<Option<Vec<nonlinear::Wanted>>>,
    pub(crate) instance_drop: Option<&'s str>,
}

impl<'p> Deref for UnitCx<'_, 'p> {
    type Target = Frozen<'p>;
    fn deref(&self) -> &Self::Target {
        self.frozen
    }
}

impl<'s, 'p> UnitCx<'s, 'p> {
    pub(crate) fn new(frozen: &'s Frozen<'p>) -> Self {
        Self {
            aliases: Default::default(),
            frozen,
            runtime_checks: Default::default(),
            fresh_queries: Default::default(),
            work: std::rc::Rc::new(crate::budget::WorkBudget::new(crate::budget::PROOF_LIMITS)),
            work_span: Span::new(1, 1),
            used_z3: Default::default(),
            accepted_plans: Vec::new(),
            discovery: Default::default(),
            written_first: false,
            deferred_discovery: false,
            rejected: BTreeSet::new(),
            facts: hir_view::FnFacts::default(),
            fallbacks: 0,
            diagnostics: Vec::new(),
            warnings: Vec::new(),
            untracked: HashSet::new(),
            entry_ssa: HashMap::new(),
            entry_facts: Default::default(),
            opaque_counter: std::cell::Cell::new(0),
            lemma: false,
            theory: Default::default(),
            slice_offsets: Default::default(),
            nonlinear_quantifiers: Default::default(),
            named_bools: 0,
            shapes: shapes::Shapes::default(),
            defaults: defaults::Defaults::default(),
            definitions: BTreeMap::new(),
            unmodeled_assumption: false,
            wanted: std::cell::RefCell::new(None),
            instance_drop: None,
        }
    }
}

impl Verifier<'_> {
    pub(super) fn prepare(&mut self) {
        if self.prepared {
            return;
        }
        self.preparation_diags = self.frozen.prepare_constants();
        self.frozen.param_writes = UnitCx::new(&self.frozen).compute_param_writes();
        self.frozen.placed = UnitCx::new(&self.frozen).place_bodies();
        let mut cx = UnitCx::new(&self.frozen);
        for (f, _) in self.frozen.items.functions() {
            if let Some(stop) = self
                .frozen
                .placed
                .reports
                .get(&fn_canonical_key(f))
                .and_then(|r| r.exhausted)
            {
                cx.report_limit(f, stop);
            }
        }
        self.preparation_diags.extend(cx.diagnostics);
        self.frozen.refine_releases();
        self.prepared = true;
    }
}

impl Frozen<'_> {
    fn refine_releases(&mut self) {
        use crate::borrow::prov::CountedOwner;

        for f in &self.program.functions {
            let key = fn_canonical_key(f);
            let Some(freed) = self.fn_frees_params.get_mut(&key).filter(|s| !s.is_empty()) else {
                continue;
            };
            let Some(effect) = self.placed.placements.get(&key) else {
                continue;
            };
            let summary = &self.view.program.summaries.by_key[&key];
            if summary.in_recursive_scc {
                continue;
            }
            for (i, p) in f.params.iter().enumerate() {
                if !freed.contains(&i)
                    || !matches!(p.ownership, Ownership::View | Ownership::Inout)
                    || !self.drop_info.needs_drop(&p.ty)
                    || summary.opaque_inputs.contains(&i)
                {
                    continue;
                }
                match effect.counted_owner(i) {
                    Some(CountedOwner::Preserved) if !summary.explicit_frees.contains(&i) => {
                        freed.remove(&i);
                    }
                    Some(CountedOwner::Replaced) if p.ownership == Ownership::Inout => {
                        self.fn_replaces_params
                            .entry(key.clone())
                            .or_default()
                            .insert(i);
                    }
                    _ => {}
                }
            }
        }
    }
}
