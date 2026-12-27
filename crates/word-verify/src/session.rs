use super::*;
use std::ops::Deref;

pub(crate) struct UnitCx<'s, 'p> {
    pub(crate) runtime_checks: word_hir::RuntimeChecks,
    pub(crate) frozen: &'s Frozen<'p>,
    pub(crate) fresh_queries: std::rc::Rc<std::cell::Cell<usize>>,
    pub(crate) used_z3: std::rc::Rc<std::cell::Cell<bool>>,
    pub(crate) accepted_plans: Vec<String>,
    pub(crate) discovery: crate::loop_plan::Discovery,
    pub(crate) rejected: BTreeSet<usize>,
    pub(crate) facts: hir_view::FnFacts<'s>,
    pub(crate) fallbacks: usize,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) untracked: HashSet<Span>,
    pub(crate) entry_ssa: HashMap<String, String>,
    pub(crate) opaque_counter: std::cell::Cell<usize>,
    pub(crate) lemma: bool,
    pub(crate) theory: std::cell::RefCell<word_smt::bounded::Theory>,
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
            frozen,
            runtime_checks: Default::default(),
            fresh_queries: Default::default(),
            used_z3: Default::default(),
            accepted_plans: Vec::new(),
            discovery: Default::default(),
            rejected: BTreeSet::new(),
            facts: hir_view::FnFacts::default(),
            fallbacks: 0,
            diagnostics: Vec::new(),
            untracked: HashSet::new(),
            entry_ssa: HashMap::new(),
            opaque_counter: std::cell::Cell::new(0),
            lemma: false,
            theory: Default::default(),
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
        self.prepared = true;
    }
}
