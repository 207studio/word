pub mod bounded;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

pub mod fuzz;
pub mod smtlib2;

#[cfg(test)]
mod tests_arith;
#[cfg(test)]
mod tests_formula;
#[cfg(test)]
mod tests_fuzz;
#[cfg(test)]
mod tests_model;
#[cfg(test)]
mod tests_smtlib2;
#[cfg(test)]
mod tests_soundness;
#[cfg(test)]
mod tests_support;

/// Linear integer expression: sum(coeffs[var] * var) + constant
/// All arithmetic uses checked i128 operations (ZERO saturating arithmetic) so coefficient
/// overflow can NEVER silently corrupt an inequality into a false UNSAT proof!
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinExpr {
    pub coeffs: BTreeMap<String, i128>,
    pub constant: i128,
}

impl LinExpr {
    pub fn constant(c: i128) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name.into(), 1);
        Self {
            coeffs,
            constant: 0,
        }
    }

    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let cur = *coeffs.get(k).unwrap_or(&0);
            let sum = cur.checked_add(*v)?;
            if sum == 0 {
                coeffs.remove(k);
            } else {
                coeffs.insert(k.clone(), sum);
            }
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_add(other.constant)?,
        })
    }

    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let neg = other.checked_scale(-1)?;
        self.checked_add(&neg)
    }

    pub fn checked_scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::constant(0));
        }
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            let nv = v.checked_mul(factor)?;
            if nv != 0 {
                coeffs.insert(k.clone(), nv);
            }
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_mul(factor)?,
        })
    }

    pub fn as_const(&self) -> Option<i128> {
        if self.coeffs.is_empty() {
            Some(self.constant)
        } else {
            None
        }
    }

    pub fn checked_eval(&self, model: &BTreeMap<String, i128>) -> Option<i128> {
        let mut sum = self.constant;
        for (k, v) in &self.coeffs {
            let val = *model.get(k).unwrap_or(&0);
            let term = v.checked_mul(val)?;
            sum = sum.checked_add(term)?;
        }
        Some(sum)
    }
}

/// Linear inequality: expr <= 0
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinIneq {
    pub expr: LinExpr,
}

impl LinIneq {
    /// Normalize by dividing coefficients by their GCD and tightening the constant
    /// (exact integer Chvatal-Gomory cut: if g*a*x + c <= 0, then a*x + ceil(c/g) <= 0).
    pub fn checked_normalize(&self) -> Option<Self> {
        if self.expr.coeffs.is_empty() {
            return Some(self.clone());
        }
        let has_zero = self.expr.coeffs.values().any(|&v| v == 0);
        let mut g: i128 = 0;
        for &v in self.expr.coeffs.values() {
            if v == 0 {
                continue;
            }
            let av = v.checked_abs()?;
            g = gcd(g, av);
        }
        if g <= 1 {
            if !has_zero {
                return Some(self.clone());
            }
            let coeffs = self
                .expr
                .coeffs
                .iter()
                .filter(|(_, &v)| v != 0)
                .map(|(k, &v)| (k.clone(), v))
                .collect();
            return Some(Self {
                expr: LinExpr {
                    coeffs,
                    constant: self.expr.constant,
                },
            });
        }
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.expr.coeffs {
            if v != 0 {
                coeffs.insert(k.clone(), v.checked_div(g)?);
            }
        }
        let c = checked_div_ceil(self.expr.constant, g)?;
        Some(Self {
            expr: LinExpr {
                coeffs,
                constant: c,
            },
        })
    }

    pub fn is_trivially_true(&self) -> bool {
        self.expr.coeffs.is_empty() && self.expr.constant <= 0
    }

    pub fn is_trivially_false(&self) -> bool {
        self.expr.coeffs.is_empty() && self.expr.constant > 0
    }

    pub fn checked_satisfied_by(&self, model: &BTreeMap<String, i128>) -> Option<bool> {
        Some(self.expr.checked_eval(model)? <= 0)
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    // a >= 0, b >= 0
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn checked_div_ceil(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r > 0 {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

fn checked_div_floor(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r < 0 {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

/// Propositional formula over QF_LIA (Quantifier-Free Linear Integer Arithmetic)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Formula {
    True,
    False,
    Unknown(String),
    Le(LinExpr), // expr <= 0
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Not(Box<Formula>),
}

impl Formula {
    pub fn eq(a: LinExpr, b: LinExpr) -> Self {
        match a.checked_sub(&b).and_then(|diff| {
            let neg_diff = diff.checked_scale(-1)?;
            Some((diff, neg_diff))
        }) {
            Some((diff, neg_diff)) => Formula::And(vec![Formula::Le(diff), Formula::Le(neg_diff)]),
            None => Formula::Unknown("i128 overflow in equality formula".to_string()),
        }
    }

    pub fn ne(a: LinExpr, b: LinExpr) -> Self {
        match (
            a.checked_sub(&b)
                .and_then(|d| d.checked_add(&LinExpr::constant(1))),
            b.checked_sub(&a)
                .and_then(|d| d.checked_add(&LinExpr::constant(1))),
        ) {
            (Some(lt), Some(gt)) => Formula::Or(vec![Formula::Le(lt), Formula::Le(gt)]),
            _ => Formula::Unknown("i128 overflow in inequality formula".to_string()),
        }
    }

    pub fn lt(a: LinExpr, b: LinExpr) -> Self {
        match a
            .checked_sub(&b)
            .and_then(|d| d.checked_add(&LinExpr::constant(1)))
        {
            Some(e) => Formula::Le(e),
            None => Formula::Unknown("i128 overflow in `<` formula".to_string()),
        }
    }

    pub fn le(a: LinExpr, b: LinExpr) -> Self {
        match a.checked_sub(&b) {
            Some(e) => Formula::Le(e),
            None => Formula::Unknown("i128 overflow in `<=` formula".to_string()),
        }
    }

    pub fn gt(a: LinExpr, b: LinExpr) -> Self {
        match b
            .checked_sub(&a)
            .and_then(|d| d.checked_add(&LinExpr::constant(1)))
        {
            Some(e) => Formula::Le(e),
            None => Formula::Unknown("i128 overflow in `>` formula".to_string()),
        }
    }

    pub fn ge(a: LinExpr, b: LinExpr) -> Self {
        match b.checked_sub(&a) {
            Some(e) => Formula::Le(e),
            None => Formula::Unknown("i128 overflow in `>=` formula".to_string()),
        }
    }

    pub fn negation(f: Formula) -> Self {
        Formula::Not(Box::new(f))
    }

    pub fn eval(&self, model: &BTreeMap<String, i128>) -> Option<bool> {
        match self {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::Unknown(_) => None,
            Formula::Le(e) => Some(e.checked_eval(model)? <= 0),
            Formula::Not(inner) => inner.eval(model).map(|b| !b),
            Formula::And(fs) => eval_junction(fs, model, false),
            Formula::Or(fs) => eval_junction(fs, model, true),
        }
    }

    pub fn vars(&self) -> BTreeSet<String> {
        let mut out = Vec::new();
        collect_formula_vars(self, &mut out);
        out.into_iter().map(str::to_string).collect()
    }

    /// Push negations to leaves (NNF) in O(AST size); preserves Unknown soundly.
    pub fn to_nnf(&self) -> Formula {
        self.to_nnf_inner(false)
    }

    fn to_nnf_inner(&self, negated: bool) -> Formula {
        match self {
            Formula::True => {
                if negated {
                    Formula::False
                } else {
                    Formula::True
                }
            }
            Formula::False => {
                if negated {
                    Formula::True
                } else {
                    Formula::False
                }
            }
            Formula::Unknown(r) => Formula::Unknown(r.clone()),
            Formula::Le(e) => {
                if negated {
                    // !(e <= 0)  <=>  e >= 1  <=>  -e + 1 <= 0
                    match e
                        .checked_scale(-1)
                        .and_then(|ne| ne.checked_add(&LinExpr::constant(1)))
                    {
                        Some(res) => Formula::Le(res),
                        None => {
                            Formula::Unknown("i128 overflow negating linear inequality".to_string())
                        }
                    }
                } else {
                    Formula::Le(e.clone())
                }
            }
            Formula::And(fs) => {
                let mapped: Vec<Formula> = fs.iter().map(|f| f.to_nnf_inner(negated)).collect();
                if negated {
                    Formula::Or(mapped)
                } else {
                    Formula::And(mapped)
                }
            }
            Formula::Or(fs) => {
                let mapped: Vec<Formula> = fs.iter().map(|f| f.to_nnf_inner(negated)).collect();
                if negated {
                    Formula::And(mapped)
                } else {
                    Formula::Or(mapped)
                }
            }
            Formula::Not(inner) => inner.to_nnf_inner(!negated),
        }
    }
}

fn eval_junction(fs: &[Formula], model: &BTreeMap<String, i128>, decisive: bool) -> Option<bool> {
    let mut undetermined = false;
    for sub in fs {
        match sub.eval(model) {
            Some(b) if b == decisive => return Some(decisive),
            Some(_) => {}
            None => undetermined = true,
        }
    }
    if undetermined {
        None
    } else {
        Some(!decisive)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SatResult {
    Unsat,
    Sat(BTreeMap<String, i128>),
    /// Sound fallback when solver resource/depth limits or i128 overflow occur: NEVER treated as proven!
    Unknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProveErr {
    Counterexample(BTreeMap<String, i128>),
    Unknown(String),
}

/// Configurable resource budgets for deterministic, bounded-time SMT solving.
/// Exhausting any budget cleanly yields `SatResult::Unknown` / `ProveErr::Unknown` (NEVER false UNSAT).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverConfig {
    /// Maximum number of DPLL disjunction split steps.
    pub dpll_budget: usize,
    /// Maximum DPLL recursion depth.
    pub max_dpll_depth: usize,
    /// Maximum Fourier-Motzkin / equality-substitution / branch-and-bound work units per query.
    pub fm_work_budget: usize,
    /// Maximum number of active inequalities allowed in a single FM projection step.
    pub max_fm_ineqs: usize,
    /// Maximum integer branch-and-bound recursion depth.
    pub max_bb_depth: usize,
    /// Maximum top-level assumption count for running dead-branch contradiction fallback
    /// when a COI-sliced proof returns SAT or Unknown.
    pub coi_dead_branch_limit: usize,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            dpll_budget: 256,
            max_dpll_depth: 32,
            fm_work_budget: 16_384,
            max_fm_ineqs: 512,
            max_bb_depth: 16,
            coi_dead_branch_limit: 256,
        }
    }
}

/// Configurable QF_LIA SMT solver with Cone-of-Influence slicing and bounded DPLL + FM + B&B.
#[derive(Debug, Clone, Copy, Default)]
pub struct Solver {
    config: SolverConfig,
}

impl Solver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_config(config: SolverConfig) -> Self {
        Self { config }
    }

    pub fn config(&self) -> &SolverConfig {
        &self.config
    }

    /// Checks if `assumptions => goal` is valid using Cone-of-Influence (COI) variable-graph slicing
    /// and testing SAT(sliced_assumptions AND NOT goal).
    /// Returns Ok(()) ONLY if mathematically proven UNSAT; returns Err on counterexample OR Unknown!
    pub fn prove_implication(
        &self,
        assumptions: &[Formula],
        goal: &Formula,
    ) -> Result<(), ProveErr> {
        // 1. Flatten top-level conjunctions into borrowed slices without cloning.
        let mut flat: Vec<&Formula> = Vec::with_capacity(assumptions.len());
        for a in assumptions {
            flatten_top_and_refs(a, &mut flat);
        }

        // 2. Build bipartite incidence graph between variables and assumptions in O(input size).
        let mut assumption_vars: Vec<Vec<&str>> = Vec::with_capacity(flat.len());
        let mut var_to_assumptions: HashMap<&str, Vec<usize>> = HashMap::new();
        let mut discarded_unknown: Option<String> = None;

        for (idx, f) in flat.iter().enumerate() {
            let mut vars = Vec::new();
            collect_formula_vars(f, &mut vars);
            if vars.is_empty() {
                match eval_var_free(f) {
                    // Contradictory constant assumption => implication vacuously holds!
                    Ok(false) => return Ok(()),
                    Ok(true) => {}
                    Err(reason) => {
                        if discarded_unknown.is_none() {
                            discarded_unknown = Some(reason.to_string());
                        }
                    }
                }
            } else {
                for &v in &vars {
                    let list = var_to_assumptions.entry(v).or_default();
                    if list.last() != Some(&idx) {
                        list.push(idx);
                    }
                }
            }
            assumption_vars.push(vars);
        }

        // 3. O(E) BFS from all variables appearing in `goal` to find the connected component.
        let mut goal_vars: Vec<&str> = Vec::new();
        collect_formula_vars(goal, &mut goal_vars);

        let mut visited_vars: HashSet<&str> = HashSet::with_capacity(goal_vars.len());
        let mut queue: VecDeque<&str> = VecDeque::with_capacity(goal_vars.len());
        for v in goal_vars {
            if visited_vars.insert(v) {
                queue.push_back(v);
            }
        }

        let mut included = vec![false; flat.len()];
        while let Some(v) = queue.pop_front() {
            if let Some(indices) = var_to_assumptions.get(v) {
                for &idx in indices {
                    if !included[idx] {
                        included[idx] = true;
                        for &u in &assumption_vars[idx] {
                            if visited_vars.insert(u) {
                                queue.push_back(u);
                            }
                        }
                    }
                }
            }
        }

        // 4. Construct the sliced query in deterministic original order.
        // Dropping irrelevant assumptions can ONLY relax constraints -> strictly sound (zero false UNSAT).
        let mut sliced: Vec<Formula> = Vec::new();
        let mut discarded_count: usize = 0;
        for (idx, f) in flat.iter().enumerate() {
            if included[idx] {
                sliced.push((*f).clone());
            } else if !assumption_vars[idx].is_empty() {
                discarded_count += 1;
            }
        }
        sliced.push(Formula::negation(goal.clone()));

        let sliced_res = self.check_sat(&Formula::And(sliced));
        match sliced_res {
            SatResult::Unsat => Ok(()),
            SatResult::Sat(mut model) => {
                // Dead-branch contradiction fallback for normal-sized contexts:
                // Because `discarded` shares ZERO variables with `sliced ∪ {goal}`,
                // `assumptions ∧ ¬goal` is UNSAT iff `discarded` is UNSAT.
                if discarded_count > 0
                    && assumptions.len() <= self.config.coi_dead_branch_limit
                    && discarded_count <= self.config.coi_dead_branch_limit.saturating_mul(2)
                {
                    let mut discarded: Vec<Formula> = Vec::with_capacity(discarded_count);
                    for (idx, f) in flat.iter().enumerate() {
                        if !included[idx] && !assumption_vars[idx].is_empty() {
                            discarded.push((*f).clone());
                        }
                    }
                    match self.check_sat(&Formula::And(discarded)) {
                        SatResult::Unsat => return Ok(()),
                        SatResult::Sat(bg_model) => {
                            for (k, v) in bg_model {
                                model.entry(k).or_insert(v);
                            }
                            if let Some(reason) = discarded_unknown {
                                return Err(ProveErr::Unknown(reason));
                            }
                            return Err(ProveErr::Counterexample(model));
                        }
                        SatResult::Unknown(reason) => return Err(ProveErr::Unknown(reason)),
                    }
                }
                if discarded_count > 0 {
                    return Err(ProveErr::Unknown(
                        "COI discarded assumptions exceed dead-branch limit".to_string(),
                    ));
                }
                if let Some(reason) = discarded_unknown {
                    return Err(ProveErr::Unknown(reason));
                }
                Err(ProveErr::Counterexample(model))
            }
            SatResult::Unknown(reason) => {
                // Even if the sliced query hit Unknown (e.g. Unknown goal), a small contradictory
                // dead-branch context can still validly prove unreachable code.
                if discarded_count > 0
                    && assumptions.len() <= self.config.coi_dead_branch_limit
                    && discarded_count <= self.config.coi_dead_branch_limit.saturating_mul(2)
                {
                    let mut discarded: Vec<Formula> = Vec::with_capacity(discarded_count);
                    for (idx, f) in flat.iter().enumerate() {
                        if !included[idx] && !assumption_vars[idx].is_empty() {
                            discarded.push((*f).clone());
                        }
                    }
                    if matches!(self.check_sat(&Formula::And(discarded)), SatResult::Unsat) {
                        return Ok(());
                    }
                }
                Err(ProveErr::Unknown(reason))
            }
        }
    }

    /// Alias for [`Solver::prove_implication`].
    pub fn prove(&self, assumptions: &[Formula], goal: &Formula) -> Result<(), ProveErr> {
        self.prove_implication(assumptions, goal)
    }

    /// DPLL-style case-splitting SAT checker over QF_LIA formulas using this solver's config.
    pub fn check_sat(&self, formula: &Formula) -> SatResult {
        let nnf = formula.to_nnf();
        let mut clauses: Vec<LinIneq> = Vec::new();
        let mut pending_ors: Vec<Vec<Formula>> = Vec::new();
        let mut budget = SolveBudget::new(self.config);
        match flatten_conj(&nnf, &mut clauses, &mut pending_ors) {
            FlattenRes::Contradiction => SatResult::Unsat,
            FlattenRes::Unknown(r) => SatResult::Unknown(r),
            FlattenRes::Ok => match solve_with_splits(clauses, pending_ors, 0, &mut budget) {
                SatResult::Sat(m) => match formula.eval(&m) {
                    Some(true) => SatResult::Sat(m),
                    Some(false) => SatResult::Unknown(
                        "candidate does not satisfy the original formula".to_string(),
                    ),
                    None => {
                        SatResult::Unknown("i128 overflow verifying satisfying model".to_string())
                    }
                },
                other => other,
            },
        }
    }

    /// Alias for [`Solver::check_sat`].
    pub fn is_satisfiable(&self, formula: &Formula) -> SatResult {
        self.check_sat(formula)
    }
}

/// Checks if `assumptions => goal` is valid by testing SAT(assumptions AND NOT goal).
/// Returns Ok(()) ONLY if mathematically proven UNSAT; returns Err on counterexample OR Unknown!
pub fn prove_implication(assumptions: &[Formula], goal: &Formula) -> Result<(), ProveErr> {
    Solver::default().prove_implication(assumptions, goal)
}

/// DPLL-style case-splitting SAT checker over QF_LIA formulas
pub fn check_sat(formula: &Formula) -> SatResult {
    Solver::default().check_sat(formula)
}

fn flatten_top_and_refs<'a>(f: &'a Formula, out: &mut Vec<&'a Formula>) {
    match f {
        Formula::True => {}
        Formula::And(fs) => {
            for sub in fs {
                flatten_top_and_refs(sub, out);
            }
        }
        other => out.push(other),
    }
}

fn collect_formula_vars<'a>(f: &'a Formula, out: &mut Vec<&'a str>) {
    match f {
        Formula::True | Formula::False | Formula::Unknown(_) => {}
        Formula::Le(e) => {
            for k in e.coeffs.keys() {
                out.push(k.as_str());
            }
        }
        Formula::And(fs) | Formula::Or(fs) => {
            for sub in fs {
                collect_formula_vars(sub, out);
            }
        }
        Formula::Not(inner) => collect_formula_vars(inner, out),
    }
}

/// Evaluates a variable-free formula soundly: `Ok(true)`, `Ok(false)`, or `Err(reason)` (Unknown).
fn eval_var_free(f: &Formula) -> Result<bool, &str> {
    match f {
        Formula::True => Ok(true),
        Formula::False => Ok(false),
        Formula::Unknown(reason) => Err(reason.as_str()),
        Formula::Le(e) => {
            if e.coeffs.is_empty() {
                Ok(e.constant <= 0)
            } else {
                Err("assumptions contain unknown predicate")
            }
        }
        Formula::Not(inner) => eval_var_free(inner).map(|b| !b),
        Formula::And(fs) => {
            let mut unknown_reason: Option<&str> = None;
            for sub in fs {
                match eval_var_free(sub) {
                    Ok(false) => return Ok(false),
                    Ok(true) => {}
                    Err(reason) => {
                        if unknown_reason.is_none() {
                            unknown_reason = Some(reason);
                        }
                    }
                }
            }
            if let Some(reason) = unknown_reason {
                Err(reason)
            } else {
                Ok(true)
            }
        }
        Formula::Or(fs) => {
            let mut unknown_reason: Option<&str> = None;
            for sub in fs {
                match eval_var_free(sub) {
                    Ok(true) => return Ok(true),
                    Ok(false) => {}
                    Err(reason) => {
                        if unknown_reason.is_none() {
                            unknown_reason = Some(reason);
                        }
                    }
                }
            }
            if let Some(reason) = unknown_reason {
                Err(reason)
            } else {
                Ok(false)
            }
        }
    }
}

const RETAINED_INEQS_PER_FM_UNIT: usize = 128;

struct SolveBudget {
    dpll_remaining: usize,
    fm_remaining: usize,
    retained_ineqs: usize,
    config: SolverConfig,
}

impl SolveBudget {
    fn new(config: SolverConfig) -> Self {
        Self {
            dpll_remaining: config.dpll_budget,
            fm_remaining: config.fm_work_budget,
            retained_ineqs: 0,
            config,
        }
    }

    fn consume_dpll(&mut self) -> Result<(), String> {
        if self.dpll_remaining == 0 {
            return Err("DPLL disjunction split budget exceeded".to_string());
        }
        self.dpll_remaining -= 1;
        Ok(())
    }

    fn consume_fm(&mut self, cost: usize) -> Result<(), String> {
        let step = cost.max(1);
        if self.fm_remaining < step {
            self.fm_remaining = 0;
            return Err("Fourier-Motzkin work budget exceeded".to_string());
        }
        self.fm_remaining -= step;
        Ok(())
    }
}

enum FlattenRes {
    Ok,
    Contradiction,
    Unknown(String),
}

fn flatten_conj(f: &Formula, ineqs: &mut Vec<LinIneq>, ors: &mut Vec<Vec<Formula>>) -> FlattenRes {
    match f {
        Formula::True => FlattenRes::Ok,
        Formula::False => FlattenRes::Contradiction,
        Formula::Unknown(r) => FlattenRes::Unknown(r.clone()),
        Formula::Le(e) => {
            let norm = match (LinIneq { expr: e.clone() }).checked_normalize() {
                Some(n) => n,
                None => {
                    return FlattenRes::Unknown("i128 overflow normalizing inequality".to_string())
                }
            };
            if norm.is_trivially_false() {
                return FlattenRes::Contradiction;
            }
            if !norm.is_trivially_true() {
                ineqs.push(norm);
            }
            FlattenRes::Ok
        }
        Formula::And(fs) => {
            let mut saw_unknown: Option<String> = None;
            for sub in fs {
                match flatten_conj(sub, ineqs, ors) {
                    FlattenRes::Contradiction => return FlattenRes::Contradiction,
                    FlattenRes::Unknown(r) => {
                        if saw_unknown.is_none() {
                            saw_unknown = Some(r);
                        }
                    }
                    FlattenRes::Ok => {}
                }
            }
            if let Some(r) = saw_unknown {
                FlattenRes::Unknown(r)
            } else {
                FlattenRes::Ok
            }
        }
        Formula::Or(fs) => {
            if fs.is_empty() {
                return FlattenRes::Contradiction;
            }
            ors.push(fs.clone());
            FlattenRes::Ok
        }
        Formula::Not(_) => unreachable!("expected NNF"),
    }
}

fn solve_with_splits(
    ineqs: Vec<LinIneq>,
    mut pending_ors: Vec<Vec<Formula>>,
    depth: usize,
    budget: &mut SolveBudget,
) -> SatResult {
    if pending_ors.is_empty() {
        return solve_conjunction(&ineqs, 0, budget);
    }
    if depth >= budget.config.max_dpll_depth {
        return SatResult::Unknown("DPLL disjunction split depth exceeded".to_string());
    }
    if let Err(reason) = budget.consume_dpll() {
        return SatResult::Unknown(reason);
    }
    // At root with pending disjunctions, quickly prune if the base conjunction is already UNSAT.
    if depth == 0 && !ineqs.is_empty() {
        if let SatResult::Unsat = solve_conjunction(&ineqs, 0, budget) {
            return SatResult::Unsat;
        }
    }

    if let Some(disj) = pending_ors.pop() {
        let mut saw_unknown: Option<String> = None;
        for branch in disj {
            let mut b_ineqs = ineqs.clone();
            let mut b_ors = pending_ors.clone();
            match flatten_conj(&branch, &mut b_ineqs, &mut b_ors) {
                FlattenRes::Contradiction => continue,
                FlattenRes::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(r);
                    }
                    continue;
                }
                FlattenRes::Ok => {}
            }
            match solve_conjunction(&b_ineqs, 0, budget) {
                SatResult::Unsat => continue,
                SatResult::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(r);
                    }
                    continue;
                }
                SatResult::Sat(m) => {
                    if b_ors.is_empty() {
                        return SatResult::Sat(m);
                    }
                }
            }
            match solve_with_splits(b_ineqs, b_ors, depth + 1, budget) {
                SatResult::Sat(m) => return SatResult::Sat(m),
                SatResult::Unsat => continue,
                SatResult::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(r);
                    }
                }
            }
        }
        if let Some(reason) = saw_unknown {
            SatResult::Unknown(reason)
        } else {
            SatResult::Unsat
        }
    } else {
        solve_conjunction(&ineqs, 0, budget)
    }
}

/// Exact equisatisfiable pruning: if a variable `v` ONLY appears in single-variable constraints
/// that are all satisfied by `v = 0` (e.g., dead SSA `[i64::MIN, i64::MAX]` bounds),
/// `∃v. C_v(v) ∧ C_rest` is mathematically equivalent to `C_rest`. Runs in O(total terms).
fn prune_isolated_box_vars(
    active: &mut Vec<LinIneq>,
    vars: &mut BTreeSet<String>,
) -> Option<Vec<String>> {
    let mut var_multi_occ: HashSet<&str> = HashSet::new();
    let mut bounds = HashMap::new();
    for c in active.iter() {
        if c.expr.coeffs.len() > 1 {
            for k in c.expr.coeffs.keys() {
                var_multi_occ.insert(k.as_str());
            }
        } else if let Some((name, &coefficient)) = c.expr.coeffs.first_key_value() {
            let (lower, neg_upper) = bounds
                .entry(name.as_str())
                .or_insert((i128::MIN, i128::MIN));
            match coefficient {
                -1 => *lower = (*lower).max(c.expr.constant),
                1 => *neg_upper = (*neg_upper).max(c.expr.constant),
                _ => {
                    var_multi_occ.insert(name.as_str());
                    continue;
                }
            }
            if neg_upper.checked_neg().is_some_and(|upper| *lower > upper) {
                return None;
            }
        }
    }
    let pruned_vars: Vec<String> = vars
        .iter()
        .filter(|v| {
            !var_multi_occ.contains(v.as_str())
                && bounds
                    .get(v.as_str())
                    .is_none_or(|&(low, neg_high)| low <= 0 && neg_high <= 0)
        })
        .cloned()
        .collect();
    if !pruned_vars.is_empty() {
        let pruned_set: HashSet<&str> = pruned_vars.iter().map(|s| s.as_str()).collect();
        active.retain(|c| {
            !c.expr
                .coeffs
                .keys()
                .any(|k| pruned_set.contains(k.as_str()))
        });
        for v in &pruned_vars {
            vars.remove(v);
        }
    }
    Some(pruned_vars)
}

enum EqElimRes {
    Ok {
        active: Vec<LinIneq>,
        vars: BTreeSet<String>,
        substitutions: Vec<(String, LinExpr)>,
    },
    Unsat,
    Overflow(&'static str),
    Unknown(String),
}

/// O(N) indexed exact equality discovery & substitution using HashMap lookup and occurrence lists,
/// preserving 100% deterministic selection and output order.
fn eliminate_exact_equalities(active_in: Vec<LinIneq>, budget: &mut SolveBudget) -> EqElimRes {
    let n_init = active_in.len();
    let mut slots: Vec<Option<LinIneq>> = Vec::with_capacity(n_init);
    let mut expr_to_slot: HashMap<LinExpr, usize> = HashMap::with_capacity(n_init);
    let mut var_to_slots: HashMap<String, Vec<usize>> = HashMap::new();
    let mut eq_queue: VecDeque<usize> = VecDeque::with_capacity(n_init);

    for c in active_in {
        let idx = slots.len();
        for k in c.expr.coeffs.keys() {
            var_to_slots.entry(k.clone()).or_default().push(idx);
        }
        expr_to_slot.insert(c.expr.clone(), idx);
        slots.push(Some(c));
        eq_queue.push_back(idx);
    }

    let mut substitutions: Vec<(String, LinExpr)> = Vec::new();

    while let Some(i) = eq_queue.pop_front() {
        let a_expr = match &slots[i] {
            Some(c) => &c.expr,
            None => continue,
        };

        // Pick a unit variable (±1) with minimum occurrence-list length (deterministic BTreeMap tie-break).
        let mut chosen_unit: Option<(String, i128, usize)> = None;
        for (k, &v) in &a_expr.coeffs {
            if v == 1 || v == -1 {
                let deg = var_to_slots.get(k).map_or(0, Vec::len);
                let replace = match &chosen_unit {
                    None => true,
                    Some((_, _, best_deg)) => deg < *best_deg,
                };
                if replace {
                    chosen_unit = Some((k.clone(), v, deg));
                }
            }
        }
        let (eq_var, coeff_sign) = match chosen_unit {
            Some((k, v, _)) => (k, v),
            None => continue,
        };

        let neg_a = match a_expr.checked_scale(-1) {
            Some(ne) => ne,
            None => continue,
        };

        let j = match expr_to_slot.get(&neg_a).copied() {
            Some(j) if j != i && slots[j].is_some() => j,
            _ => continue,
        };

        // Construct exact integer RHS: eq_var == eq_expr
        let mut rhs = a_expr.clone();
        rhs.coeffs.remove(&eq_var);
        if coeff_sign == 1 {
            rhs = match rhs.checked_scale(-1) {
                Some(r) => r,
                None => continue,
            };
        }

        if let Err(reason) = budget.consume_fm(1) {
            return EqElimRes::Unknown(reason);
        }

        // Remove the equality pair (becomes 0 <= 0 after substituting eq_var == rhs).
        if let Some(ci) = slots[i].take() {
            expr_to_slot.remove(&ci.expr);
        }
        if let Some(cj) = slots[j].take() {
            expr_to_slot.remove(&cj.expr);
        }

        let affected = var_to_slots.remove(&eq_var).unwrap_or_default();
        for s in affected {
            let old = match slots[s].take() {
                Some(c) => c,
                None => continue,
            };
            expr_to_slot.remove(&old.expr);

            if let Err(reason) = budget.consume_fm(1) {
                return EqElimRes::Unknown(reason);
            }

            let sub = match checked_substitute_var(&old.expr, &eq_var, &rhs) {
                Some(e) => e,
                None => return EqElimRes::Overflow("i128 overflow during equality substitution"),
            };
            let norm = match (LinIneq { expr: sub }).checked_normalize() {
                Some(n) => n,
                None => {
                    return EqElimRes::Overflow("i128 overflow normalizing substituted constraint")
                }
            };
            if norm.is_trivially_false() {
                return EqElimRes::Unsat;
            }
            if norm.is_trivially_true() {
                continue;
            }
            if expr_to_slot.contains_key(&norm.expr) {
                continue;
            }
            let new_idx = slots.len();
            for k in norm.expr.coeffs.keys() {
                var_to_slots.entry(k.clone()).or_default().push(new_idx);
            }
            expr_to_slot.insert(norm.expr.clone(), new_idx);
            slots.push(Some(norm));
            eq_queue.push_back(new_idx);
        }

        substitutions.push((eq_var, rhs));
    }

    let mut active: Vec<LinIneq> = Vec::new();
    let mut vars: BTreeSet<String> = BTreeSet::new();
    for c in slots.into_iter().flatten() {
        for k in c.expr.coeffs.keys() {
            vars.insert(k.clone());
        }
        active.push(c);
    }

    EqElimRes::Ok {
        active,
        vars,
        substitutions,
    }
}

fn reconstruct_model(
    mut model: BTreeMap<String, i128>,
    pruned_after: &[String],
    substitutions: &[(String, LinExpr)],
    pruned_before: &[String],
) -> Result<BTreeMap<String, i128>, String> {
    for v in pruned_after {
        model.entry(v.clone()).or_insert(0);
    }
    for (eq_var, eq_expr) in substitutions.iter().rev() {
        let val = eq_expr
            .checked_eval(&model)
            .ok_or_else(|| "i128 overflow evaluating equality model".to_string())?;
        model.insert(eq_var.clone(), val);
    }
    for v in pruned_before {
        model.entry(v.clone()).or_insert(0);
    }
    Ok(model)
}

/// Fourier-Motzkin elimination with O(N) dedup/equality substitution, exact checked integer
/// tightening, isolated box-variable pruning, and sound Unknown fallback on budget/overflow.
fn solve_conjunction(ineqs: &[LinIneq], bb_depth: usize, budget: &mut SolveBudget) -> SatResult {
    let mut pending: Vec<Elimination> = Vec::new();
    let mut step = eliminate_one(ineqs, budget);
    let retained_cap = budget
        .config
        .fm_work_budget
        .saturating_mul(RETAINED_INEQS_PER_FM_UNIT);
    let mut result = loop {
        match step {
            Step::Done(result) => break result,
            Step::Project(frame, projected) => {
                budget.retained_ineqs = budget.retained_ineqs.saturating_add(frame.active.len());
                pending.push(frame);
                if budget.retained_ineqs > retained_cap {
                    break SatResult::Unknown(
                        "Fourier-Motzkin retained constraint cap exceeded".to_string(),
                    );
                }
                step = eliminate_one(&projected, budget);
            }
        }
    };
    while let Some(frame) = pending.pop() {
        let retained = frame.active.len();
        if let SatResult::Sat(model) = result {
            result = back_substitute(frame, model, bb_depth, budget);
        }
        budget.retained_ineqs = budget.retained_ineqs.saturating_sub(retained);
    }
    result
}

struct Elimination {
    var: String,
    active: Vec<LinIneq>,
    lowers: Vec<(i128, LinExpr)>,
    uppers: Vec<(i128, LinExpr)>,
    pruned_before: Vec<String>,
    pruned_after: Vec<String>,
    substitutions: Vec<(String, LinExpr)>,
}

enum Step {
    Done(SatResult),
    Project(Elimination, Vec<LinIneq>),
}

fn eliminate_one(ineqs: &[LinIneq], budget: &mut SolveBudget) -> Step {
    if let Err(reason) = budget.consume_fm(1) {
        return Step::Done(SatResult::Unknown(reason));
    }

    let mut active: Vec<LinIneq> = Vec::with_capacity(ineqs.len());
    let mut active_seen: HashSet<LinIneq> = HashSet::with_capacity(ineqs.len());
    let mut vars: BTreeSet<String> = BTreeSet::new();
    for c in ineqs {
        let n = match c.checked_normalize() {
            Some(n) => n,
            None => {
                return Step::Done(SatResult::Unknown(
                    "i128 overflow normalizing constraint".to_string(),
                ))
            }
        };
        if n.is_trivially_false() {
            return Step::Done(SatResult::Unsat);
        }
        if n.is_trivially_true() {
            continue;
        }
        if active_seen.insert(n.clone()) {
            for k in n.expr.coeffs.keys() {
                vars.insert(k.clone());
            }
            active.push(n);
        }
    }

    if vars.is_empty() {
        return Step::Done(SatResult::Sat(BTreeMap::new()));
    }

    // Pass 1: exact equisatisfiable isolated-box-variable pruning in O(N).
    let Some(pruned_before) = prune_isolated_box_vars(&mut active, &mut vars) else {
        return Step::Done(SatResult::Unsat);
    };
    if vars.is_empty() {
        let mut m = BTreeMap::new();
        for v in pruned_before {
            m.insert(v, 0);
        }
        return Step::Done(SatResult::Sat(m));
    }

    // Pass 2: O(N) indexed exact unit-equality discovery & elimination.
    let (mut active, mut vars, substitutions) = match eliminate_exact_equalities(active, budget) {
        EqElimRes::Unsat => return Step::Done(SatResult::Unsat),
        EqElimRes::Overflow(_) if ineqs.iter().all(|c| c.expr.constant <= 0) => {
            let model = vars
                .into_iter()
                .chain(pruned_before)
                .map(|v| (v, 0))
                .collect();
            return Step::Done(SatResult::Sat(model));
        }
        EqElimRes::Overflow(r) => return Step::Done(SatResult::Unknown(r.to_owned())),
        EqElimRes::Unknown(r) => return Step::Done(SatResult::Unknown(r)),
        EqElimRes::Ok {
            active,
            vars,
            substitutions,
        } => (active, vars, substitutions),
    };

    if vars.is_empty() {
        return Step::Done(
            match reconstruct_model(BTreeMap::new(), &[], &substitutions, &pruned_before) {
                Ok(m) => SatResult::Sat(m),
                Err(r) => SatResult::Unknown(r),
            },
        );
    }

    // Pass 3: if equalities were eliminated, re-prune any newly isolated box variables.
    let pruned_after = if !substitutions.is_empty() {
        let Some(pruned) = prune_isolated_box_vars(&mut active, &mut vars) else {
            return Step::Done(SatResult::Unsat);
        };
        pruned
    } else {
        Vec::new()
    };

    if vars.is_empty() {
        return Step::Done(
            match reconstruct_model(
                BTreeMap::new(),
                &pruned_after,
                &substitutions,
                &pruned_before,
            ) {
                Ok(m) => SatResult::Sat(m),
                Err(r) => SatResult::Unknown(r),
            },
        );
    }

    let var = pick_elimination_var(&active, &vars);

    let mut lowers: Vec<(i128, LinExpr)> = Vec::new();
    let mut uppers: Vec<(i128, LinExpr)> = Vec::new();
    let mut next_ineqs: Vec<LinIneq> = Vec::new();
    let mut next_seen: HashSet<LinIneq> = HashSet::with_capacity(active.len());

    for c in &active {
        if let Some(&coeff) = c.expr.coeffs.get(&var) {
            let mut rem = c.expr.clone();
            rem.coeffs.remove(&var);
            if coeff > 0 {
                let neg_rem = match rem.checked_scale(-1) {
                    Some(r) => r,
                    None => {
                        return Step::Done(SatResult::Unknown(
                            "i128 overflow negating upper bound".to_string(),
                        ))
                    }
                };
                uppers.push((coeff, neg_rem));
            } else {
                let neg_c = match coeff.checked_neg() {
                    Some(nc) => nc,
                    None => {
                        return Step::Done(SatResult::Unknown(
                            "i128 overflow negating lower coeff".to_string(),
                        ))
                    }
                };
                lowers.push((neg_c, rem));
            }
        } else if next_seen.insert(c.clone()) {
            next_ineqs.push(c.clone());
        }
    }

    for (a, r_expr) in &lowers {
        for (b, u_expr) in &uppers {
            if let Err(reason) = budget.consume_fm(1) {
                return Step::Done(SatResult::Unknown(reason));
            }
            let combined = match r_expr.checked_scale(*b).and_then(|lhs| {
                u_expr
                    .checked_scale(*a)
                    .and_then(|rhs| lhs.checked_sub(&rhs))
            }) {
                Some(e) => e,
                None => {
                    return Step::Done(SatResult::Unknown(
                        "i128 overflow in Fourier-Motzkin combination".to_string(),
                    ))
                }
            };
            let n = match (LinIneq { expr: combined }).checked_normalize() {
                Some(n) => n,
                None => {
                    return Step::Done(SatResult::Unknown(
                        "i128 overflow normalizing FM constraint".to_string(),
                    ))
                }
            };
            if n.is_trivially_false() {
                return Step::Done(SatResult::Unsat);
            }
            if !n.is_trivially_true() && !next_seen.contains(&n) {
                if next_ineqs.len() >= budget.config.max_fm_ineqs {
                    return Step::Done(SatResult::Unknown(
                        "Fourier-Motzkin inequality cap exceeded".to_string(),
                    ));
                }
                next_seen.insert(n.clone());
                next_ineqs.push(n);
            }
        }
    }

    Step::Project(
        Elimination {
            var,
            active,
            lowers,
            uppers,
            pruned_before,
            pruned_after,
            substitutions,
        },
        next_ineqs,
    )
}

fn back_substitute(
    frame: Elimination,
    mut model: BTreeMap<String, i128>,
    bb_depth: usize,
    budget: &mut SolveBudget,
) -> SatResult {
    let Elimination {
        var,
        active,
        lowers,
        uppers,
        pruned_before,
        pruned_after,
        substitutions,
    } = frame;
    let mut lb: Option<i128> = None;
    let mut ub: Option<i128> = None;
    for (a, r_expr) in &lowers {
        let rv = match r_expr.checked_eval(&model) {
            Some(v) => v,
            None => return SatResult::Unknown("i128 overflow evaluating lower bound".to_string()),
        };
        let bound = match checked_div_ceil(rv, *a) {
            Some(v) => v,
            None => return SatResult::Unknown("i128 overflow in div_ceil".to_string()),
        };
        lb = Some(lb.map_or(bound, |cur| cur.max(bound)));
    }
    for (b, u_expr) in &uppers {
        let uv = match u_expr.checked_eval(&model) {
            Some(v) => v,
            None => return SatResult::Unknown("i128 overflow evaluating upper bound".to_string()),
        };
        let bound = match checked_div_floor(uv, *b) {
            Some(v) => v,
            None => return SatResult::Unknown("i128 overflow in div_floor".to_string()),
        };
        ub = Some(ub.map_or(bound, |cur| cur.min(bound)));
    }

    let chosen = match (lb, ub) {
        (Some(l), Some(u)) => {
            if l <= u {
                if l <= 0 && 0 <= u {
                    Some(0)
                } else if l > 0 {
                    Some(l)
                } else {
                    Some(u)
                }
            } else {
                None
            }
        }
        (Some(l), None) => Some(if l <= 0 { 0 } else { l }),
        (None, Some(u)) => Some(if u >= 0 { 0 } else { u }),
        (None, None) => Some(0),
    };

    if let Some(v) = chosen {
        model.insert(var.clone(), v);
        let mut all_ok = true;
        for c in &active {
            match c.checked_satisfied_by(&model) {
                Some(true) => {}
                Some(false) => {
                    all_ok = false;
                    break;
                }
                None => {
                    return SatResult::Unknown("i128 overflow checking candidate model".to_string())
                }
            }
        }
        if all_ok {
            return match reconstruct_model(model, &pruned_after, &substitutions, &pruned_before) {
                Ok(m) => SatResult::Sat(m),
                Err(r) => SatResult::Unknown(r),
            };
        }
    }

    if bb_depth < budget.config.max_bb_depth {
        if let (Some(_l), Some(u)) = (lb, ub) {
            // Split on the unconditional integer tautology: (var <= u) ∨ (var >= u + 1).
            let u_plus_1 = match u.checked_add(1) {
                Some(v) => v,
                None => return SatResult::Unknown("i128 overflow in B&B split bound".to_string()),
            };
            let left_expr = match LinExpr::var(&var).checked_sub(&LinExpr::constant(u)) {
                Some(e) => e,
                None => return SatResult::Unknown("i128 overflow in B&B left split".to_string()),
            };
            let mut left = active.clone();
            left.push(LinIneq { expr: left_expr });
            let left_res = solve_conjunction(&left, bb_depth + 1, budget);
            if let SatResult::Sat(m) = left_res {
                return match reconstruct_model(m, &pruned_after, &substitutions, &pruned_before) {
                    Ok(full) => SatResult::Sat(full),
                    Err(r) => SatResult::Unknown(r),
                };
            }
            let right_expr = match LinExpr::constant(u_plus_1).checked_sub(&LinExpr::var(&var)) {
                Some(e) => e,
                None => return SatResult::Unknown("i128 overflow in B&B right split".to_string()),
            };
            let mut right = active;
            right.push(LinIneq { expr: right_expr });
            let right_res = solve_conjunction(&right, bb_depth + 1, budget);
            return match (left_res, right_res) {
                (_, SatResult::Sat(m)) => {
                    match reconstruct_model(m, &pruned_after, &substitutions, &pruned_before) {
                        Ok(full) => SatResult::Sat(full),
                        Err(r) => SatResult::Unknown(r),
                    }
                }
                (SatResult::Unsat, SatResult::Unsat) => SatResult::Unsat,
                (SatResult::Unknown(r), _) | (_, SatResult::Unknown(r)) => SatResult::Unknown(r),
                _ => unreachable!(),
            };
        }
    }
    // Soundness guarantee: NEVER return Unsat without complete proof!
    SatResult::Unknown("integer branch-and-bound depth exceeded".to_string())
}

fn checked_substitute_var(target: &LinExpr, var: &str, replacement: &LinExpr) -> Option<LinExpr> {
    if let Some(&coeff) = target.coeffs.get(var) {
        let mut base = target.clone();
        base.coeffs.remove(var);
        let scaled = replacement.checked_scale(coeff)?;
        base.checked_add(&scaled)
    } else {
        Some(target.clone())
    }
}

/// O(total terms) variable selection with deterministic BTreeSet tie-breaking.
fn pick_elimination_var(active: &[LinIneq], vars: &BTreeSet<String>) -> String {
    let mut stats: HashMap<&str, (usize, usize, usize)> = HashMap::with_capacity(vars.len());
    for c in active {
        for (k, &coeff) in &c.expr.coeffs {
            let entry = stats.entry(k.as_str()).or_insert((0, 0, 0));
            if coeff > 0 {
                entry.0 += 1;
            } else {
                entry.1 += 1;
            }
            if coeff != 1 && coeff != -1 {
                entry.2 += 1;
            }
        }
    }

    let mut best_var = vars.iter().next().unwrap().clone();
    let mut best_score = usize::MAX;
    for v in vars {
        let (pos, neg, non_unit) = stats.get(v.as_str()).copied().unwrap_or((0, 0, 0));
        let score = if pos == 0 || neg == 0 {
            // Pure bound: zero FM pairs generated and exact integer reconstruction.
            0
        } else {
            pos.saturating_mul(neg)
                .saturating_add(non_unit.saturating_mul(50))
        };
        if score < best_score {
            best_score = score;
            best_var = v.clone();
            if score == 0 {
                break;
            }
        }
    }
    best_var
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn var(name: &str) -> LinExpr {
        LinExpr::var(name)
    }

    fn c(val: i128) -> LinExpr {
        LinExpr::constant(val)
    }

    #[test]
    fn test_basic_implication_and_counterexample() {
        let assumptions = vec![Formula::ge(var("x"), c(5))];
        let goal = Formula::ge(var("x"), c(0));
        assert_eq!(prove_implication(&assumptions, &goal), Ok(()));

        let bad_goal = Formula::ge(var("x"), c(10));
        match prove_implication(&assumptions, &bad_goal) {
            Err(ProveErr::Counterexample(model)) => {
                assert_eq!(assumptions[0].eval(&model), Some(true));
                assert_eq!(bad_goal.eval(&model), Some(false));
            }
            other => panic!("expected counterexample, got {other:?}"),
        }
    }

    #[test]
    fn test_chvatal_gomory_gcd_unsat() {
        // 2*x == 1 has no integer solution
        let two_x = var("x").checked_scale(2).unwrap();
        assert_eq!(check_sat(&Formula::eq(two_x, c(1))), SatResult::Unsat);

        // 2*x + 2*y == 1 has no integer solution
        let sum2 = var("x")
            .checked_scale(2)
            .unwrap()
            .checked_add(&var("y").checked_scale(2).unwrap())
            .unwrap();
        assert_eq!(check_sat(&Formula::eq(sum2, c(1))), SatResult::Unsat);
    }

    #[test]
    fn test_integer_branch_and_bound_dark_shadow() {
        // 2*x - 3*y == -1, 0 <= y <= 1, x <= 0
        // Rational solution exists at y = 0, x = -0.5, but NO integer solution exists:
        //   y = 0 => 2*x == -1 (no int)
        //   y = 1 => 2*x == 2 => x == 1, violates x <= 0
        let two_x_minus_3y = var("x")
            .checked_scale(2)
            .unwrap()
            .checked_sub(&var("y").checked_scale(3).unwrap())
            .unwrap();
        let unsat_formula = Formula::And(vec![
            Formula::eq(two_x_minus_3y.clone(), c(-1)),
            Formula::ge(var("y"), c(0)),
            Formula::le(var("y"), c(1)),
            Formula::le(var("x"), c(0)),
        ]);
        assert_eq!(check_sat(&unsat_formula), SatResult::Unsat);

        // Without x <= 0, integer solution (x = 1, y = 1) exists!
        let sat_formula = Formula::And(vec![
            Formula::eq(two_x_minus_3y, c(-1)),
            Formula::ge(var("y"), c(0)),
            Formula::le(var("y"), c(1)),
        ]);
        match check_sat(&sat_formula) {
            SatResult::Sat(model) => {
                assert_eq!(sat_formula.eval(&model), Some(true));
                assert_eq!(model.get("x"), Some(&1));
                assert_eq!(model.get("y"), Some(&1));
            }
            other => panic!("expected Sat(x=1, y=1), got {other:?}"),
        }
    }

    #[test]
    fn test_dpll_or_not_and_combinations() {
        // (x == 1 || x == 2) && x != 1  =>  x == 2
        let assumptions = vec![
            Formula::Or(vec![
                Formula::eq(var("x"), c(1)),
                Formula::eq(var("x"), c(2)),
            ]),
            Formula::ne(var("x"), c(1)),
        ];
        assert_eq!(
            prove_implication(&assumptions, &Formula::eq(var("x"), c(2))),
            Ok(())
        );

        // !(x < 0 || x > 10)  =>  0 <= x <= 10
        let bounded = Formula::negation(Formula::Or(vec![
            Formula::lt(var("x"), c(0)),
            Formula::gt(var("x"), c(10)),
        ]));
        let goal = Formula::And(vec![
            Formula::ge(var("x"), c(0)),
            Formula::le(var("x"), c(10)),
        ]);
        assert_eq!(prove_implication(&[bounded], &goal), Ok(()));

        // Disjunction counterexample
        let disj = Formula::Or(vec![
            Formula::eq(var("x"), c(1)),
            Formula::eq(var("x"), c(5)),
        ]);
        let bad_goal = Formula::le(var("x"), c(2));
        match prove_implication(std::slice::from_ref(&disj), &bad_goal) {
            Err(ProveErr::Counterexample(m)) => {
                assert_eq!(disj.eval(&m), Some(true));
                assert_eq!(bad_goal.eval(&m), Some(false));
                assert_eq!(m.get("x"), Some(&5));
            }
            other => panic!("expected counterexample x=5, got {other:?}"),
        }
    }

    #[test]
    fn test_checked_i128_overflow_returns_unknown_never_unsat() {
        // 1. Overflow constructing `<` formula (i128::MAX - (-1) overflows)
        let ovf_lt = Formula::lt(c(i128::MAX), c(-1));
        assert!(matches!(ovf_lt, Formula::Unknown(_)));
        assert!(matches!(check_sat(&ovf_lt), SatResult::Unknown(_)));
        assert!(matches!(
            prove_implication(&[], &ovf_lt),
            Err(ProveErr::Unknown(_))
        ));

        // 2. Overflow normalizing i128::MIN coefficient
        let mut bad_coeffs = BTreeMap::new();
        bad_coeffs.insert("x".to_string(), i128::MIN);
        let min_coeff_formula = Formula::Le(LinExpr {
            coeffs: bad_coeffs,
            constant: 0,
        });
        assert!(matches!(
            check_sat(&min_coeff_formula),
            SatResult::Unknown(_)
        ));

        // 3. Overflow during Fourier-Motzkin combination (huge coprime coefficients)
        let big = 1_000_000_000_000_000_000_000_i128; // 10^21
        let mut c1 = BTreeMap::new();
        c1.insert("x".to_string(), big);
        c1.insert("y".to_string(), big + 1);
        let mut c2 = BTreeMap::new();
        c2.insert("x".to_string(), -(big + 3));
        c2.insert("y".to_string(), big + 5);
        let fm_ovf = Formula::And(vec![
            Formula::Le(LinExpr {
                coeffs: c1,
                constant: 0,
            }),
            Formula::Le(LinExpr {
                coeffs: c2,
                constant: 0,
            }),
        ]);
        // Must NEVER produce a false Unsat (x=0, y=0 satisfies both!)
        assert!(!matches!(check_sat(&fm_ovf), SatResult::Unsat));
    }

    #[test]
    fn test_unknown_propagation_soundness() {
        // False || Unknown must be Unknown, NEVER Unsat
        let f = Formula::Or(vec![Formula::False, Formula::Unknown("opaque".to_string())]);
        assert!(matches!(check_sat(&f), SatResult::Unknown(_)));

        // Proving an Unknown goal from consistent assumptions must return Err(Unknown), NEVER Ok
        assert!(matches!(
            prove_implication(
                &[Formula::ge(var("x"), c(0))],
                &Formula::Unknown("nonlinear".to_string())
            ),
            Err(ProveErr::Unknown(_))
        ));
    }

    #[test]
    fn test_budget_safeguards_return_unknown_never_unsat() {
        // DPLL budget safeguard on a formula with deep disjunctions
        let tiny_dpll = Solver::with_config(SolverConfig {
            dpll_budget: 2,
            ..Default::default()
        });
        let mut deep_ors = Vec::new();
        for i in 0..10 {
            let v = format!("d_{i}");
            deep_ors.push(Formula::Or(vec![
                Formula::And(vec![
                    Formula::eq(var(&v), c(0)),
                    Formula::eq(var(&v), c(1)), // contradicts in branch 1
                ]),
                Formula::ge(var(&v), c(0)),
            ]));
        }
        let res = tiny_dpll.is_satisfiable(&Formula::And(deep_ors));
        assert!(matches!(res, SatResult::Unknown(_)));

        // FM work budget safeguard on a satisfiable multi-variable chain
        let mut chain = Vec::new();
        for i in 0..30 {
            chain.push(Formula::le(
                var(&format!("v_{i}")),
                var(&format!("v_{}", i + 1)),
            ));
            chain.push(Formula::le(
                var(&format!("v_{}", i + 1)),
                var(&format!("v_{i}")),
            ));
        }
        let tiny_fm = Solver::with_config(SolverConfig {
            fm_work_budget: 3,
            ..Default::default()
        });
        assert!(matches!(
            tiny_fm.check_sat(&Formula::And(chain.clone())),
            SatResult::Unknown(_)
        ));
        assert!(matches!(
            tiny_fm.prove(&chain, &Formula::ge(var("v_30"), c(0))),
            Err(ProveErr::Unknown(_))
        ));
    }

    #[test]
    fn test_isolated_box_variable_pruning_soundness() {
        // 500 dead SSA variables with i64-like box bounds + one active constraint
        let mut fs = Vec::with_capacity(1002);
        for i in 0..500 {
            let name = format!("ssa_{i}");
            fs.push(Formula::ge(var(&name), c(i64::MIN as i128)));
            fs.push(Formula::le(var(&name), c(i64::MAX as i128)));
        }
        fs.push(Formula::eq(var("x"), c(42)));
        match check_sat(&Formula::And(fs)) {
            SatResult::Sat(model) => {
                assert_eq!(model.get("x"), Some(&42));
                assert_eq!(model.get("ssa_0"), Some(&0));
                assert_eq!(model.get("ssa_499"), Some(&0));
            }
            other => panic!("expected Sat, got {other:?}"),
        }

        // Single-variable contradiction (v >= 1 && v <= 0) must NOT be pruned away!
        let bad_box = Formula::And(vec![
            Formula::ge(var("v"), c(1)),
            Formula::le(var("v"), c(0)),
        ]);
        assert_eq!(check_sat(&bad_box), SatResult::Unsat);
    }

    #[test]
    fn test_coi_scalability_2000_background_assumptions() {
        let mut assumptions = Vec::with_capacity(2010);
        // 2,000 irrelevant background assumptions including chains and disjunctions
        for i in 0..1000 {
            let a = format!("bg_a_{i}");
            let b = format!("bg_b_{i}");
            assumptions.push(Formula::ge(var(&a), c(i as i128)));
            assumptions.push(Formula::Or(vec![
                Formula::eq(var(&b), var(&a)),
                Formula::ge(var(&b), c(0)),
            ]));
        }
        // Relevant 5-step transitive chain
        assumptions.push(Formula::eq(var("x0"), c(10)));
        assumptions.push(Formula::eq(
            var("x1"),
            var("x0").checked_add(&c(5)).unwrap(),
        ));
        assumptions.push(Formula::eq(
            var("x2"),
            var("x1").checked_add(&c(5)).unwrap(),
        ));
        assumptions.push(Formula::ge(var("x3"), var("x2")));

        let goal = Formula::ge(var("x3"), c(20));

        let start = Instant::now();
        let res = prove_implication(&assumptions, &goal);
        let elapsed = start.elapsed();

        assert_eq!(res, Ok(()));
        #[cfg(not(debug_assertions))]
        assert!(
            elapsed.as_millis() < 20,
            "COI proof with 2,000 irrelevant assumptions took {:?} (expected < 20ms)",
            elapsed
        );
        #[cfg(debug_assertions)]
        assert!(
            elapsed.as_millis() < 200,
            "COI proof in debug mode took {:?} (expected < 200ms)",
            elapsed
        );
    }

    #[test]
    fn test_coi_dead_branch_contradiction_still_proves_unreachable() {
        // Normal-sized function: contradictory assumptions on `x` disjoint from goal on `y`
        let assumptions = vec![
            Formula::eq(var("x"), c(1)),
            Formula::eq(var("x"), c(2)),
            Formula::ge(var("z"), c(0)),
        ];
        let goal = Formula::gt(var("y"), c(100));
        assert_eq!(prove_implication(&assumptions, &goal), Ok(()));

        // Explicit unreachable (`goal = Formula::False`)
        assert_eq!(prove_implication(&assumptions, &Formula::False), Ok(()));
    }

    #[test]
    fn test_coi_zero_false_unsat_on_large_context() {
        let mut assumptions = Vec::with_capacity(600);
        for i in 0..500 {
            assumptions.push(Formula::ge(var(&format!("bg_{i}")), c(0)));
        }
        assumptions.push(Formula::ge(var("target"), c(0)));

        // Unprovable goal: target >= 10.
        // Because 500 discarded assumptions exceed `coi_dead_branch_limit` (256),
        // the solver must fail closed with `ProveErr::Unknown` instead of returning
        // an unvalidated counterexample (and must NEVER return Ok(())).
        let goal = Formula::ge(var("target"), c(10));
        match prove_implication(&assumptions, &goal) {
            Err(ProveErr::Unknown(reason)) => {
                assert!(
                    reason.contains("dead-branch limit"),
                    "unexpected unknown reason: {reason}"
                );
            }
            other => panic!("expected Err(ProveErr::Unknown(_)), got {other:?}"),
        }
    }

    #[test]
    fn test_linear_equality_chain_and_dedup_scalability() {
        let mut assumptions = Vec::with_capacity(650);
        assumptions.push(Formula::eq(var("e_0"), c(0)));
        for i in 0..300 {
            let lhs = var(&format!("e_{}", i + 1));
            let rhs = var(&format!("e_{i}")).checked_add(&c(1)).unwrap();
            let eq = Formula::eq(lhs, rhs);
            // Push duplicate copy too to exercise O(N) dedup
            assumptions.push(eq.clone());
            assumptions.push(eq);
        }
        let goal = Formula::eq(var("e_300"), c(300));
        assert_eq!(prove_implication(&assumptions, &goal), Ok(()));
    }

    #[test]
    fn test_coi_unknown_assumption_and_constant_contradiction() {
        // Irrelevant Unknown assumption does not block valid proof via monotonicity
        let assumptions = vec![
            Formula::Unknown("nonlinear_unrelated".to_string()),
            Formula::ge(var("x"), c(10)),
        ];
        assert_eq!(
            prove_implication(&assumptions, &Formula::ge(var("x"), c(0))),
            Ok(())
        );
        // When goal is NOT entailed, Unknown assumption prevents false counterexample
        assert!(matches!(
            prove_implication(&assumptions, &Formula::ge(var("x"), c(20))),
            Err(ProveErr::Unknown(_))
        ));

        // Constant contradiction in a large (>256) assumption set still proves vacuously
        let mut huge = Vec::with_capacity(401);
        for i in 0..400 {
            huge.push(Formula::ge(var(&format!("u_{i}")), c(0)));
        }
        huge.push(Formula::lt(c(5), c(3))); // 5 < 3 is constant false
        assert_eq!(
            prove_implication(&huge, &Formula::eq(var("y"), c(99))),
            Ok(())
        );
    }

    #[test]
    fn test_determinism_of_counterexamples() {
        let assumptions = vec![
            Formula::ge(var("a"), c(0)),
            Formula::ge(var("b"), c(0)),
            Formula::le(var("a").checked_add(&var("b")).unwrap(), c(10)),
        ];
        let goal = Formula::ge(var("a"), c(6));
        let first = prove_implication(&assumptions, &goal);
        for _ in 0..10 {
            assert_eq!(prove_implication(&assumptions, &goal), first);
        }
    }

    #[test]
    fn test_coi_above_dead_branch_limit_never_returns_unvalidated_counterexample() {
        // Contradictory background assumptions above coi_dead_branch_limit:
        // must return Err(ProveErr::Unknown(_)), NEVER an unvalidated Counterexample!
        let solver = Solver::with_config(SolverConfig {
            coi_dead_branch_limit: 4,
            ..Default::default()
        });
        let assumptions = vec![
            Formula::eq(var("bg_bad"), c(1)),
            Formula::eq(var("bg_bad"), c(2)),
            Formula::ge(var("bg_1"), c(0)),
            Formula::ge(var("bg_2"), c(0)),
            Formula::ge(var("target"), c(0)),
        ];
        // assumptions.len() == 5 > limit (4), discarded_count > 0
        assert_eq!(
            solver.prove_implication(&assumptions, &Formula::ge(var("target"), c(10))),
            Err(ProveErr::Unknown(
                "COI discarded assumptions exceed dead-branch limit".to_string()
            ))
        );

        // Also test discarded_count > limit * 2 via a single nested And (assumptions.len() == 2 <= 4)
        let nested_bg = Formula::And(
            (0..10)
                .map(|i| Formula::ge(var(&format!("nested_{i}")), c(0)))
                .collect(),
        );
        let assumptions_nested = vec![nested_bg, Formula::ge(var("target"), c(0))];
        assert_eq!(
            solver.prove_implication(&assumptions_nested, &Formula::ge(var("target"), c(10))),
            Err(ProveErr::Unknown(
                "COI discarded assumptions exceed dead-branch limit".to_string()
            ))
        );
    }

    #[test]
    fn test_checked_normalize_strips_zero_coefficients() {
        // Only zero coefficient: 0*x + 1 <= 0 -> constant 1 <= 0 (trivially false)
        let mut only_zero = BTreeMap::new();
        only_zero.insert("x".to_string(), 0);
        let ineq = LinIneq {
            expr: LinExpr {
                coeffs: only_zero.clone(),
                constant: 1,
            },
        };
        let norm = ineq
            .checked_normalize()
            .expect("must not fail on zero coeff");
        assert!(norm.expr.coeffs.is_empty());
        assert_eq!(norm.expr.constant, 1);
        assert!(norm.is_trivially_false());

        // check_sat on manually constructed 0*x + 1 <= 0 must return Unsat (never Unknown)
        assert_eq!(
            check_sat(&Formula::Le(LinExpr {
                coeffs: only_zero,
                constant: 1,
            })),
            SatResult::Unsat
        );

        // Mixed zero + GCD > 1: 0*x + 4*y + 3 <= 0 -> y + ceil(3/4) = y + 1 <= 0
        let mut mixed_gcd = BTreeMap::new();
        mixed_gcd.insert("x".to_string(), 0);
        mixed_gcd.insert("y".to_string(), 4);
        let norm_gcd = LinIneq {
            expr: LinExpr {
                coeffs: mixed_gcd,
                constant: 3,
            },
        }
        .checked_normalize()
        .expect("must normalize mixed zero + gcd > 1");
        assert_eq!(norm_gcd.expr.coeffs.len(), 1);
        assert_eq!(norm_gcd.expr.coeffs.get("y"), Some(&1));
        assert_eq!(norm_gcd.expr.constant, 1);

        // Mixed zero + GCD == 1: 0*x + 1*y + 5 <= 0 -> y + 5 <= 0
        let mut mixed_unit = BTreeMap::new();
        mixed_unit.insert("x".to_string(), 0);
        mixed_unit.insert("y".to_string(), 1);
        let norm_unit = LinIneq {
            expr: LinExpr {
                coeffs: mixed_unit,
                constant: 5,
            },
        }
        .checked_normalize()
        .expect("must normalize mixed zero + gcd == 1");
        assert_eq!(norm_unit.expr.coeffs.len(), 1);
        assert_eq!(norm_unit.expr.coeffs.get("y"), Some(&1));
        assert_eq!(norm_unit.expr.constant, 5);
    }

    #[test]
    fn test_coi_preserves_unknown_assumption_reason() {
        // Direct Unknown assumption without discarded variable assumptions
        let assumptions = vec![
            Formula::Unknown("custom_nonlinear_reason".to_string()),
            Formula::ge(var("x"), c(0)),
        ];
        assert_eq!(
            prove_implication(&assumptions, &Formula::ge(var("x"), c(10))),
            Err(ProveErr::Unknown("custom_nonlinear_reason".to_string()))
        );

        // Unknown assumption alongside satisfiable discarded variable assumption within limit
        let assumptions_with_bg = vec![
            Formula::Unknown("custom_bg_unknown".to_string()),
            Formula::ge(var("bg"), c(0)),
            Formula::ge(var("x"), c(0)),
        ];
        assert_eq!(
            prove_implication(&assumptions_with_bg, &Formula::ge(var("x"), c(10))),
            Err(ProveErr::Unknown("custom_bg_unknown".to_string()))
        );

        // Nested var-free Unknown inside Or(False, Unknown(reason))
        let assumptions_nested = vec![
            Formula::Or(vec![
                Formula::False,
                Formula::Unknown("nested_opaque_predicate".to_string()),
            ]),
            Formula::ge(var("x"), c(0)),
        ];
        assert_eq!(
            prove_implication(&assumptions_nested, &Formula::ge(var("x"), c(10))),
            Err(ProveErr::Unknown("nested_opaque_predicate".to_string()))
        );
    }
}
