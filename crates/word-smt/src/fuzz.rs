use std::collections::BTreeMap;
use std::fmt::Write;

use crate::{smtlib2, Formula, LinExpr, ProveErr, SatResult, Solver};

pub mod theory;

#[derive(Debug, Clone)]
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range_i128(&mut self, lo: i128, hi: i128) -> i128 {
        let (lo, hi) = (lo.min(hi), lo.max(hi));
        let raw = (u128::from(self.next_u64()) << 64) | u128::from(self.next_u64());
        match (hi.wrapping_sub(lo) as u128).checked_add(1) {
            Some(width) => lo.wrapping_add((raw % width) as i128),
            None => raw as i128,
        }
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[(self.next_u64() % items.len() as u64) as usize]
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.next_u64() % 100 < percent
    }

    fn count(&mut self, lo: usize, hi: usize) -> usize {
        self.range_i128(lo as i128, hi as i128) as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    LinConj,
    BoolMix,
    SmallBox,
    CgGap,
    BranchBound,
    FmChain,
    Boundary,
    Implication,
}

impl Family {
    pub const ALL: &[Family] = &[
        Family::LinConj,
        Family::BoolMix,
        Family::SmallBox,
        Family::CgGap,
        Family::BranchBound,
        Family::FmChain,
        Family::Boundary,
        Family::Implication,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Family::LinConj => "lin_conj",
            Family::BoolMix => "bool_mix",
            Family::SmallBox => "small_box",
            Family::CgGap => "cg_gap",
            Family::BranchBound => "branch_bound",
            Family::FmChain => "fm_chain",
            Family::Boundary => "boundary",
            Family::Implication => "implication",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|f| f.name() == name)
    }
}

#[derive(Debug, Clone)]
pub struct Query {
    pub id: u64,
    pub family: Family,
    pub assumptions: Vec<Formula>,
    pub goal: Option<Formula>,
}

impl Query {
    pub fn formula(&self) -> Formula {
        let mut parts = self.assumptions.clone();
        if let Some(goal) = &self.goal {
            parts.push(Formula::negation(goal.clone()));
        }
        Formula::And(parts)
    }

    pub fn kind(&self) -> &'static str {
        if self.goal.is_some() {
            "implication"
        } else {
            "check_sat"
        }
    }
}

pub fn run(q: &Query) -> SatResult {
    run_with(&Solver::default(), q)
}

pub fn run_with(solver: &Solver, q: &Query) -> SatResult {
    match &q.goal {
        None => solver.check_sat(&q.formula()),
        Some(goal) => match solver.prove_implication(&q.assumptions, goal) {
            Ok(()) => SatResult::Unsat,
            Err(ProveErr::Counterexample(model)) => SatResult::Sat(model),
            Err(ProveErr::Unknown(reason)) => SatResult::Unknown(reason),
        },
    }
}

fn query_rng(seed: u64, id: u64) -> Rng {
    let base = Rng::new(seed).next_u64();
    Rng::new(base ^ id.wrapping_mul(0xD1B5_4A32_D192_ED03))
}

pub fn query(seed: u64, id: u64) -> Query {
    let mut rng = query_rng(seed, id);
    let family = Family::ALL[(id % Family::ALL.len() as u64) as usize];
    let mut goal = None;
    let assumptions = match family {
        Family::LinConj => lin_conj(&mut rng),
        Family::BoolMix => bool_mix(&mut rng),
        Family::SmallBox => small_box(&mut rng),
        Family::CgGap => cg_gap(&mut rng),
        Family::BranchBound => branch_bound(&mut rng),
        Family::FmChain => fm_chain(&mut rng),
        Family::Boundary => boundary(&mut rng),
        Family::Implication => {
            let (assumptions, conclusion) = implication(&mut rng);
            goal = Some(conclusion);
            assumptions
        }
    };
    Query {
        id,
        family,
        assumptions,
        goal,
    }
}

pub fn generate(seed: u64, count: usize) -> Vec<Query> {
    (0..count as u64).map(|id| query(seed, id)).collect()
}

pub fn generate_family(seed: u64, family: Family, count: usize) -> Vec<Query> {
    let stride = Family::ALL.len() as u64;
    let offset = Family::ALL.iter().position(|&f| f == family).unwrap_or(0) as u64;
    (0..count as u64)
        .map(|k| query(seed, k * stride + offset))
        .collect()
}

const SMALL_VARS: [&str; 3] = ["x", "y", "z"];

fn linear(terms: &[(&str, i128)], constant: i128) -> LinExpr {
    let mut e = LinExpr::constant(constant);
    for &(name, coeff) in terms {
        if coeff != 0 {
            e.coeffs.insert(name.to_string(), coeff);
        }
    }
    e
}

fn var(name: &str) -> LinExpr {
    LinExpr::var(name)
}

fn num(value: i128) -> LinExpr {
    LinExpr::constant(value)
}

fn random_linear(rng: &mut Rng, vars: &[&str], coeff: i128, constant: i128) -> LinExpr {
    let mut terms: Vec<(&str, i128)> = vars
        .iter()
        .map(|&v| (v, rng.range_i128(-coeff, coeff)))
        .collect();
    if terms.iter().all(|&(_, c)| c == 0) {
        let slot = rng.count(0, terms.len() - 1);
        terms[slot].1 = if rng.chance(50) { 1 } else { -1 };
    }
    linear(&terms, rng.range_i128(-constant, constant))
}

fn random_atom(rng: &mut Rng, vars: &[&str], coeff: i128, constant: i128) -> Formula {
    let lhs = random_linear(rng, vars, coeff, constant);
    match rng.count(0, 7) {
        0 => Formula::eq(lhs, num(0)),
        1 => Formula::ne(lhs, num(0)),
        2 => Formula::lt(lhs, num(0)),
        3 => Formula::gt(lhs, num(0)),
        4 => Formula::ge(lhs, num(0)),
        _ => Formula::Le(lhs),
    }
}

fn lin_conj(rng: &mut Rng) -> Vec<Formula> {
    let vars = &SMALL_VARS[..rng.count(2, 3)];
    (0..rng.count(2, 4))
        .map(|_| random_atom(rng, vars, 4, 8))
        .collect()
}

fn random_tree(rng: &mut Rng, vars: &[&str], depth: usize) -> Formula {
    if depth == 0 || rng.chance(30) {
        return random_atom(rng, vars, 3, 6);
    }
    match rng.count(0, 2) {
        0 => Formula::And(random_children(rng, vars, depth)),
        1 => Formula::Or(random_children(rng, vars, depth)),
        _ => Formula::negation(random_tree(rng, vars, depth - 1)),
    }
}

fn random_children(rng: &mut Rng, vars: &[&str], depth: usize) -> Vec<Formula> {
    (0..rng.count(2, 3))
        .map(|_| random_tree(rng, vars, depth - 1))
        .collect()
}

fn bool_mix(rng: &mut Rng) -> Vec<Formula> {
    let vars = &SMALL_VARS[..rng.count(2, 3)];
    (0..rng.count(1, 2))
        .map(|_| random_tree(rng, vars, 3))
        .collect()
}

fn boxed(vars: &[&str], lo: i128, hi: i128) -> Vec<Formula> {
    vars.iter()
        .flat_map(|&v| [Formula::ge(var(v), num(lo)), Formula::le(var(v), num(hi))])
        .collect()
}

fn small_box(rng: &mut Rng) -> Vec<Formula> {
    let vars = &SMALL_VARS[..rng.count(2, 3)];
    let mut out = boxed(vars, -5, 5);
    for _ in 0..rng.count(1, 3) {
        let extra = match rng.count(0, 5) {
            0 => Formula::Or(vec![
                random_atom(rng, vars, 6, 20),
                random_atom(rng, vars, 6, 20),
            ]),
            1 => {
                let k = rng.range_i128(2, 4);
                let terms: Vec<(&str, i128)> = vars
                    .iter()
                    .map(|&v| (v, k * rng.range_i128(-2, 2)))
                    .collect();
                let rhs = k * rng.range_i128(-3, 3) + rng.range_i128(0, 1);
                Formula::eq(linear(&terms, 0), num(rhs))
            }
            _ => random_atom(rng, vars, 6, 20),
        };
        out.push(extra);
    }
    out
}

fn cg_gap(rng: &mut Rng) -> Vec<Formula> {
    let k = rng.range_i128(2, 9);
    let m = rng.range_i128(-20, 20);
    let residue = rng.range_i128(1, k - 1);
    let feasible = rng.chance(35);
    let offset = if feasible { 0 } else { residue };
    let shift = rng.range_i128(-50, 50);
    match rng.count(0, 4) {
        0 => vec![Formula::eq(
            linear(&[("x", k)], shift),
            num(k * m + offset + shift),
        )],
        1 => vec![Formula::eq(
            linear(&[("x", k), ("y", k)], shift),
            num(k * m + offset + shift),
        )],
        2 => {
            let lo = k * m + if feasible { 0 } else { 1 };
            let hi = k * m + k - 1;
            vec![
                Formula::ge(linear(&[("x", k)], shift), num(lo + shift)),
                Formula::le(linear(&[("x", k)], shift), num(hi + shift)),
            ]
        }
        3 => {
            let a = *rng.pick(&[-3, -2, -1, 1, 2, 3]);
            let b = *rng.pick(&[-3, -2, -1, 1, 2, 3]);
            let mut out = boxed(&["x", "y"], -30, 30);
            out.push(Formula::eq(
                linear(&[("x", k * a), ("y", k * b)], 0),
                num(k * a * m.rem_euclid(5) + offset),
            ));
            out
        }
        _ => {
            let sum = linear(&[("x", k), ("y", -k)], 0);
            vec![
                Formula::ge(sum.clone(), num(k * m + offset)),
                Formula::le(sum, num(k * m + offset)),
                Formula::ge(var("y"), num(shift)),
            ]
        }
    }
}

fn branch_bound(rng: &mut Rng) -> Vec<Formula> {
    let bound = rng.range_i128(4, 12);
    match rng.count(0, 3) {
        0 => {
            let a = rng.range_i128(2, 7);
            let b = rng.range_i128(2, 7);
            let mut out = boxed(&["x", "y"], 0, bound);
            out.push(Formula::eq(
                linear(&[("x", a), ("y", -b)], 0),
                num(rng.range_i128(-12, 12)),
            ));
            out
        }
        1 => {
            let a = rng.range_i128(2, 7);
            let b = rng.range_i128(2, 7);
            let lo = rng.range_i128(-10, 10);
            let strip = linear(&[("x", a), ("y", -b)], 0);
            let mut out = boxed(&["x", "y"], 0, bound);
            out.push(Formula::ge(strip.clone(), num(lo)));
            out.push(Formula::le(strip, num(lo + rng.range_i128(0, 2))));
            out
        }
        2 => {
            let mut out = boxed(&["x", "y", "z"], -bound, bound);
            out.push(Formula::eq(
                var("x"),
                linear(&[("y", 2)], rng.range_i128(0, 1)),
            ));
            out.push(Formula::eq(
                var("x"),
                linear(&[("z", rng.range_i128(2, 3))], 0),
            ));
            out.push(Formula::ge(var("x"), num(rng.range_i128(-8, 8))));
            out
        }
        _ => {
            let a = rng.range_i128(2, 5);
            let b = rng.range_i128(2, 5);
            let c = rng.range_i128(2, 5);
            let mut out = boxed(&["x", "y", "z"], 0, rng.range_i128(2, 5));
            out.push(Formula::eq(
                linear(&[("x", a), ("y", b), ("z", -c)], 0),
                num(rng.range_i128(-6, 14)),
            ));
            out
        }
    }
}

fn fm_chain(rng: &mut Rng) -> Vec<Formula> {
    let n = rng.count(4, 8);
    let names: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
    let (first, last) = (names[0].as_str(), names[n - 1].as_str());
    let mut out = Vec::new();
    if rng.chance(50) {
        let mut required = 0;
        for pair in names.windows(2) {
            let (lo, hi) = (var(&pair[0]), var(&pair[1]));
            if rng.chance(60) {
                out.push(Formula::lt(lo, hi));
                required += 1;
            } else {
                out.push(Formula::le(lo, hi));
            }
        }
        let k = required + rng.range_i128(-2, 2);
        out.push(Formula::le(var(last), linear(&[(first, 1)], k)));
    } else {
        let mut total = 0;
        for pair in names.windows(2) {
            let w = rng.range_i128(-3, 3);
            total += w;
            let diff = linear(&[(pair[1].as_str(), 1), (pair[0].as_str(), -1)], 0);
            out.push(Formula::ge(diff, num(w)));
        }
        let closing = -total + rng.range_i128(-2, 2);
        let diff = linear(&[(first, 1), (last, -1)], 0);
        out.push(Formula::ge(diff, num(closing)));
    }
    out
}

fn boundary(rng: &mut Rng) -> Vec<Formula> {
    const MAX64: i128 = i64::MAX as i128;
    const MIN64: i128 = i64::MIN as i128;
    let edges = [
        MIN64,
        MIN64 + 1,
        MAX64,
        MAX64 - 1,
        1 << 62,
        -(1 << 62),
        1 << 63,
        -(1 << 63) - 1,
        u64::MAX as i128,
    ];
    let c = *rng.pick(&edges);
    let (x, y) = (var("x"), var("y"));
    match rng.count(0, 8) {
        0 => vec![
            Formula::ge(x.clone(), num(c)),
            Formula::le(x, num(c + rng.range_i128(-1, 1))),
        ],
        1 => vec![
            Formula::gt(x.clone(), num(c)),
            Formula::lt(x, num(c + rng.range_i128(1, 2))),
        ],
        2 => {
            let k = rng.range_i128(2, 7);
            vec![Formula::eq(linear(&[("x", k)], 0), num(c))]
        }
        3 => {
            let slack = rng.range_i128(-1, 0);
            vec![
                Formula::ge(x.clone(), num(c)),
                Formula::ge(y.clone(), num(c)),
                Formula::le(linear(&[("x", 1), ("y", 1)], 0), num(2 * c + slack)),
            ]
        }
        4 => {
            let k = *rng.pick(&[MAX64, 1 << 62, 1 << 100, i128::MAX, i128::MAX - 1]);
            vec![
                Formula::Le(linear(&[("x", -k), ("y", -k)], 1)),
                Formula::le(x, num(rng.range_i128(-2, 3))),
                Formula::le(y, num(rng.range_i128(-2, 3))),
            ]
        }
        5 => {
            let a = *rng.pick(&[(1_i128 << 70) + 1, (1 << 90) + 1, (1 << 126) + 1]);
            let b = *rng.pick(&[(1_i128 << 70) - 1, (1 << 90) - 1, (1 << 126) - 1]);
            vec![
                Formula::Le(linear(&[("x", a), ("y", -3)], rng.range_i128(-5, 5))),
                Formula::Le(linear(&[("x", -b), ("z", 5)], rng.range_i128(-5, 5))),
                Formula::ge(y, num(rng.range_i128(-3, 3))),
                Formula::ge(var("z"), num(rng.range_i128(-3, 3))),
            ]
        }
        6 => {
            let extreme = *rng.pick(&[i128::MIN, i128::MIN + 1, i128::MAX, i128::MAX - 1]);
            if rng.chance(50) {
                vec![Formula::Le(linear(&[("x", 1)], extreme))]
            } else {
                vec![
                    Formula::Le(linear(&[("x", -1)], extreme)),
                    Formula::le(x, num(rng.range_i128(-5, 5))),
                ]
            }
        }
        7 => {
            let big = 1_i128 << rng.range_i128(62, 64);
            vec![
                Formula::eq(linear(&[("x", big), ("y", -1)], 0), num(0)),
                Formula::eq(linear(&[("y", big), ("z", -1)], 0), num(0)),
                Formula::ge(x.clone(), num(rng.range_i128(0, 3))),
                Formula::le(x, num(rng.range_i128(0, 3))),
            ]
        }
        _ => {
            let k = *rng.pick(&[MAX64, MAX64 - 1, 1 << 62]);
            vec![
                Formula::eq(
                    linear(&[("x", k), ("y", k)], 0),
                    num(k + rng.range_i128(0, 1)),
                ),
                Formula::ge(x, num(0)),
                Formula::ge(y, num(0)),
            ]
        }
    }
}

fn implication(rng: &mut Rng) -> (Vec<Formula>, Formula) {
    let vars = &SMALL_VARS[..rng.count(2, 3)];
    let premises: Vec<LinExpr> = (0..rng.count(1, 3))
        .map(|_| random_linear(rng, vars, 3, 8))
        .collect();
    let mut assumptions: Vec<Formula> = premises.iter().cloned().map(Formula::Le).collect();
    if rng.chance(50) {
        assumptions.extend(boxed(&vars[..1], -5, 5));
    }
    if rng.chance(30) {
        assumptions.push(Formula::le(var("w"), num(rng.range_i128(-4, 4))));
        assumptions.push(Formula::ge(var("w"), num(rng.range_i128(-4, 4))));
    }
    let goal = if rng.chance(55) {
        let mut combined = num(-rng.range_i128(0, 2));
        for p in &premises {
            let weight = rng.range_i128(0, 2);
            if let Some(next) = p
                .checked_scale(weight)
                .and_then(|s| combined.checked_add(&s))
            {
                combined = next;
            }
        }
        if rng.chance(20) {
            combined.constant += 3;
        }
        Formula::Le(combined)
    } else {
        random_atom(rng, vars, 3, 8)
    };
    (assumptions, goal)
}

fn push_json_string(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_model(out: &mut String, vars: &[String], model: &BTreeMap<String, i128>) {
    out.push('{');
    for (i, name) in vars.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_string(out, name);
        let _ = write!(out, ":{}", model.get(name).copied().unwrap_or(0));
    }
    out.push('}');
}

pub fn json_line(q: &Query, result: &SatResult) -> String {
    let formula = q.formula();
    let vars: Vec<String> = formula.vars().into_iter().collect();
    let mut out = format!(
        "{{\"id\":{},\"family\":\"{}\",\"kind\":\"{}\",\"vars\":[",
        q.id,
        q.family.name(),
        q.kind()
    );
    for (i, name) in vars.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_string(&mut out, name);
    }
    out.push_str("],\"smtlib2\":");
    match smtlib2::check_sat_script(&formula) {
        Some(script) => push_json_string(&mut out, &script),
        None => out.push_str("null"),
    }
    let verdict = match result {
        SatResult::Sat(_) => "sat",
        SatResult::Unsat => "unsat",
        SatResult::Unknown(_) => "unknown",
    };
    let _ = write!(out, ",\"result\":\"{verdict}\",\"model\":");
    match result {
        SatResult::Sat(model) => push_model(&mut out, &vars, model),
        _ => out.push_str("null"),
    }
    out.push_str(",\"reason\":");
    match result {
        SatResult::Unknown(reason) => push_json_string(&mut out, reason),
        _ => out.push_str("null"),
    }
    out.push('}');
    out
}
