use std::collections::BTreeSet;
use std::fmt::Write;

use crate::{Formula, LinExpr};

pub const DEFAULT_LOGIC: &str = "QF_LIA";

pub fn symbol(name: &str) -> String {
    let mut content = String::from("v.");
    for ch in name.chars() {
        if ch.is_control() || matches!(ch, '|' | '\\' | '%') {
            content.push_str(&format!("%{:X};", ch as u32));
        } else {
            content.push(ch);
        }
    }
    if content.chars().all(is_simple_symbol_char) {
        content
    } else {
        format!("|{content}|")
    }
}

fn is_simple_symbol_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(ch)
}

pub(crate) fn integer(value: i128) -> String {
    if value < 0 {
        format!("(- {})", value.unsigned_abs())
    } else {
        value.to_string()
    }
}

pub fn term(e: &LinExpr) -> String {
    let mut parts: Vec<String> = e
        .coeffs
        .iter()
        .map(|(name, &coeff)| format!("(* {} {})", integer(coeff), symbol(name)))
        .collect();
    if e.constant != 0 || parts.is_empty() {
        parts.push(integer(e.constant));
    }
    if parts.len() == 1 {
        parts.remove(0)
    } else {
        format!("(+ {})", parts.join(" "))
    }
}

pub fn formula(f: &Formula) -> Option<String> {
    match f {
        Formula::True => Some("true".to_string()),
        Formula::False => Some("false".to_string()),
        Formula::Unknown(_) => None,
        Formula::Le(e) => Some(format!("(<= {} 0)", term(e))),
        Formula::And(fs) => junction("and", "true", fs),
        Formula::Or(fs) => junction("or", "false", fs),
        Formula::Not(inner) => Some(format!("(not {})", formula(inner)?)),
    }
}

fn junction(op: &str, unit: &str, fs: &[Formula]) -> Option<String> {
    let mut parts = fs.iter().map(formula).collect::<Option<Vec<_>>>()?;
    Some(match parts.len() {
        0 => unit.to_string(),
        1 => parts.remove(0),
        _ => format!("({op} {})", parts.join(" ")),
    })
}

fn valid_logic(logic: &str) -> bool {
    !logic.is_empty() && logic.chars().all(is_simple_symbol_char)
}

fn header(logic: &str, vars: &BTreeSet<String>) -> String {
    let mut out = format!("(set-logic {logic})\n");
    for name in vars {
        let _ = writeln!(out, "(declare-const {} Int)", symbol(name));
    }
    out
}

pub fn check_sat_script(f: &Formula) -> Option<String> {
    check_sat_script_with_logic(f, DEFAULT_LOGIC)
}

pub fn check_sat_script_with_logic(f: &Formula, logic: &str) -> Option<String> {
    if !valid_logic(logic) {
        return None;
    }
    let body = formula(f)?;
    let mut out = header(logic, &f.vars());
    let _ = writeln!(out, "(assert {body})\n(check-sat)");
    Some(out)
}

pub fn implication_script(assumptions: &[Formula], goal: &Formula) -> Option<String> {
    implication_script_with_logic(assumptions, goal, DEFAULT_LOGIC)
}

pub fn implication_script_with_logic(
    assumptions: &[Formula],
    goal: &Formula,
    logic: &str,
) -> Option<String> {
    implication(assumptions, goal, logic, &[])
}

pub enum Arithmetic {
    Product,
    Quotient { min: i128 },
    Remainder { min: i128 },
}

pub struct Equation {
    pub name: String,
    pub op: Arithmetic,
    pub lhs: LinExpr,
    pub rhs: LinExpr,
}

impl Arithmetic {
    pub(crate) fn expression(&self, a: &str, b: &str, otherwise: &str) -> String {
        let (min, op, negative) = match *self {
            Arithmetic::Product => return format!("(* {a} {b})"),
            Arithmetic::Quotient { min } => (min, "div", "(xor (< a 0) (< b 0))"),
            Arithmetic::Remainder { min } => (min, "mod", "(< a 0)"),
        };
        let guard = if min < 0 {
            format!(
                "(and (distinct b 0) (not (and (= a {}) (= b (- 1)))))",
                integer(min)
            )
        } else {
            "(distinct b 0)".into()
        };
        format!("(let ((a {a}) (b {b})) (ite {guard} (let ((m ({op} (ite (< a 0) (- a) a) (ite (< b 0) (- b) b)))) (ite {negative} (- m) m)) {otherwise}))")
    }
}

impl Equation {
    fn assertion(&self) -> String {
        let result = symbol(&self.name);
        let value = self
            .op
            .expression(&term(&self.lhs), &term(&self.rhs), &result);
        format!("(= {result} {value})")
    }
}

pub fn arithmetic_implication_script(
    assumptions: &[Formula],
    goal: &Formula,
    equations: &[Equation],
) -> Option<String> {
    let logic = if equations.is_empty() {
        DEFAULT_LOGIC
    } else {
        "QF_NIA"
    };
    implication(assumptions, goal, logic, equations)
}

fn implication(
    assumptions: &[Formula],
    goal: &Formula,
    logic: &str,
    equations: &[Equation],
) -> Option<String> {
    if !valid_logic(logic) {
        return None;
    }
    let mut vars = goal.vars();
    for a in assumptions {
        vars.extend(a.vars());
    }
    for eq in equations {
        vars.insert(eq.name.clone());
        vars.extend(eq.lhs.coeffs.keys().cloned());
        vars.extend(eq.rhs.coeffs.keys().cloned());
    }
    let mut out = header(logic, &vars);
    for eq in equations {
        let _ = writeln!(out, "(assert {})", eq.assertion());
    }
    for a in assumptions {
        let _ = writeln!(out, "(assert {})", formula(a)?);
    }
    let _ = writeln!(out, "(assert (not {}))\n(check-sat)", formula(goal)?);
    Some(out)
}

pub fn query_set_script(queries: &[Formula]) -> Option<String> {
    query_set_script_with_logic(queries, DEFAULT_LOGIC)
}

pub fn query_set_script_with_logic(queries: &[Formula], logic: &str) -> Option<String> {
    if !valid_logic(logic) {
        return None;
    }
    let vars = queries.iter().flat_map(|q| q.vars()).collect();
    let mut out = header(logic, &vars);
    for q in queries {
        let _ = writeln!(
            out,
            "(push 1)\n(assert {})\n(check-sat)\n(pop 1)",
            formula(q)?
        );
    }
    Some(out)
}
