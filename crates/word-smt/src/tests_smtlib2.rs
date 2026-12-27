use std::collections::{BTreeMap, BTreeSet};

use crate::fuzz::{self, Family};
use crate::smtlib2::{self, formula, symbol, term};
use crate::tests_support::*;
use crate::Formula;

#[test]
fn symbols_are_namespaced_and_quoted_only_when_required() {
    assert_eq!(symbol("x"), "v.x");
    assert_eq!(symbol("a.len"), "v.a.len");
    assert_eq!(symbol("$t12"), "v.$t12");
    assert_eq!(symbol("x#3"), "|v.x#3|");
    assert_eq!(symbol("two words"), "|v.two words|");
    assert_eq!(symbol("π"), "|v.π|");
    assert_eq!(symbol(""), "v.");
}

#[test]
fn symbol_escapes_the_characters_quoted_symbols_forbid() {
    assert_eq!(symbol("a|b"), "|v.a%7C;b|");
    assert_eq!(symbol("a\\b"), "|v.a%5C;b|");
    assert_eq!(symbol("100%"), "|v.100%25;|");
    assert_eq!(symbol("a\nb"), "|v.a%A;b|");
    assert_eq!(symbol("a |"), "|v.a %7C;|");
}

#[test]
fn symbols_are_injective_on_adversarial_names() {
    let reserved = [
        "and",
        "or",
        "not",
        "let",
        "assert",
        "true",
        "false",
        "ite",
        "Int",
        "Bool",
        "div",
        "mod",
        "abs",
        "distinct",
        "forall",
        "exists",
        "_",
        "!",
        "as",
        "par",
        "-",
        "=",
        "<=",
        "check-sat",
    ];
    let tricky = [
        "",
        "x",
        "|x|",
        "v.x",
        "x|",
        "x%7C;",
        "x\\",
        "x%5C;",
        "%",
        "%25;",
        "a b",
        "a  b",
        "a\tb",
        "a\nb",
        "a%A;b",
        "é",
        "e\u{301}",
        "(",
        ")",
        "; comment",
        "\"quoted\"",
    ];
    let mut seen = BTreeMap::new();
    for name in reserved.iter().chain(&tricky) {
        let printed = symbol(name);
        let identity = printed
            .strip_prefix('|')
            .and_then(|s| s.strip_suffix('|'))
            .unwrap_or(&printed)
            .to_string();
        assert!(identity.starts_with("v."), "{name:?} -> {printed}");
        assert!(!identity.contains(['|', '\\']), "{name:?} -> {printed}");
        if let Some(other) = seen.insert(identity, *name) {
            panic!("{other:?} and {name:?} collide as {printed}");
        }
    }
    assert_eq!(seen.len(), reserved.len() + tricky.len());
}

#[test]
fn terms_print_coefficients_constants_and_extreme_magnitudes() {
    assert_eq!(term(&c(0)), "0");
    assert_eq!(term(&c(-5)), "(- 5)");
    assert_eq!(term(&var("x")), "(* 1 v.x)");
    assert_eq!(
        term(&lin(&[("y", -3), ("x", 2)], -7)),
        "(+ (* 2 v.x) (* (- 3) v.y) (- 7))"
    );
    assert_eq!(
        term(&c(i128::MIN)),
        "(- 170141183460469231731687303715884105728)"
    );
    assert_eq!(
        term(&lin(&[("x", i128::MAX)], 0)),
        "(* 170141183460469231731687303715884105727 v.x)"
    );
}

#[test]
fn connectives_print_their_units_and_collapse_singletons() {
    let le = Formula::Le(c(1));
    assert_eq!(formula(&Formula::And(vec![])).as_deref(), Some("true"));
    assert_eq!(formula(&Formula::Or(vec![])).as_deref(), Some("false"));
    assert_eq!(
        formula(&Formula::And(vec![le.clone()])).as_deref(),
        Some("(<= 1 0)")
    );
    assert_eq!(
        formula(&Formula::negation(Formula::Or(vec![le, Formula::True]))).as_deref(),
        Some("(not (or (<= 1 0) true))")
    );
}

#[test]
fn check_sat_script_declares_sorted_variables() {
    let f = Formula::And(vec![
        Formula::le(var("z"), c(4)),
        Formula::ge(var("x#1"), var("z")),
    ]);
    assert_eq!(
        smtlib2::check_sat_script(&f).unwrap(),
        "(set-logic QF_LIA)\n\
         (declare-const |v.x#1| Int)\n\
         (declare-const v.z Int)\n\
         (assert (and (<= (+ (* 1 v.z) (- 4)) 0) (<= (+ (* (- 1) |v.x#1|) (* 1 v.z)) 0)))\n\
         (check-sat)\n"
    );
}

#[test]
fn implication_script_asserts_assumptions_and_negated_goal() {
    let assumptions = [Formula::le(var("a"), c(0)), Formula::True];
    assert_eq!(
        smtlib2::implication_script(&assumptions, &Formula::le(var("b"), c(0))).unwrap(),
        "(set-logic QF_LIA)\n\
         (declare-const v.a Int)\n\
         (declare-const v.b Int)\n\
         (assert (<= (* 1 v.a) 0))\n\
         (assert true)\n\
         (assert (not (<= (* 1 v.b) 0)))\n\
         (check-sat)\n"
    );
}

#[test]
fn query_set_script_shares_declarations_across_scoped_queries() {
    let queries = [Formula::le(var("y"), c(0)), Formula::ge(var("x"), c(2))];
    assert_eq!(
        smtlib2::query_set_script(&queries).unwrap(),
        "(set-logic QF_LIA)\n\
         (declare-const v.x Int)\n\
         (declare-const v.y Int)\n\
         (push 1)\n(assert (<= (* 1 v.y) 0))\n(check-sat)\n(pop 1)\n\
         (push 1)\n(assert (<= (+ (* (- 1) v.x) 2) 0))\n(check-sat)\n(pop 1)\n"
    );
}

#[test]
fn logic_can_be_overridden_on_every_script_kind() {
    let f = Formula::False;
    assert_eq!(
        smtlib2::check_sat_script_with_logic(&f, "ALL").unwrap(),
        "(set-logic ALL)\n(assert false)\n(check-sat)\n"
    );
    assert_eq!(
        smtlib2::implication_script_with_logic(&[], &f, "ALL").unwrap(),
        "(set-logic ALL)\n(assert (not false))\n(check-sat)\n"
    );
    assert_eq!(
        smtlib2::query_set_script_with_logic(&[], "ALL").unwrap(),
        "(set-logic ALL)\n"
    );
}

#[test]
fn unknown_anywhere_suppresses_every_export() {
    let hidden = Formula::And(vec![
        Formula::True,
        Formula::negation(Formula::Or(vec![Formula::Unknown("?".to_string())])),
    ]);
    assert_eq!(formula(&hidden), None);
    assert_eq!(smtlib2::check_sat_script(&hidden), None);
    assert_eq!(smtlib2::implication_script(&[], &hidden), None);
    assert_eq!(
        smtlib2::implication_script(std::slice::from_ref(&hidden), &Formula::True),
        None
    );
    assert_eq!(smtlib2::query_set_script(&[Formula::True, hidden]), None);
}

#[derive(Debug)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn parse(script: &str) -> Vec<Sexp> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut chars = script.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '(' => stack.push(Vec::new()),
            ')' => {
                let done = stack.pop().expect("open list");
                stack
                    .last_mut()
                    .expect("unbalanced close parenthesis")
                    .push(Sexp::List(done));
            }
            '|' => {
                let mut atom = String::new();
                loop {
                    match chars.next().expect("unterminated quoted symbol") {
                        '|' => break,
                        inner => atom.push(inner),
                    }
                }
                stack.last_mut().expect("list").push(Sexp::Atom(atom));
            }
            c if c.is_whitespace() => {}
            first => {
                let mut atom = String::from(first);
                while let Some(&next) = chars.peek() {
                    if next.is_whitespace() || "()|".contains(next) {
                        break;
                    }
                    atom.push(next);
                    chars.next();
                }
                stack.last_mut().expect("list").push(Sexp::Atom(atom));
            }
        }
    }
    assert_eq!(stack.len(), 1, "unbalanced parentheses in {script}");
    stack.remove(0)
}

fn head(list: &[Sexp]) -> &str {
    match list.first() {
        Some(Sexp::Atom(a)) => a,
        other => panic!("expected operator, got {other:?}"),
    }
}

fn int(e: &Sexp, env: &BTreeMap<String, i128>) -> i128 {
    match e {
        Sexp::Atom(a) => env
            .get(a)
            .copied()
            .unwrap_or_else(|| a.parse().unwrap_or_else(|_| panic!("undeclared {a}"))),
        Sexp::List(l) => {
            let args = l[1..].iter().map(|a| int(a, env));
            match head(l) {
                "+" => args.sum(),
                "*" => args.product(),
                "-" => {
                    assert_eq!(l.len(), 2);
                    -int(&l[1], env)
                }
                other => panic!("unexpected integer operator {other}"),
            }
        }
    }
}

fn boolean(e: &Sexp, env: &BTreeMap<String, i128>) -> bool {
    match e {
        Sexp::Atom(a) if a == "true" => true,
        Sexp::Atom(a) if a == "false" => false,
        Sexp::Atom(a) => panic!("unexpected boolean atom {a}"),
        Sexp::List(l) => match head(l) {
            "and" => l[1..].iter().all(|a| boolean(a, env)),
            "or" => l[1..].iter().any(|a| boolean(a, env)),
            "not" => !boolean(&l[1], env),
            "<=" => int(&l[1], env) <= int(&l[2], env),
            other => panic!("unexpected boolean operator {other}"),
        },
    }
}

fn split(script: &str) -> (Vec<String>, Vec<Sexp>) {
    let mut declared = Vec::new();
    let mut asserted = Vec::new();
    for command in parse(script) {
        let Sexp::List(mut l) = command else {
            panic!("top-level atom in {script}");
        };
        match head(&l) {
            "declare-const" => match &l[1] {
                Sexp::Atom(a) => declared.push(a.clone()),
                other => panic!("bad declaration {other:?}"),
            },
            "assert" => asserted.push(l.remove(1)),
            "set-logic" | "check-sat" => {}
            other => panic!("unexpected command {other}"),
        }
    }
    (declared, asserted)
}

fn atoms(e: &Sexp, out: &mut BTreeSet<String>) {
    match e {
        Sexp::Atom(a) => {
            if a.starts_with("v.") {
                out.insert(a.clone());
            }
        }
        Sexp::List(l) => l.iter().for_each(|x| atoms(x, out)),
    }
}

#[test]
fn generated_scripts_are_balanced_and_declare_exactly_what_they_use() {
    let mut exported = 0;
    for q in fuzz::generate(61, 480) {
        let f = q.formula();
        let Some(script) = smtlib2::check_sat_script(&f) else {
            continue;
        };
        let (declared, asserted) = split(&script);
        let mut used = BTreeSet::new();
        asserted.iter().for_each(|e| atoms(e, &mut used));
        let declared_set: BTreeSet<String> = declared.iter().cloned().collect();
        assert_eq!(declared.len(), declared_set.len(), "{script}");
        assert_eq!(declared_set, used, "{script}");
        assert_eq!(declared.len(), f.vars().len(), "{script}");
        exported += 1;
    }
    assert!(exported >= 300, "{exported}");
}

#[test]
fn exported_text_has_the_same_meaning_as_eval() {
    let families = [
        Family::SmallBox,
        Family::BoolMix,
        Family::CgGap,
        Family::Implication,
    ];
    let mut compared = 0;
    let mut outcomes = BTreeSet::new();
    for family in families {
        for q in fuzz::generate_family(91, family, 40) {
            let f = q.formula();
            let script = smtlib2::check_sat_script(&f).expect("no Unknown in these families");
            let (_, asserted) = split(&script);
            assert_eq!(asserted.len(), 1);
            for point in box_points(&f, -5, 5).iter().step_by(7) {
                let env = point.iter().map(|(n, &v)| (format!("v.{n}"), v)).collect();
                let expected = f.eval(point).expect("small values");
                assert_eq!(boolean(&asserted[0], &env), expected, "{point:?}\n{script}");
                outcomes.insert(expected);
            }
            compared += 1;
        }
    }
    assert!(compared >= 100, "{compared}");
    assert_eq!(outcomes.len(), 2);
}

#[test]
fn signed_arithmetic_equations_leave_traps_unconstrained() {
    use smtlib2::{arithmetic_implication_script, Arithmetic, Equation};
    use std::io::Write;
    use std::process::{Command, Stdio};

    let Some(z3) = std::env::var_os("Z3") else {
        return;
    };
    let equations = [
        ("p", Arithmetic::Product),
        ("q", Arithmetic::Quotient { min: -128 }),
        ("r", Arithmetic::Remainder { min: -128 }),
    ]
    .map(|(name, op)| Equation {
        name: name.into(),
        op,
        lhs: var("x"),
        rhs: var("y"),
    });
    let mut input = String::new();
    let mut expected = String::new();
    for (x, y) in [
        (7, 3),
        (-7, 3),
        (7, -3),
        (-7, -3),
        (-2, 3),
        (7, 0),
        (-128, -1),
    ] {
        let facts = [Formula::eq(var("x"), c(x)), Formula::eq(var("y"), c(y))];
        let defined = y != 0 && (x, y) != (-128, -1);
        let result = Formula::And(vec![
            Formula::eq(var("p"), c(x * y)),
            Formula::eq(var("q"), c(if defined { x / y } else { 0 })),
            Formula::eq(var("r"), c(if defined { x % y } else { 0 })),
        ]);
        for goal in [result.clone(), Formula::negation(result)] {
            input.push_str(&arithmetic_implication_script(&facts, &goal, &equations).unwrap());
            input.push_str("(reset)\n");
        }
        expected.push_str(if defined {
            "unsat\nsat\n"
        } else {
            "sat\nsat\n"
        });
    }
    let mut child = Command::new(z3)
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let actual = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{actual}");
    assert_eq!(actual, expected);
}
