use super::*;
use std::io::Write;
use std::process::{Command, Stdio};
use word_smt::bounded::Range as Bounds;

fn check(facts: &Facts, theory: &Theory, goal: Formula, expected: &str) {
    let query = facts
        .terms
        .borrow()
        .implication_script(facts, &Default::default(), &goal, theory)
        .unwrap();
    let Some(z3) = std::env::var_os("Z3") else {
        return;
    };
    let mut child = Command::new(z3)
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(query.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{query}\n{out:?}"
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        expected,
        "{query}"
    );
}

fn range(upper: LinExpr) -> Bounds {
    Bounds {
        lower: LinExpr::constant(0),
        upper,
        inclusive: false,
    }
}

#[test]
fn nested_scopes_keep_array_and_scalar_sorts_separate() {
    let mut t = Theory::default();
    let facts = Facts::default();
    let name = "|a) (check-sat);\n\\";
    let i = t.binder();
    let j = t.binder();
    let x = LinExpr::var(&i);
    let y = LinExpr::var(&j);
    let p = LinExpr::var(name);
    let product = "square";
    facts.terms.borrow_mut().define(
        product,
        Term::Binary {
            op: BinOp::Mul,
            lhs: x.clone(),
            rhs: x.clone(),
            ty: Type::I64,
        },
    );
    let stored = t.store(name, x.clone(), LinExpr::var(product));
    let repeated = t.repeat(p.clone());
    let joined = t.ite(Formula::eq(x.clone(), y.clone()), &stored, &repeated);
    let read = t.select(&joined, y.clone());
    let upper = x.checked_add(&LinExpr::constant(1)).unwrap();
    let body = Formula::And(vec![Formula::eq(x.clone(), y), Formula::ge(read, x)]);
    let inner = t.quantify(false, j, range(upper), body);
    let goal = t.quantify(true, i, range(LinExpr::constant(10)), inner);
    check(&facts, &t, goal.clone(), "unsat");
    check(&facts, &t, Formula::negation(goal), "sat");
}

#[test]
fn vectors_keep_their_tail_and_store_guards() {
    let mut t = Theory::default();
    let x = LinExpr::var("x");
    let c = LinExpr::constant;
    let v = t.vector(vec![c(8), c(-3), x.clone()]);
    let original = t.select(&v, c(3));
    let written = t.store(&v, x.clone(), c(7));
    let read = t.select(&written, c(1));
    let mut facts = Facts::default();
    check(&facts, &t, Formula::eq(original, c(0)), "sat");
    check(&facts, &t, Formula::eq(read.clone(), c(-3)), "sat");
    facts.push(Formula::ne(x, c(1)));
    check(&facts, &t, Formula::eq(read, c(-3)), "unsat");
}

#[test]
fn signed_operator_results_are_unconstrained_at_traps() {
    let t = Theory::default();
    let c = LinExpr::constant;
    for (x, y) in [(-128, -1), (-7, 3), (7, -3), (-7, -3), (1, 0)] {
        for op in [BinOp::Div, BinOp::Mod] {
            let facts = Facts::default();
            facts.terms.borrow_mut().define(
                "value",
                Term::Binary {
                    op,
                    lhs: c(x),
                    rhs: c(y),
                    ty: Type::I8,
                },
            );
            let result = apply(op, x, y, &Type::I8);
            let goal = Formula::eq(LinExpr::var("value"), c(result.unwrap_or_default()));
            check(
                &facts,
                &t,
                goal.clone(),
                if result.is_some() { "unsat" } else { "sat" },
            );
            check(&facts, &t, Formula::negation(goal), "sat");
        }
    }
}

#[test]
fn cycles_and_sort_mismatches_are_rejected() {
    let mut t = Theory::default();
    let facts = Facts::default();
    let mut terms = facts.terms.borrow_mut();
    terms.define(
        "ill_typed",
        Term::Binary {
            op: BinOp::Mul,
            lhs: LinExpr::constant(1),
            rhs: LinExpr::constant(1),
            ty: Type::Bool,
        },
    );
    terms.define("a#1", Term::Linear(LinExpr::var("b#1")));
    terms.define("b#1", Term::Linear(LinExpr::var("a#1")));
    let i = t.binder();
    let Formula::Le(q) = t.quantify(true, i, range(LinExpr::constant(2)), Formula::True) else {
        panic!()
    };
    for goal in [
        Formula::Le(LinExpr::var("a#1")),
        Formula::Le(LinExpr::var("ill_typed")),
        Formula::Le(LinExpr::var(t.scalar())),
        Formula::Le(q.checked_scale(-1).unwrap()),
        Formula::Unknown("missing".into()),
    ] {
        assert!(terms
            .implication_script(&facts, &Default::default(), &goal, &t)
            .is_none());
    }
}

#[test]
fn quantified_witness_requires_a_complete_entry_replay() {
    use word_ast::ast::{Ownership, Span};
    use word_smt::ProveErr;
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let name = "a.$cells";
    let mut facts = Facts::default();
    let i = t.binder();
    let entry = t.select(name, LinExpr::var(&i));
    facts.push(t.quantify(true, i, range(c(3)), Formula::eq(entry, c(0))));
    let updated = t.store(name, c(1), c(9));
    let j = t.binder();
    let read = t.select(&updated, LinExpr::var(&j));
    let goal = t.quantify(true, j, range(c(3)), Formula::eq(read, c(0)));
    let result = t.prove(&facts.to_vec(), &goal, Default::default());
    let Err(ProveErr::Counterexample(mut model)) = result else {
        panic!("{result:?}")
    };
    let params = [Param {
        name: "a".into(),
        ownership: Ownership::Inout,
        ty: Type::Array(Box::new(Type::U8), 3),
        refinement: None,
        span: Span::new(1, 1),
    }];
    let classify = |model: &Model| {
        replay_with_theory(
            Candidate {
                terms: &facts.terms.borrow(),
                params: &params,
                model,
                facts: &facts,
                ranges: &[],
                guards: &[],
                goal: &goal,
            },
            &t,
        )
    };
    let WitnessClass::Real(real) = classify(&model) else {
        panic!("{model:?}")
    };
    for k in 0..3 {
        assert_eq!(real[&format!("a.[{k}]")], 0);
    }
    model.insert(cell_name(name, 2), 5);
    assert_eq!(classify(&model), WitnessClass::Unconfirmed);
}

#[test]
fn only_index_dependent_opaque_operations_block_ground_instances() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let i = t.binder();
    let read = t.select("a", LinExpr::var(&i));
    for (dependent, lhs) in [(false, LinExpr::var("x")), (true, read.clone())] {
        let mut facts = Facts::default();
        let name = t.scalar();
        facts.terms.borrow_mut().define(
            &name,
            Term::Binary {
                op: BinOp::BitOr,
                lhs,
                rhs: c(1),
                ty: Type::I64,
            },
        );
        let body = Formula::le(read.clone(), LinExpr::var(&name));
        facts.push(t.quantify(true, i.clone(), range(c(8)), body));
        let goal = Formula::le(t.select("a", c(4)), LinExpr::var(&name));
        let result =
            crate::prove::bounded(&facts, &Default::default(), &goal, Default::default(), &t)
                .unwrap();
        if dependent {
            assert!(matches!(result, Err(word_smt::ProveErr::Unknown(_))));
        } else {
            assert_eq!(result, Ok(()));
        }
    }
}

fn replay_array(t: &Theory, facts: &Facts, goal: &Formula, model: &Model) -> WitnessClass {
    use word_ast::ast::{Ownership, Span};
    let params = [Param {
        name: "a".into(),
        ownership: Ownership::View,
        ty: Type::Array(Box::new(Type::U8), 5),
        refinement: None,
        span: Span::new(1, 1),
    }];
    replay_with_theory(
        Candidate {
            model,
            terms: &facts.terms.borrow(),
            params: &params,
            facts,
            ranges: &[],
            guards: &[],
            goal,
        },
        t,
    )
}

#[test]
fn replay_recomputes_scalar_loads_from_the_selected_store_version() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let initial = t.repeat(c(7));
    let updated = t.store(&initial, c(1), c(9));
    let mut facts = Facts::default();
    let index = LinExpr::var("i");
    let read = t.select(&updated, index);
    let load = LinExpr::var("load#1");
    facts.terms.borrow_mut().define("i", Term::Input);
    facts.terms.borrow_mut().issue("load#1");
    facts
        .terms
        .borrow_mut()
        .record_load("load#1", &read, c(3), &Type::U8);
    facts.push(Formula::eq(load.clone(), read));
    let goal = Formula::eq(load, c(9));
    let mut model = Model::from([("i".into(), 2), ("load#1".into(), 9)]);
    let WitnessClass::Real(real) = replay_array(&t, &facts, &goal, &model) else {
        panic!("expected a replayed load");
    };
    assert_eq!(real["load#1"], 7);
    model.insert("load#1".into(), 7);
    for i in [-1, 1, 3] {
        model.insert("i".into(), i);
        assert_eq!(
            replay_array(&t, &facts, &goal, &model),
            WitnessClass::Unconfirmed
        );
    }
}

#[test]
fn replay_rejects_missing_or_invalid_scalar_cell_bindings() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let facts = Facts::default();
    let read = t.select("a.$cells", c(0));
    let goal = Formula::eq(LinExpr::var("load"), c(1));
    facts.terms.borrow_mut().issue("load");
    facts
        .terms
        .borrow_mut()
        .record_load("load", &read, c(5), &Type::U8);
    let mut model = Model::from([("load".into(), 0)]);
    let replay = |model: &Model| replay_array(&t, &facts, &goal, model);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
    model.insert(cell_default_name("a.$cells"), 0);
    assert!(matches!(replay(&model), WitnessClass::Real(_)));
    model.insert(cell_name("a.$cells", 0), 256);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
}

#[test]
fn replay_requires_typed_loop_cells_without_projecting_them_to_inputs() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let facts = Facts::default();
    let version = "a.$cells#2";
    let read = t.select(version, c(1));
    let goal = Formula::eq(read, c(1));
    let key = cell_name(version, 1);
    let mut model = Model::from([
        (key.clone(), 0),
        (cell_name("a.$cells", 1), 1),
        ("n".into(), 2),
    ]);
    let replay = |model: &Model| replay_array(&t, &facts, &goal, model);
    facts.terms.borrow_mut().issue(version);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
    facts.terms.borrow_mut().define("n", Term::Input);
    facts
        .terms
        .borrow_mut()
        .record_loop_cells(version, &Type::Bool, LinExpr::var("n"));
    assert!(matches!(replay(&model), WitnessClass::Loop(_)));
    model.insert("n".into(), 1);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
    model.insert("n".into(), 2);
    model.insert(key.clone(), 2);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
    model.remove(&key);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
}

#[test]
fn replay_completes_sparse_entry_reads_before_reporting_a_witness() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let mut facts = Facts::default();
    let i = t.binder();
    let x = LinExpr::var(&i);
    let read = t.select("a.$cells", c(4).checked_sub(&x).unwrap());
    let entry = Formula::eq(read, x.checked_add(&c(1)).unwrap());
    facts.push(t.quantify(true, i, range(c(5)), entry));
    let selected = t.select("a.$cells", c(2));
    let goal = Formula::eq(selected, c(0));
    let outcome = t.prove(&facts.to_vec(), &goal, Default::default());
    let Err(word_smt::ProveErr::Counterexample(mut model)) = outcome else {
        panic!("{outcome:?}");
    };
    let replay = |model: &Model| replay_array(&t, &facts, &goal, model);
    let WitnessClass::Real(real) = replay(&model) else {
        panic!("{model:?}");
    };
    for k in 0..5 {
        assert_eq!(real[&format!("a.[{k}]")], 5 - k);
    }
    model.insert(cell_name("a.$cells", 1), 256);
    assert_eq!(replay(&model), WitnessClass::Unconfirmed);
}

#[test]
fn replay_recomputes_bound_products_for_each_array_index() {
    let mut t = Theory::default();
    let facts = Facts::default();
    let i = t.binder();
    let x = LinExpr::var(&i);
    let square = t.scalar();
    facts.terms.borrow_mut().define(
        &square,
        Term::Binary {
            op: BinOp::Mul,
            lhs: x.clone(),
            rhs: x.clone(),
            ty: Type::I64,
        },
    );
    let read = t.select("a.$cells", x);
    let body = Formula::le(read, LinExpr::var(&square));
    let goal = t.quantify(true, i, range(LinExpr::constant(4)), body);
    let classify = |value, forged| {
        let model = Model::from([(cell_name("a.$cells", 2), value), (square.clone(), forged)]);
        replay_array(&t, &facts, &goal, &model)
    };
    assert_eq!(classify(4, -1), WitnessClass::Unconfirmed);
    let WitnessClass::Real(real) = classify(5, 100) else {
        panic!("missing witness")
    };
    assert_eq!(real["a.[2]"], 5);
}

#[test]
fn replay_uses_checked_defaults_and_explicit_cells_for_aliased_reads() {
    let mut t = Theory::default();
    let c = LinExpr::constant;
    let mut facts = Facts::default();
    facts
        .terms
        .borrow_mut()
        .record_element("alias", "a", c(2), c(5));
    facts.push(Formula::eq(LinExpr::var("alias"), c(9)));
    let read = t.select("a.$cells", c(2));
    let other = t.select("a.$cells", c(3));
    let goal = Formula::eq(read, other);
    let mut model = Model::from([(cell_name("a.$cells", 2), 9)]);
    for default in [9, -1, 256, 7] {
        model.insert(cell_default_name("a.$cells"), default);
        let result = replay_array(&t, &facts, &goal, &model);
        if default == 7 {
            let WitnessClass::Real(real) = result else {
                panic!("{result:?}")
            };
            assert_eq!((real["a.[2]"], real["a.[3]"]), (9, 7));
        } else {
            assert_eq!(result, WitnessClass::Unconfirmed);
        }
    }
}
