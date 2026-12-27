use super::run_z3;
use crate::confirm::Model;
use std::collections::{BTreeMap, HashMap};
use word_smt::bounded::{cell_default_name, cell_name, QueryInput, SmtQuery};

pub(super) fn candidate(query: &SmtQuery) -> Option<Model> {
    if query.inputs.is_empty() {
        return Some(Model::new());
    }
    let mut script = query.script.clone();
    script.push_str("(get-value (");
    for (name, _) in &query.inputs {
        script.push_str(name);
        script.push(' ');
    }
    script.push_str("))\n");
    let bytes = run_z3(&["-in", "-smt2", "-T:5"], Some(script)).ok()?;
    read_values(std::str::from_utf8(&bytes).ok()?, &query.inputs)
}

enum Expr<'a> {
    Atom(&'a str),
    List(Vec<Self>),
}

impl<'a> Expr<'a> {
    fn parse(src: &mut &'a str, depth: usize) -> Option<Self> {
        if depth > 256 {
            return None;
        }
        *src = src.trim_start();
        if let Some(tail) = src.strip_prefix('(') {
            *src = tail;
            let mut items = Vec::new();
            loop {
                if let Some(tail) = src.trim_start().strip_prefix(')') {
                    *src = tail;
                    return Some(Self::List(items));
                }
                items.push(Self::parse(src, depth + 1)?);
            }
        }
        let end = src
            .find(|c: char| c.is_ascii_whitespace() || matches!(c, '(' | ')'))
            .unwrap_or(src.len());
        if end == 0 {
            return None;
        }
        let (atom, rest) = src.split_at(end);
        *src = rest;
        Some(Self::Atom(atom))
    }

    fn atom(&self) -> Option<&'a str> {
        match self {
            Self::Atom(s) => Some(s),
            _ => None,
        }
    }

    fn parts(&self) -> Option<&[Self]> {
        match self {
            Self::List(xs) => Some(xs),
            _ => None,
        }
    }

    fn integer(&self) -> Option<i128> {
        fn numeral(s: &str) -> Option<i128> {
            if !s.bytes().all(|b| b.is_ascii_digit()) {
                return None;
            }
            s.parse().ok()
        }
        match self {
            Self::Atom(s) => numeral(s),
            Self::List(xs) => match xs.as_slice() {
                [Self::Atom("-"), Self::Atom(s)] => numeral(s)?.checked_neg(),
                _ => None,
            },
        }
    }

    fn array<'e>(
        &'e self,
        env: &BTreeMap<&'a str, &'e Self>,
        budget: &mut usize,
    ) -> Option<(i128, BTreeMap<i128, i128>)> {
        *budget = budget.checked_sub(1)?;
        if let Self::Atom(name) = self {
            return env.get(name)?.array(env, budget);
        }
        use Expr::Atom;
        match self.parts()? {
            [Atom("let"), bindings, body] => {
                let mut inner = env.clone();
                for assignment in bindings.parts()? {
                    let [Atom(name), rhs] = assignment.parts()? else {
                        return None;
                    };
                    if inner.insert(name, rhs).is_some() {
                        return None;
                    }
                }
                body.array(&inner, budget)
            }
            [Atom("store"), base, index, value] => {
                let (default, mut cells) = base.array(env, budget)?;
                cells.insert(index.integer()?, value.integer()?);
                Some((default, cells))
            }
            [sort, init] => {
                let [Atom("as"), Atom("const"), array] = sort.parts()? else {
                    return None;
                };
                if !matches!(array.parts()?, [Atom("Array"), Atom("Int"), Atom("Int")]) {
                    return None;
                }
                Some((init.integer()?, BTreeMap::new()))
            }
            _ => None,
        }
    }
}

fn read_values(reply: &str, inputs: &[(String, QueryInput)]) -> Option<Model> {
    let mut src = reply.trim_start();
    if Expr::parse(&mut src, 0)?.atom()? != "sat" {
        return None;
    }
    let root = Expr::parse(&mut src, 0)?;
    let pairs = root.parts()?;
    if !src.trim().is_empty() || pairs.len() != inputs.len() {
        return None;
    }
    let mut needed: HashMap<_, _> = inputs
        .iter()
        .map(|(name, input)| (name.as_str(), input))
        .collect();
    let mut model = Model::new();
    for pair in pairs {
        let [name, value] = pair.parts()? else {
            return None;
        };
        match needed.remove(name.atom()?)? {
            QueryInput::Scalar(s) => {
                model.insert(s.clone(), value.integer()?);
            }
            QueryInput::Array(a) => {
                let (default, cells) = value.array(&BTreeMap::new(), &mut 512)?;
                model.insert(cell_default_name(a), default);
                for (i, v) in cells {
                    model.insert(cell_name(a, i), v);
                }
            }
        }
    }
    needed.is_empty().then_some(model)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_and_sparse_values_preserve_names_and_updates() {
        let inputs = vec![
            ("t1".into(), QueryInput::Scalar("n".into())),
            ("t3".into(), QueryInput::Array("a.$cells".into())),
        ];
        let reply="sat\n((t3 (let ((a!1 (store ((as const (Array Int Int)) (- 7)) 2 8))) (store a!1 2 9))) (t1 (- 1)))";
        let model = read_values(reply, &inputs).unwrap();
        assert_eq!(model["n"], -1);
        assert_eq!(model[&cell_name("a.$cells", 2)], 9);
        assert_eq!(model[&cell_default_name("a.$cells")], -7);
    }

    #[test]
    fn incomplete_or_malformed_answers_do_not_supply_a_candidate() {
        let inputs = vec![
            ("t1".into(), QueryInput::Scalar("x".into())),
            ("t2".into(), QueryInput::Scalar("y".into())),
        ];
        for reply in [
            "sat",
            "unsat ((t1 1)(t2 2))",
            "sat ((t1 1))",
            "sat ((t1 1)(t1 1))",
            "sat ((t1 1)(t2 2)) sat",
            "sat ((t1 x)(t2 2))",
            "sat ((t3 1)(t2 2))",
        ] {
            assert!(read_values(reply, &inputs).is_none(), "{reply}");
        }
    }
}
