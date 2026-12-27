use crate::quantified::cells;
use crate::state::{single_var, VerifyState};
use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::{Expr, ExprKind, FnDecl, Type};
use word_smt::{bounded::Range, Formula, LinExpr};

const MAX_JOIN_WRITES: usize = 8;

impl UnitCx<'_, '_> {
    pub(super) fn join_range_sequences(
        &self,
        f: &FnDecl,
        st: &VerifyState,
        arms: [&VerifyState; 2],
        modified: &BTreeSet<String>,
        branches: &mut [Vec<Formula>; 2],
    ) {
        fn reads_items(e: &Expr) -> bool {
            crate::content::access(e).is_some()
                || crate::own::children(e).into_iter().any(reads_items)
        }
        let observed = !self.theory.borrow().is_empty();
        let preserve_entry = observed
            || !st.content.is_empty()
            || !st.sequences.is_empty()
            || f.ensures.iter().any(reads_items);
        if !preserve_entry {
            return;
        }
        let subst = Default::default();
        for name in modified.iter().filter_map(|key| {
            key.strip_suffix(".$cells")
                .or_else(|| key.strip_suffix(".buf.init"))
        }) {
            let receiver = Expr {
                kind: ExprKind::Var(name.into()),
                span: f.span,
            };
            let Some((merged, _)) = self.sequence_model(&receiver, st, &subst) else {
                continue;
            };
            for (i, arm) in arms.iter().enumerate() {
                if i == 0 && !observed {
                    continue;
                }
                let Some((version, upper)) = self.sequence_model(&receiver, arm, &subst) else {
                    continue;
                };
                if version == merged {
                    continue;
                }
                let mut theory = self.theory.borrow_mut();
                let binder = theory.binder();
                let index = LinExpr::var(&binder);
                let body = Formula::eq(
                    theory.select(&merged, index.clone()),
                    theory.select(&version, index),
                );
                let range = Range {
                    lower: LinExpr::constant(0),
                    upper,
                    inclusive: false,
                };
                branches[i].push(theory.quantify(true, binder, range, body));
            }
        }
    }

    fn written_indices(&self, before: &str, versions: &[String; 2]) -> Option<Vec<LinExpr>> {
        let theory = self.theory.borrow();
        let mut indices = Vec::new();
        for version in versions {
            let mut cursor = version.clone();
            for _ in 0..MAX_JOIN_WRITES {
                if cursor == before {
                    break;
                }
                let (base, index, _) = theory.last_store(&cursor)?;
                if !indices.contains(&index) {
                    indices.push(index);
                }
                cursor = base;
            }
            if cursor != before {
                return None;
            }
        }
        Some(indices)
    }

    pub(super) fn join_contents(
        &mut self,
        st: &mut VerifyState,
        arms: [&VerifyState; 2],
        name: &str,
        before: Option<String>,
        branches: &mut [Vec<Formula>; 2],
    ) -> Option<()> {
        let (merged, versions, len) = match st.var_types.get(name)? {
            Type::Slice(_) => {
                let key = cells(name);
                let length = format!("{name}.len");
                let len = st.ssa_map.get(&length)?.clone();
                if arms
                    .iter()
                    .any(|arm| arm.ssa_map.get(&length) != Some(&len))
                {
                    return None;
                }
                let versions = [
                    arms[0].ssa_map.get(&key)?.clone(),
                    arms[1].ssa_map.get(&key)?.clone(),
                ];
                let mut merged = before?;
                if let Some(indices) = self.written_indices(&merged, &versions) {
                    for index in indices {
                        let phi = LinExpr::var(st.fresh("$cell_phi"));
                        for (branch, array) in branches.iter_mut().zip(&versions) {
                            branch
                                .push(Formula::eq(phi.clone(), self.select(array, index.clone())));
                        }
                        merged = self.store(&merged, index, phi);
                    }
                    st.bind_ssa(key, merged.clone());
                } else {
                    merged = st.current_ssa(&key);
                }
                (merged, versions, LinExpr::var(len))
            }
            Type::Array(_, n) => (
                self.array_snapshot(st, name)?,
                [
                    self.array_snapshot(arms[0], name)?,
                    self.array_snapshot(arms[1], name)?,
                ],
                LinExpr::constant(*n as i128),
            ),
            _ => return None,
        };
        if versions.iter().all(|version| *version == merged) {
            return Some(());
        }
        let bases = [0, 1].map(|i| self.multiset_base(arms[i], &versions[i], &len));
        let mut theory = self.theory.borrow_mut();
        let bag = theory.multiset(&merged, len.clone());
        let selector = LinExpr::var(st.fresh("$bag_arm"));
        let mut facts = Vec::new();
        for (i, base) in bases.iter().enumerate() {
            let tag = LinExpr::constant(i as i128);
            let chosen = Formula::eq(selector.clone(), tag.clone());
            facts.push(Formula::Or(vec![
                Formula::ne(selector.clone(), tag),
                Formula::eq(bag.clone(), theory.multiset(base, len.clone())),
            ]));
            if bases[0] == bases[1] {
                st.path_conds.push(chosen);
                break;
            }
            branches[i].push(chosen);
        }
        self.definitions
            .entry(single_var(&bag)?.to_owned())
            .or_insert(Formula::And(facts));
        Some(())
    }
}
