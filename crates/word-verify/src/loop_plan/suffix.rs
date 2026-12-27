use super::*;

pub(super) struct Probe {
    plan: Rc<Plan>,
    clauses: Vec<Clause>,
}

impl Generator<'_, '_, '_> {
    pub(super) fn sequence(&mut self, path: &str, p: Place, ty: &Type) {
        if ty.collection_kind() != Some(CollectionKind::Vector)
            || !matches!(ty, Type::Generic { args, .. } if args.first().is_some_and(Type::is_integer))
            || self.plan.sequences.contains_key(&p)
            || !transfer::affected(self.writes, path)
        {
            return;
        }
        let mut parts = path.split('.');
        let span = self.span;
        let root = Expr {
            kind: ExprKind::Var(parts.next().unwrap().into()),
            span,
        };
        let expr = parts.fold(root, |e, field| Expr {
            kind: ExprKind::FieldAccess(Box::new(e), field.into()),
            span,
        });
        if let Some((_, len)) = self.cx.sequence_model(&expr, self.st, &HashMap::new()) {
            self.plan.sequences.insert(p, (expr, len));
        }
    }
}

impl Discovery {
    pub(crate) fn reuse_nested(&mut self, baseline: &Self) {
        self.selected.clone_from(&baseline.selected);
    }

    pub(crate) fn observe(&mut self, plan: &Rc<Plan>) {
        if !plan.sequences.is_empty() && plan.clauses.len() < ATOMS {
            self.probe = Some(Probe {
                plan: plan.clone(),
                clauses: Vec::new(),
            });
        }
    }

    pub(crate) fn extend_plan(
        &self,
        plan: &Plan,
        cx: &UnitCx<'_, '_>,
        entry: &VerifyState,
    ) -> Option<Plan> {
        let probe = self.probe.as_ref()?;
        if probe.clauses.is_empty() {
            return None;
        }
        let mut extended = plan.clone();
        extended.clauses.clone_from(&probe.clauses);
        extended.filter_entry(cx, entry);
        if extended.clauses.is_empty() {
            return None;
        }
        extended.clauses.splice(..0, plan.clauses.iter().cloned());
        Some(extended)
    }
}

impl Plan {
    pub(crate) fn prune_extension(&mut self, base: &Plan, failed: &BTreeSet<usize>) -> bool {
        if failed.iter().any(|&i| i < base.clauses.len()) {
            return false;
        }
        self.prune(failed);
        self.clauses.len() > base.clauses.len()
    }

    fn post_values(&self, frame: &Frame, st: &VerifyState) -> BTreeMap<String, Value> {
        let mut values = BTreeMap::new();
        for (p, (key, _)) in &self.bindings {
            if p.version != LoopVersion::Head {
                continue;
            }
            let post = Value::var(p.clone());
            if let (Some(&step), Some(id)) = (self.strides.get(p), frame.header.get(key)) {
                if let Some(pre) = post.checked_sub(&Value::constant(step)) {
                    values.insert(id.clone(), pre);
                }
            }
            values.insert(st.current_ssa(key), post);
        }
        values
    }
}

fn lift(
    value: &LinExpr,
    st: &VerifyState,
    values: &BTreeMap<String, Value>,
    fuel: &mut usize,
) -> Option<Value> {
    *fuel = fuel.checked_sub(1)?;
    value
        .coeffs
        .iter()
        .try_fold(Value::constant(value.constant), |sum, (id, &k)| {
            let term = if let Some(v) = values.get(id) {
                v.clone()
            } else {
                let alias = st.terms.borrow().alias_of(id)?;
                lift(&alias, st, values, fuel)?
            };
            sum.checked_add(&term.checked_mul(k)?)
        })
}

impl UnitCx<'_, '_> {
    pub(crate) fn observe_sequences(&mut self, frame: &Frame, st: &VerifyState) {
        let plan = &frame.plan;
        let Some(probe) = &self.discovery.probe else {
            return;
        };
        if !Rc::ptr_eq(&probe.plan, plan) {
            return;
        }
        let mut header = st.clone();
        header.ssa_map = frame.header.clone();
        let mut clauses = Vec::new();
        let mut seen = HashSet::new();
        let post = plan.post_values(frame, st);
        let anchor = plan
            .strides
            .iter()
            .filter(|(_, k)| **k != 0)
            .min_by_key(|(_, k)| k.unsigned_abs());
        for (p, (expr, _)) in &plan.sequences {
            let Some((start, before)) = self.sequence_model(expr, &header, &HashMap::new()) else {
                continue;
            };
            let Some((mut array, after)) = self.sequence_model(expr, st, &HashMap::new()) else {
                continue;
            };
            if before == after
                || array == start
                || !seen.insert((start.clone(), array.clone(), before.clone(), after.clone()))
            {
                continue;
            }
            let mut writes = Vec::new();
            let mut positions = Vec::new();
            while array != start && writes.len() < ATOMS {
                let Some((base, index, value)) = self.theory.borrow().last_store(&array) else {
                    break;
                };
                let distance = LinExpr::constant(writes.len() as i128 + 1);
                let Some(at) = after.checked_sub(&distance) else {
                    break;
                };
                positions.push(Formula::eq(index.clone(), at));
                writes.push(value);
                if index == before {
                    break;
                }
                array = base;
            }
            if writes.is_empty() {
                continue;
            }
            let count = writes.len() as i128;
            let Some(growth) = after.checked_sub(&before) else {
                continue;
            };
            positions.push(Formula::eq(growth, LinExpr::constant(count)));
            if self
                .prove_internal(&st.path_conds, &Formula::And(positions))
                .is_err()
            {
                continue;
            }
            if !crate::state::single_var(&before).is_some_and(|id| post.contains_key(id)) {
                if let Some((place, &step)) = anchor {
                    let v = Value::var(place.clone());
                    if let Some(delta) = entry(&v)
                        .and_then(|e| v.checked_sub(&e))
                        .and_then(|d| d.checked_mul(count))
                    {
                        clauses.push(Clause::Growth(p.clone(), step, delta));
                    }
                }
            }
            for (i, value) in writes.iter().enumerate() {
                let mut fuel = ATOMS;
                if let Some(v) = lift(value, st, &post, &mut fuel) {
                    clauses.push(Clause::Suffix(p.clone(), i as i128 + 1, v));
                }
            }
        }
        if let Some(probe) = &mut self.discovery.probe {
            for clause in clauses {
                if probe.clauses.len() + plan.clauses.len() < ATOMS
                    && !probe.clauses.contains(&clause)
                {
                    probe.clauses.push(clause);
                }
            }
        }
    }
}
