use super::*;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct SliceSource {
    pub param: usize,
    pub projection: Vec<String>,
    pub holder: Vec<String>,
    pub forwarded: bool,
}

#[derive(Default)]
pub(super) struct Summary {
    pub sources: BTreeSet<SliceSource>,
    pub forwarded: bool,
}

impl TypeTable<'_> {
    pub fn slice_sources(&self, sig: &Sig<'_>) -> Option<&BTreeSet<SliceSource>> {
        self.summaries.get(&sig.index).map(|s| &s.sources)
    }

    pub(super) fn summarize_slices(&mut self, program: &Program) {
        for sig in self.sigs.values() {
            if !self.contains_slice_or_tp(sig.owner, sig.ret_ty, 0)
                || self.summaries.contains_key(&sig.index)
            {
                continue;
            }
            let mut summary = Summary::default();
            if program
                .functions
                .get(sig.index)
                .is_some_and(|f| !f.body.is_empty() && !f.is_proof())
            {
                summary.forwarded = true;
            } else {
                for (param, p) in sig.params.iter().enumerate() {
                    if !matches!(p.ty, Type::Unit | Type::Bool | Type::F32 | Type::F64) {
                        summary.sources.insert(SliceSource {
                            param,
                            projection: Vec::new(),
                            holder: Vec::new(),
                            forwarded: matches!(p.ty, Type::Slice(_)),
                        });
                    }
                }
            }
            self.summaries.insert(sig.index, summary);
        }
        let mut callers = HashMap::<usize, BTreeSet<usize>>::new();
        let mut pending = BTreeSet::new();
        for (index, f) in program.functions.iter().enumerate() {
            if !self.summaries.get(&index).is_some_and(|s| s.forwarded) {
                continue;
            }
            pending.insert(index);
            liveness::walk(
                &f.body,
                None,
                |_| {},
                |e| {
                    if let ExprKind::Call { callee, .. } = &e.kind {
                        if let Some(sig) = self.sig(&f.crate_name, callee) {
                            callers.entry(sig.index).or_default().insert(index);
                        }
                    }
                },
            );
        }
        while let Some(index) = pending.pop_last() {
            let f = &program.functions[index];
            let mut result = Summary {
                forwarded: true,
                ..Summary::default()
            };
            analyze_bindings(self, f, None, None, Some(&mut result));
            let summary = self.summaries.get_mut(&index).unwrap();
            let prior = (summary.sources.len(), summary.forwarded);
            summary.sources.extend(result.sources);
            summary.forwarded &= result.forwarded;
            if prior != (summary.sources.len(), summary.forwarded) {
                if let Some(users) = callers.get(&index) {
                    pending.extend(users);
                }
            }
        }
    }
}

impl Pass<'_, '_> {
    pub(super) fn record_return(&mut self, e: &Expr, mut val: Val) {
        if self.summary.is_none() {
            return;
        }
        let forwarded = self.incoming_slice(e);
        self.check_loan_scope(&mut val.loans, 1, e.span);
        let summary = self.summary.as_mut().unwrap();
        summary.forwarded &= forwarded;
        for loan in val.loans {
            summary.sources.insert(SliceSource {
                param: loan.root,
                projection: if loan.symbolic {
                    loan.fields
                } else {
                    Vec::new()
                },
                holder: loan.holder,
                forwarded: loan.symbolic,
            });
        }
    }

    pub(super) fn incoming_slice(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(name) => self.var(name).is_some_and(|v| v.incoming_slice),
            ExprKind::Call { callee, args, .. }
                if matches!(callee.as_str(), "slice.sub" | "slice.subslice") =>
            {
                args.first().is_some_and(|a| self.incoming_slice(a))
            }
            ExprKind::Call { callee, args, .. } => self
                .table
                .sig(&self.crate_name, callee)
                .and_then(|sig| self.table.summaries.get(&sig.index))
                .is_some_and(|s| {
                    s.forwarded
                        && (self.summary.is_some() || !s.sources.is_empty())
                        && s.sources
                            .iter()
                            .all(|src| args.get(src.param).is_some_and(|a| self.incoming_slice(a)))
                }),
            _ => false,
        }
    }
}
