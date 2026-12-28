use super::*;

#[derive(Default)]
pub(super) struct SliceSources(HashMap<String, Vec<usize>>);

impl SliceSources {
    pub(super) fn new(program: &Program) -> Self {
        let mut sources = Self::default();
        let mut pending: Vec<_> = program
            .functions
            .iter()
            .filter(|f| {
                matches!(f.ret_ty, Type::Slice(_))
                    && f.ret_ownership == Ownership::Copy
                    && f.params
                        .iter()
                        .any(|p| p.ownership == Ownership::View && p.ty == f.ret_ty)
            })
            .collect();
        loop {
            let count = pending.len();
            pending.retain(|f| {
                let Some(params) = sources.summary(f) else {
                    return true;
                };
                sources.0.insert(qualified(&f.crate_name, &f.name), params);
                false
            });
            if pending.len() == count || pending.is_empty() {
                return sources;
            }
        }
    }

    pub(super) fn inputs(&self, owner: &str, callee: &str) -> Option<&[usize]> {
        match callee {
            "slice.sub" | "slice.subslice" => Some(&[0]),
            _ => self.0.get(&qualified(owner, callee)).map(Vec::as_slice),
        }
    }

    pub(super) fn all_sources(
        &self,
        owner: &str,
        expr: &Expr,
        visit: &mut impl FnMut(&str) -> bool,
    ) -> bool {
        match &expr.kind {
            ExprKind::Var(name) => visit(name),
            ExprKind::Call { callee, args, .. } => {
                self.inputs(owner, callee).is_some_and(|inputs| {
                    inputs.iter().all(|&i| {
                        args.get(i)
                            .is_some_and(|arg| self.all_sources(owner, arg, visit))
                    })
                })
            }
            _ => false,
        }
    }

    fn summary(&self, f: &FnDecl) -> Option<Vec<usize>> {
        let mut nested_control = false;
        liveness::walk(
            &f.body,
            None,
            |_| {},
            |e| {
                nested_control |= matches!(
                    e.kind,
                    ExprKind::IfExpr { .. } | ExprKind::MatchExpr { .. } | ExprKind::Try(_)
                );
            },
        );
        if nested_control {
            return None;
        }
        let roots = |expr: &Expr, vars: &HashMap<&str, BTreeSet<usize>>| {
            let mut result = BTreeSet::new();
            self.all_sources(&f.crate_name, expr, &mut |name| {
                let Some(indices) = vars.get(name) else {
                    return false;
                };
                result.extend(indices);
                true
            })
            .then_some(result)
        };
        let vars: HashMap<_, _> = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.ownership == Ownership::View && p.ty == f.ret_ty)
            .map(|(i, p)| (p.name.as_str(), BTreeSet::from([i])))
            .collect();
        let mut returned = BTreeSet::new();
        let mut blocks = vec![(&f.body, vars)];
        while let Some((body, mut vars)) = blocks.pop() {
            for stmt in body {
                match &stmt.kind {
                    StmtKind::Return(value) => returned.extend(roots(value, &vars)?),
                    StmtKind::Let { name, value, .. } => {
                        let roots = roots(value, &vars);
                        vars.remove(name.as_str());
                        if let Some(roots) = roots {
                            vars.insert(name.as_str(), roots);
                        }
                    }
                    StmtKind::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        blocks.push((then_body, vars.clone()));
                        blocks.push((else_body, vars.clone()));
                    }
                    StmtKind::Expr(_) | StmtKind::GhostLet { .. } => {}
                    _ => return None,
                }
            }
        }
        (!returned.is_empty()).then(|| returned.into_iter().collect())
    }
}
