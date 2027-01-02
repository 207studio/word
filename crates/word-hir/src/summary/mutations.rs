use super::*;
use std::borrow::Cow;
use word_ast::MatchArm;

type Sources<'a> = HashMap<&'a str, BTreeSet<usize>>;

struct Mutations<'a> {
    crate_name: &'a str,
    sigs: &'a Signatures<'a>,
    summaries: &'a BTreeMap<String, FnSummary>,
    out: BTreeSet<usize>,
}

pub(super) fn scan_param_mutations(
    f: &FnDecl,
    sigs: &Signatures<'_>,
    summaries: &BTreeMap<String, FnSummary>,
) -> BTreeSet<usize> {
    if f.params.is_empty() {
        return BTreeSet::new();
    }
    if f.body.is_empty() {
        return f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| {
                p.ownership != Ownership::View && !p.ty.is_numeric() && p.ty != Type::Bool
            })
            .map(|(i, _)| i)
            .collect();
    }
    let params = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), BTreeSet::from([i])))
        .collect();
    let mut scan = Mutations {
        crate_name: &f.crate_name,
        sigs,
        summaries,
        out: BTreeSet::new(),
    };
    scan.block(&f.body, &params);
    scan.out
}

impl Mutations<'_> {
    fn callee(&self, name: &str) -> Option<&FnDecl> {
        let key = resolve_callee_key(self.crate_name, name, self.sigs.name_to_key)?;
        self.sigs.fns.get(&key)?.first().copied()
    }

    fn origins(&self, value: &Expr, sources: &Sources<'_>) -> BTreeSet<usize> {
        if let Some(root) = root_var(value) {
            return sources.get(root).cloned().unwrap_or_default();
        }
        crate::alias::storage_paths(value, &|name| {
            let Some(f) = self.callee(name) else {
                return Vec::new();
            };
            if f.ret_ownership != Ownership::Inout {
                return Vec::new();
            }
            f.params
                .iter()
                .enumerate()
                .filter_map(|(i, p)| (p.ownership == Ownership::Inout).then_some(i))
                .collect()
        })
        .into_iter()
        .filter_map(|path| sources.get(path.split('.').next()?))
        .flatten()
        .copied()
        .collect()
    }

    fn arms<'a>(&mut self, scrutinee: &'a Expr, arms: &'a [MatchArm], sources: &Sources<'a>) {
        self.expr(scrutinee, sources);
        for arm in arms {
            let mut inner = Cow::Borrowed(sources);
            if let Some(binding) = &arm.binding {
                if arm.inout {
                    inner
                        .to_mut()
                        .insert(binding, self.origins(scrutinee, sources));
                } else if inner.contains_key(binding.as_str()) {
                    inner.to_mut().remove(binding.as_str());
                }
            }
            self.block(&arm.body, &inner);
        }
    }

    fn block<'a>(&mut self, stmts: &'a [Stmt], outer: &Sources<'a>) {
        let mut scope = Cow::Borrowed(outer);
        for s in stmts {
            let sources = scope.as_ref();
            match &s.kind {
                StmtKind::Let {
                    name,
                    value,
                    ownership,
                    ..
                } => {
                    self.expr(value, sources);
                    let projected = *ownership == Ownership::Copy
                        && matches!(&value.kind,ExprKind::Call {callee,..} if self.callee(callee).is_some_and(|f| f.ret_ownership==Ownership::Inout));
                    if *ownership == Ownership::Inout || projected {
                        let origins = self.origins(value, sources);
                        scope.to_mut().insert(name, origins);
                    } else if sources.contains_key(name.as_str()) {
                        scope.to_mut().remove(name.as_str());
                    }
                }
                StmtKind::Assign { name, value }
                | StmtKind::FieldAssign {
                    target: name,
                    value,
                    ..
                } => {
                    self.out
                        .extend(sources.get(name.as_str()).into_iter().flatten());
                    self.expr(value, sources);
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.out.extend(self.origins(target, sources));
                    self.expr(target, sources);
                    self.expr(value, sources);
                }
                StmtKind::IndexAssign {
                    array,
                    index,
                    value,
                    ..
                } => {
                    self.out
                        .extend(sources.get(array.as_str()).into_iter().flatten());
                    self.expr(index, sources);
                    self.expr(value, sources);
                }
                StmtKind::Return(value) | StmtKind::Expr(value) => self.expr(value, sources),
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, sources);
                    self.block(then_body, sources);
                    self.block(else_body, sources);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.block(test_prefix, sources);
                    self.expr(cond, sources);
                    self.block(body, sources);
                }
                StmtKind::Match { scrutinee, arms } => self.arms(scrutinee, arms, sources),
                StmtKind::LetMatch {
                    scrutinee,
                    arms,
                    name,
                    ..
                } => {
                    self.arms(scrutinee, arms, sources);
                    if sources.contains_key(name.as_str()) {
                        scope.to_mut().remove(name.as_str());
                    }
                }
                StmtKind::Transition { var, .. } | StmtKind::Consume { var } => self
                    .out
                    .extend(sources.get(var.as_str()).into_iter().flatten()),
                StmtKind::GhostLet {
                    name, update: true, ..
                } => {
                    let root = name.split('.').next().unwrap_or(name);
                    self.out.extend(sources.get(root).into_iter().flatten());
                }
                StmtKind::GhostLet { .. } | StmtKind::Break | StmtKind::Continue => {}
            }
        }
    }

    fn expr<'a>(&mut self, e: &'a Expr, sources: &Sources<'a>) {
        match &e.kind {
            ExprKind::Call { callee, args, .. } => {
                let key = resolve_callee_key(self.crate_name, callee, self.sigs.name_to_key);
                let summary = key.as_ref().and_then(|k| self.summaries.get(k));
                for (i, arg) in args.iter().enumerate() {
                    if (i == 0
                        && matches!(
                            callee.as_str(),
                            "slice.set" | "slice.store_u8" | "slice.store_i64"
                        ))
                        || (i + 1 == args.len() && word_ast::writes_output_slice(callee))
                        || summary.is_some_and(|s| s.mutates_params.contains(&i))
                        || key.is_none() && callee.starts_with("__iface::")
                    {
                        self.out.extend(self.origins(arg, sources));
                    }
                    self.expr(arg, sources);
                }
            }
            ExprKind::BinOp(..) => {
                let mut pending = vec![e];
                while let Some(node) = pending.pop() {
                    if let ExprKind::BinOp(_, l, r) = &node.kind {
                        pending.extend([r.as_ref(), l.as_ref()]);
                    } else {
                        self.expr(node, sources);
                    }
                }
            }
            ExprKind::Index(l, r) => {
                self.expr(l, sources);
                self.expr(r, sources);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::EnumVariant {
                payload: Some(x), ..
            } => self.expr(x, sources),
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.expr(x, sources);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.expr(v, sources);
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond, sources);
                self.block(then_body, sources);
                self.block(else_body, sources);
            }
            ExprKind::MatchExpr { scrutinee, arms } => self.arms(scrutinee, arms, sources),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                let mut affected = BTreeSet::new();
                for key in self.sigs.method_targets(method, args.len() + 1, None) {
                    if let Some(summary) = self.summaries.get(key) {
                        affected.extend(summary.mutates_params.iter().copied());
                    }
                }
                for (i, arg) in std::iter::once(&**receiver).chain(args).enumerate() {
                    if affected.contains(&i) {
                        self.out.extend(self.origins(arg, sources));
                    }
                    self.expr(arg, sources);
                }
            }
            _ => {}
        }
    }
}
