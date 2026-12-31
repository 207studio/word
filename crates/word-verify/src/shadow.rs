use std::collections::HashMap;
use word_ast::ast::*;
use word_own::HirPath;

/// Gives every binding that shadows one from an enclosing block its own name, so that
/// facts about the inner value can never be merged into the outer one.
struct Renamer<'a> {
    scopes: Vec<HashMap<String, String>>,
    fresh: usize,
    projection: Option<(String, String)>,
    replay: Option<(&'a HirPath, &'a mut [Expr])>,
}

pub(crate) fn resolve_alias(value: &mut Expr, name: String, source: String, field: Option<String>) {
    let projection = field.map(|field| (source.clone(), field));
    Renamer {
        scopes: vec![HashMap::from([
            (source.clone(), source.clone()),
            (
                name,
                if projection.is_some() {
                    "$projection".into()
                } else {
                    source
                },
            ),
        ])],
        fresh: 0,
        projection,
        replay: None,
    }
    .expr(value);
}

impl Renamer<'_> {
    fn new(f: &FnDecl) -> Self {
        let params = f
            .params
            .iter()
            .map(|p| (p.name.clone(), p.name.clone()))
            .collect();
        Self {
            scopes: vec![params],
            fresh: 0,
            projection: None,
            replay: None,
        }
    }

    fn resolve(&self, name: &mut String) {
        if let Some(to) = self.scopes.iter().rev().find_map(|s| s.get(name.as_str())) {
            name.clone_from(to);
        }
    }

    fn declare(&mut self, name: &mut String) {
        let enclosing = self.scopes.len().saturating_sub(1);
        let shadows = self.scopes[..enclosing]
            .iter()
            .any(|s| s.contains_key(name.as_str()));
        let to = if shadows {
            self.fresh += 1;
            format!("{}~{}", name, self.fresh)
        } else {
            name.clone()
        };
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(std::mem::replace(name, to.clone()), to);
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                self.expr(lower);
                self.expr(upper);
                self.scopes
                    .push(HashMap::from([(binder.clone(), binder.clone())]));
                self.expr(body);
                self.scopes.pop();
            }
            ExprKind::Var(n) => {
                self.resolve(n);
                if n == "$projection" {
                    if let Some((base, field)) = &self.projection {
                        e.kind = ExprKind::FieldAccess(
                            Box::new(Expr {
                                kind: ExprKind::Var(base.clone()),
                                span: e.span,
                            }),
                            field.clone(),
                        );
                    }
                }
            }
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                self.expr(l);
                self.expr(r);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => self.expr(x),
            ExprKind::Call { args, .. } => args.iter_mut().for_each(|a| self.expr(a)),
            ExprKind::ArrayLit(es) => es.iter_mut().for_each(|a| self.expr(a)),
            ExprKind::StructLit { fields, .. } => fields.iter_mut().for_each(|(_, a)| self.expr(a)),
            ExprKind::EnumVariant { payload, .. } => {
                if let Some(p) = payload {
                    self.expr(p);
                }
            }
            ExprKind::Closure(_)
            | ExprKind::Int(_)
            | ExprKind::RefSubject(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::NewResource { .. } => {}
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                args.iter_mut().for_each(|a| self.expr(a));
            }
            ExprKind::Try(x) => self.expr(x),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body, None);
                self.block(else_body, None);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms, None);
            }
        }
    }

    fn block(&mut self, stmts: &mut [Stmt], parent: Option<&HirPath>) {
        self.scopes.push(HashMap::new());
        for (i, s) in stmts.iter_mut().enumerate() {
            self.stmt(s, parent.map(|p| p.child(i)));
        }
        self.scopes.pop();
    }

    fn arms(&mut self, arms: &mut [MatchArm], parent: Option<&HirPath>) {
        for (i, arm) in arms.iter_mut().enumerate() {
            self.scopes.push(HashMap::new());
            if let Some(b) = arm.binding.as_mut() {
                self.declare(b);
            }
            self.block(&mut arm.body, parent.map(|p| p.child(i)).as_ref());
            self.scopes.pop();
        }
    }

    fn refinement(&mut self, e: &mut Expr, range: bool) {
        if let Some(spec) = e.range_spec() {
            if range && spec.subject != Subject::AliasParam {
                self.expr(e);
            }
        } else if e.has_range() {
            if let ExprKind::BinOp(_, left, right) = &mut e.kind {
                self.refinement(left, range);
                self.refinement(right, range);
            }
        } else if !range {
            self.expr(e);
        }
    }

    fn declare_refined(&mut self, name: &mut String, refinement: Option<&mut Expr>) {
        let Some(expr) = refinement else {
            return self.declare(name);
        };
        if !expr.has_range() {
            self.declare(name);
            self.expr(expr);
            return;
        }
        self.refinement(expr, true);
        self.declare(name);
        if expr.range_spec().is_none() {
            self.scopes.push(HashMap::from([("v".into(), "v".into())]));
            self.refinement(expr, false);
            self.scopes.pop();
        }
    }

    fn stmt(&mut self, s: &mut Stmt, path: Option<HirPath>) {
        match &mut s.kind {
            StmtKind::GhostLet {
                name,
                value,
                update,
                ..
            } => {
                self.expr(value);
                if *update {
                    if let Some((base, rest)) = name.split_once('.') {
                        let mut root = base.to_owned();
                        self.resolve(&mut root);
                        *name = format!("{root}.{rest}");
                    } else {
                        self.resolve(name);
                    }
                } else {
                    self.declare(name);
                }
            }
            StmtKind::Let {
                name,
                value,
                refinement,
                ..
            } => {
                self.expr(value);
                self.declare_refined(name, refinement.as_mut());
            }
            StmtKind::LetMatch {
                name,
                scrutinee,
                arms,
                refinement,
                ..
            } => {
                self.expr(scrutinee);
                self.arms(arms, path.as_ref());
                self.declare_refined(name, refinement.as_mut());
            }
            StmtKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                self.arms(arms, path.as_ref());
            }
            StmtKind::Assign { name, value } => {
                self.expr(value);
                self.resolve(name);
            }
            StmtKind::FieldAssign { target, value, .. } => {
                self.expr(value);
                self.resolve(target);
            }
            StmtKind::PlaceAssign { target, value } => {
                self.expr(target);
                self.expr(value);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                self.expr(index);
                self.expr(value);
                self.resolve(array);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.block(then_body, path.as_ref().map(|p| p.child(0)).as_ref());
                self.block(else_body, path.as_ref().map(|p| p.child(1)).as_ref());
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                if self
                    .replay
                    .as_ref()
                    .is_some_and(|(target, _)| Some(*target) == path.as_ref())
                {
                    if let Some((_, properties)) = self.replay.take() {
                        properties.iter_mut().for_each(|e| self.expr(e));
                    }
                }
                invariants
                    .iter_mut()
                    .chain(decreases.iter_mut())
                    .for_each(|e| self.expr(e));
                self.scopes.push(HashMap::new());
                for (i, s) in test_prefix.iter_mut().enumerate() {
                    self.stmt(s, path.as_ref().map(|p| p.child(0).child(i)));
                }
                self.expr(cond);
                self.scopes.pop();
                self.block(body, path.as_ref().map(|p| p.child(1)).as_ref());
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => self.expr(e),
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => self.resolve(var),
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

pub(crate) fn rename_shadowed(f: &FnDecl) -> Vec<Stmt> {
    let mut body = f.body.clone();
    Renamer::new(f).block(&mut body, None);
    body
}

pub(crate) fn bind_loop_properties(f: &FnDecl, path: &HirPath, properties: &mut [Expr]) -> bool {
    let mut renamer = Renamer::new(f);
    renamer.replay = Some((path, properties));
    renamer.block(&mut f.body.clone(), Some(&HirPath::default()));
    renamer.replay.is_none()
}
