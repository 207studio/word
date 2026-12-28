use super::Parser;
use crate::copy::{copy_block, copy_expr};
use crate::for_loop::rename_payload;
use std::collections::HashMap;
use word_ast::ast::*;

pub(super) struct Case {
    pub arm: MatchArm,
    pub guard: Option<Expr>,
    pub size: usize,
    pub start: Span,
}

impl Case {
    fn key(&self) -> Option<String> {
        self.arm.pattern.as_ref().map(|p| match &p.kind {
            ExprKind::EnumVariant { variant, .. } => format!("::{variant}"),
            _ => p
                .pattern_integer()
                .map_or_else(|| p.to_source(), |n| n.to_string()),
        })
    }

    fn copy_wildcard(&self) -> Self {
        Self {
            arm: MatchArm {
                origin: Default::default(),
                pattern: None,
                binding: None,
                inout: self.arm.inout,
                body: copy_block(&self.arm.body),
            },
            guard: self.guard.as_ref().map(copy_expr),
            size: self.size,
            start: self.start,
        }
    }
}

fn needs_borrow(expr: &Expr) -> bool {
    let mut pending = vec![expr];
    while let Some(e) = pending.pop() {
        match &e.kind {
            ExprKind::Var(_)
            | ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Float(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => {}
            ExprKind::FieldAccess(base, _) | ExprKind::UnOp(_, base) | ExprKind::Cast(base, _) => {
                pending.push(base)
            }
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                pending.extend([l.as_ref(), r.as_ref()])
            }
            _ => return true,
        }
    }
    false
}

fn borrowed_guard(cond: Expr, bindings: &[(String, String)]) -> Expr {
    let span = cond.span;
    let mut body: Vec<_> = bindings
        .iter()
        .filter(|(name, _)| !name.starts_with("__word_ignore"))
        .map(|(name, local)| Stmt {
            span,
            kind: StmtKind::Let {
                name: name.clone(),
                ownership: Ownership::View,
                ty: Type::Infer,
                refinement: None,
                value: Expr {
                    kind: ExprKind::Var(local.clone()),
                    span,
                },
            },
        })
        .collect();
    body.push(Stmt {
        span,
        kind: StmtKind::Expr(cond),
    });
    Expr {
        span,
        kind: ExprKind::MatchExpr {
            scrutinee: Box::new(Expr {
                span,
                kind: ExprKind::Bool(true),
            }),
            arms: vec![MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body,
            }],
        },
    }
}

impl Parser {
    pub(super) fn lower_guards(
        &mut self,
        scrutinee: &mut Expr,
        cases: Vec<Case>,
        value: bool,
    ) -> Result<Vec<MatchArm>, String> {
        if cases.iter().all(|case| case.guard.is_none()) {
            return Ok(cases.into_iter().map(|case| case.arm).collect());
        }
        if cases.iter().any(|c| {
            matches!(
                c.arm.pattern.as_ref().map(|p| &p.kind),
                Some(ExprKind::Var(_) | ExprKind::Cast(..))
            )
        }) && cases.iter().all(|c| {
            !c.arm.inout
                && !matches!(
                    c.arm.pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { .. })
                )
        }) {
            return self.ordered_guards(scrutinee, cases, value);
        }
        let mut groups: Vec<Vec<(usize, Case)>> = Vec::new();
        let mut ids = HashMap::new();
        let mut wildcards = Vec::new();
        for (i, case) in cases.into_iter().enumerate() {
            let Some(key) = case.key() else {
                wildcards.push((i, case));
                continue;
            };
            let index = *ids.entry(key).or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            let group = &mut groups[index];
            if group
                .last()
                .is_some_and(|(_, c)| c.guard.is_none() || c.start == case.start)
            {
                return Err(
                    self.pattern_error(case.start, "E_DUPLICATE_PATTERN: duplicate match pattern")
                );
            }
            group.push((i, case));
        }
        let mut arms = Vec::new();
        let mut last_fallback = 0;
        for mut group in groups {
            let (last, case) = group.last().unwrap();
            let end = if case.guard.is_some() {
                usize::MAX
            } else {
                *last
            };
            last_fallback = last_fallback.max(end);
            for (i, wildcard) in wildcards.iter().take_while(|(i, _)| *i < end) {
                self.charge_expansion(wildcard.start, wildcard.size)?;
                group.push((*i, wildcard.copy_wildcard()));
            }
            group.sort_by_key(|(i, _)| *i);
            arms.push(self.guard_chain(group, value)?);
        }
        if let Some((index, last)) = wildcards.last() {
            let scalar_statement = !value
                && arms.iter().any(|arm| {
                    arm.pattern
                        .as_ref()
                        .is_some_and(|p| !matches!(p.kind, ExprKind::EnumVariant { .. }))
                });
            if last.guard.is_none() || scalar_statement {
                arms.push(self.guard_chain(wildcards, value)?);
            } else if *index >= last_fallback {
                return Err(self.pattern_error(
                    last.start,
                    "E_NON_EXHAUSTIVE_MATCH: guarded wildcard requires a fallback",
                ));
            }
        }
        Ok(arms)
    }

    fn ordered_guards(
        &mut self,
        scrutinee: &mut Expr,
        mut cases: Vec<Case>,
        value: bool,
    ) -> Result<Vec<MatchArm>, String> {
        let span = scrutinee.span;
        if cases.len() > super::super::MAX_STMT_DEPTH {
            return Err(self.pattern_error(span, "match guard nesting exceeds size limit"));
        }
        let name = self.fresh_local("subject");
        let subject = || Expr {
            span,
            kind: ExprKind::Var(name.clone()),
        };
        let mut body = if cases
            .last()
            .is_some_and(|c| c.arm.pattern.is_none() && c.guard.is_none())
        {
            cases.pop().unwrap().arm.body
        } else if value {
            return Err(self.pattern_error(
                span,
                "E_NON_EXHAUSTIVE_MATCH: guarded scalar match requires a fallback",
            ));
        } else {
            Vec::new()
        };
        let mut seen = std::collections::HashSet::new();
        for c in &cases {
            if let Some(key) = c.key() {
                if seen.contains(&key) {
                    return Err(
                        self.pattern_error(c.start, "E_DUPLICATE_PATTERN: duplicate match pattern")
                    );
                }
                if c.guard.is_none() {
                    seen.insert(key);
                }
            }
        }
        while let Some(case) = cases.pop() {
            let span = case.start;
            let boolean = |value| Expr {
                span,
                kind: ExprKind::Bool(value),
            };
            let guard = case.guard.unwrap_or_else(|| boolean(true));
            let cond = if let Some(pat) = case.arm.pattern {
                let branch = |pattern, result| MatchArm {
                    origin: Default::default(),
                    inout: false,
                    binding: None,
                    pattern,
                    body: vec![Stmt {
                        span,
                        kind: StmtKind::Expr(result),
                    }],
                };
                let mut arms = vec![branch(Some(pat), guard)];
                while let Some(alternative) = cases.pop_if(|c| c.start == span) {
                    let guard = alternative.guard.unwrap_or_else(|| boolean(true));
                    arms.push(branch(alternative.arm.pattern, guard));
                }
                arms.reverse();
                arms.push(branch(None, boolean(false)));
                Expr {
                    span,
                    kind: ExprKind::MatchExpr {
                        scrutinee: Box::new(subject()),
                        arms,
                    },
                }
            } else {
                guard
            };
            body = conditional(value, span, cond, case.arm.body, body);
        }
        let original = std::mem::replace(
            scrutinee,
            Expr {
                span,
                kind: ExprKind::Bool(true),
            },
        );
        body.insert(
            0,
            Stmt {
                span,
                kind: StmtKind::Let {
                    name,
                    ownership: Ownership::Copy,
                    ty: Type::Infer,
                    refinement: None,
                    value: original,
                },
            },
        );
        Ok(vec![MatchArm {
            origin: Default::default(),
            pattern: None,
            binding: None,
            inout: false,
            body,
        }])
    }

    fn guard_chain(&mut self, cases: Vec<(usize, Case)>, value: bool) -> Result<MatchArm, String> {
        let first = &cases[0].1;
        let inout = first.arm.inout;
        if cases.len() > super::super::MAX_STMT_DEPTH {
            return Err(self.pattern_error(first.start, "match guard nesting exceeds size limit"));
        }
        let last = &cases.last().unwrap().1;
        if last.guard.is_some()
            && (value
                || cases.iter().any(|(_, c)| {
                    matches!(
                        c.arm.pattern.as_ref().map(|p| &p.kind),
                        Some(ExprKind::EnumVariant { .. })
                    )
                }))
        {
            return Err(self.pattern_error(
                last.start,
                "E_NON_EXHAUSTIVE_MATCH: guarded pattern requires an unguarded fallback",
            ));
        }
        if cases.len() == 1 && last.guard.is_none() {
            return Ok(cases.into_iter().next().unwrap().1.arm);
        }
        let mut pattern: Option<Expr> = None;
        let mut binding = None;
        let mut locals = Vec::new();
        let mut projections = Vec::new();
        let mut body = Vec::new();
        for (_, mut case) in cases.into_iter().rev() {
            let span = case.start;
            if let Some(pat) = case.arm.pattern {
                match (pattern.as_ref().map(|p| &p.kind), &pat.kind) {
                    (
                        Some(ExprKind::EnumVariant { enum_name, .. }),
                        ExprKind::EnumVariant {
                            enum_name: other, ..
                        },
                    ) if !enum_name.is_empty() => {
                        if !other.is_empty()
                            && pat.to_source() != pattern.as_ref().unwrap().to_source()
                        {
                            return Err(self
                                .pattern_error(span, "conflicting enum paths in guarded pattern"));
                        }
                    }
                    _ => pattern = Some(pat),
                }
            }
            if let Some(name) = case.arm.binding {
                let arity = unpack_arity(&name);
                if binding.is_none() {
                    locals = (0..arity.unwrap_or(1))
                        .map(|_| self.fresh_local("payload"))
                        .collect();
                    binding = Some(if arity.is_some() {
                        name.clone()
                    } else {
                        locals[0].clone()
                    });
                }
                if arity != binding.as_deref().and_then(unpack_arity) {
                    return Err(self.pattern_error(span, "incompatible guarded payload bindings"));
                }
                let bindings = if let Some(n) = arity {
                    let mut fields: Vec<_> = case.arm.body.drain(..n).collect();
                    let mut names = Vec::new();
                    for (field, local) in fields.iter_mut().zip(&locals) {
                        let StmtKind::Let { name, .. } = &mut field.kind else {
                            unreachable!()
                        };
                        names.push((std::mem::replace(name, local.clone()), local.clone()));
                    }
                    if projections.is_empty() {
                        projections = fields;
                    }
                    names
                } else {
                    vec![(name, locals[0].clone())]
                };
                let borrow = case.guard.as_ref().is_some_and(needs_borrow);
                for (from, to) in &bindings {
                    rename_payload(
                        &mut case.arm.body,
                        if borrow { None } else { case.guard.as_mut() },
                        from,
                        to,
                        span,
                    );
                }
                if borrow {
                    case.guard = case.guard.map(|cond| borrowed_guard(cond, &bindings));
                }
            }
            let then_body = case.arm.body;
            if let Some(cond) = case.guard {
                body = conditional(value, span, cond, then_body, body);
            } else {
                body = then_body;
            }
        }
        projections.extend(body);
        Ok(MatchArm {
            origin: Default::default(),
            inout,
            pattern,
            binding,
            body: projections,
        })
    }
}

fn conditional(
    value: bool,
    span: Span,
    cond: Expr,
    then_body: Vec<Stmt>,
    else_body: Vec<Stmt>,
) -> Vec<Stmt> {
    let kind = if value {
        StmtKind::Expr(Expr {
            span,
            kind: ExprKind::IfExpr {
                cond: Box::new(cond),
                then_body,
                else_body,
            },
        })
    } else {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        }
    };
    vec![Stmt { span, kind }]
}
