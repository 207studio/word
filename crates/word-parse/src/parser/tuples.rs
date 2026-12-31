use super::{reject_reserved_ident, Parser, TokenKind};
use std::collections::HashSet;
use word_ast::ast::*;

mod guards;
mod patterns;
use guards::Case;

struct Pattern {
    expr: Option<Expr>,
    names: HashSet<String>,
}

#[derive(Default)]
struct PatternSet {
    integers: HashSet<i128>,
    alternatives: std::collections::BTreeMap<i128, i128>,
    booleans: HashSet<bool>,
    wildcard: bool,
}

impl PatternSet {
    fn remove(&mut self, pattern: &Pattern) {
        if let Some(expr) = &pattern.expr {
            if let Some(value) = expr.pattern_integer() {
                self.integers.remove(&value);
            } else if let ExprKind::Bool(value) = expr.kind {
                self.booleans.remove(&value);
            }
        } else {
            self.wildcard = false;
        }
    }

    fn insert(&mut self, pattern: &Pattern, first: bool, more: bool) -> Result<(), &'static str> {
        if self.wildcard {
            return Err("unreachable match pattern after wildcard");
        }
        let grouped = !first || more;
        if grouped && !pattern.names.is_empty() {
            return Err("payload bindings are not supported in OR patterns");
        }
        let Some(expr) = &pattern.expr else {
            if !first {
                return Err("wildcard overlaps earlier alternatives in OR pattern");
            }
            self.wildcard = true;
            return Ok(());
        };
        if grouped {
            let bounds = expr.pattern_integer().map(|n| (n, n)).or_else(|| {
                let range = expr.range_spec()?;
                Some((
                    range.lower.pattern_integer()?,
                    range.upper.pattern_integer()? - i128::from(!range.upper_closed),
                ))
            });
            if let Some((lo, hi)) = bounds {
                if let Some((&a, &b)) = self.alternatives.range(..=hi).next_back() {
                    if b >= lo {
                        return Err(if (a, b) == (lo, hi) {
                            "duplicate match pattern"
                        } else {
                            "overlapping alternatives in OR pattern"
                        });
                    }
                }
                self.alternatives.insert(lo, hi);
            }
        }
        let unique = if let Some(value) = expr.pattern_integer() {
            self.integers.insert(value)
        } else {
            match &expr.kind {
                ExprKind::Bool(value) => self.booleans.insert(*value),
                ExprKind::EnumVariant { .. } | ExprKind::Float(_) | ExprKind::Var(_) => true,
                ExprKind::UnOp(UnOp::Neg, value) if matches!(value.kind, ExprKind::Float(_)) => {
                    true
                }
                _ if grouped && expr.range_spec().is_none() => {
                    return Err("expected a scalar or enum variant in OR pattern")
                }
                _ => true,
            }
        };
        unique.then_some(()).ok_or("duplicate match pattern")
    }
}

impl Pattern {
    fn expand(mut patterns: Vec<Self>, body: Vec<Stmt>, inout: bool, arms: &mut Vec<MatchArm>) {
        let first = arms.len();
        let last = patterns.pop().unwrap();
        for pattern in patterns {
            arms.push(pattern.arm(crate::copy::copy_block(&body), inout));
        }
        arms.push(last.arm(body, inout));
        for arm in &mut arms[first + 1..] {
            arm.origin = ArmOrigin::Alternative;
        }
    }

    fn arm(self, body: Vec<Stmt>, inout: bool) -> MatchArm {
        MatchArm {
            origin: Default::default(),
            inout,
            pattern: self.expr,
            binding: None,
            body,
        }
    }
}

impl Parser {
    fn tuple_name(&mut self, n: usize, span: Span) -> String {
        self.tuples.entry(n).or_insert(span);
        format!("__word_tuple{n}")
    }

    pub(super) fn tuple_declarations(&self) -> impl Iterator<Item = StructDecl> + '_ {
        self.tuples.iter().map(|(&n, &span)| {
            let type_params: Vec<_> = (0..n).map(|i| format!("T{i}")).collect();
            let fields = type_params
                .iter()
                .enumerate()
                .map(|(i, tp)| (i.to_string(), Type::TypeParam(tp.clone())))
                .collect();
            StructDecl {
                view_fields: Vec::new(),
                name: format!("__word_tuple{n}"),
                is_pub: true,
                crate_name: String::new(),
                fields,
                type_params,
                defaults: vec![None; n],
                field_ranges: Vec::new(),
                is_opaque: false,
                models: Vec::new(),
                invariants: Vec::new(),
                mono_origin: None,
                instance_args: Vec::new(),
                span,
            }
        })
    }

    pub(super) fn parenthesized_type(&mut self, payload: bool) -> Result<Type, String> {
        let span = self.expect(TokenKind::LParen)?.span;
        if !payload && self.peek().kind == TokenKind::RParen {
            self.advance();
            return Ok(Type::Unit);
        }
        let context = if payload {
            "enum variant payload"
        } else {
            "tuple element"
        };
        let mut args = vec![self.parse_unrefined_type(context)?];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            if self.peek().kind == TokenKind::RParen {
                break;
            }
            args.push(self.parse_unrefined_type(context)?);
        }
        self.expect(TokenKind::RParen)?;
        if args.len() == 1 {
            if payload {
                return Ok(args.remove(0));
            }
            self.record_failure(span);
            return Err(arity_error(span));
        }
        Ok(Type::Generic {
            name: self.tuple_name(args.len(), span),
            args,
        })
    }

    pub(super) fn payload_expr(&mut self, mut args: Vec<Expr>, span: Span) -> Result<Expr, String> {
        match args.len() {
            0 => Err(format!(
                "line {}:{}: enum variant requires a payload",
                span.line, span.col
            )),
            1 => Ok(args.remove(0)),
            n => Ok(Expr {
                kind: ExprKind::StructLit {
                    name: self.tuple_name(n, span),
                    fields: args
                        .into_iter()
                        .enumerate()
                        .map(|(i, v)| (i.to_string(), v))
                        .collect(),
                    type_args: Vec::new(),
                },
                span,
            }),
        }
    }

    pub(super) fn tuple_tail(&mut self, first: Expr, span: Span) -> Result<Expr, String> {
        let mut args = vec![first];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            if self.peek().kind == TokenKind::RParen {
                break;
            }
            args.push(self.parse_expr_allow_struct()?);
        }
        self.expect(TokenKind::RParen)?;
        if args.len() == 1 {
            self.record_failure(span);
            return Err(arity_error(span));
        }
        self.payload_expr(args, span)
    }

    fn let_subject(&mut self) -> Result<(Vec<Pattern>, Expr), String> {
        self.expect(TokenKind::Let)?;
        let patterns = self.match_alternatives()?;
        self.expect(TokenKind::Eq)?;
        let scrutinee = self.parse_expr_no_struct()?;
        Ok((patterns, scrutinee))
    }

    fn let_body(&mut self, patterns: &[Pattern], span: Span) -> Result<Vec<Stmt>, String> {
        let before = self.pos + self.expanded_pattern_tokens;
        let names = patterns[0].names.iter().cloned().collect::<Vec<_>>();
        let body = self.with_local_bindings(names, Self::parse_block)?;
        self.charge_expansion(
            span,
            (self.pos + self.expanded_pattern_tokens - before).saturating_mul(patterns.len() - 1),
        )?;
        Ok(body)
    }

    pub(super) fn while_let(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let (patterns, scrutinee) = self.let_subject()?;
        let (invariants, decreases) = self.loop_clauses()?;
        let body = self.let_body(&patterns, scrutinee.span)?;
        let refutable = patterns[0]
            .expr
            .as_ref()
            .is_some_and(|pattern| !patterns::irrefutable_product(pattern));
        let mut arms = Vec::new();
        Pattern::expand(patterns, body, false, &mut arms);
        if refutable {
            arms.push(MatchArm {
                origin: ArmOrigin::Implicit,
                inout: false,
                pattern: None,
                binding: None,
                body: vec![Stmt {
                    kind: StmtKind::Break,
                    span,
                }],
            });
        }
        self.lower_simple_payloads(&mut arms);
        Ok(vec![Stmt {
            kind: StmtKind::While {
                test_prefix: Vec::new(),
                cond: Expr {
                    kind: ExprKind::Bool(true),
                    span,
                },
                invariants,
                decreases,
                body: vec![Stmt {
                    span: scrutinee.span,
                    kind: StmtKind::Match { scrutinee, arms },
                }],
            },
            span,
        }])
    }

    pub(super) fn if_let(&mut self, value: bool) -> Result<(Expr, Vec<MatchArm>), String> {
        let (patterns, scrutinee) = self.let_subject()?;
        let wildcard = patterns[0].expr.is_none();
        let mut then_body = self.let_body(&patterns, scrutinee.span)?;
        if wildcard && self.peek().kind == TokenKind::Else {
            return Err(self.pattern_error(self.peek().span, "unreachable else after wildcard"));
        }
        if value && self.peek().kind != TokenKind::Else {
            return Err(
                self.pattern_error(self.peek().span, "expected 'else' in if let expression")
            );
        }
        let implicit = self.peek().kind != TokenKind::Else;
        let mut else_body = self.else_block()?;
        if value {
            super::promote_tail_value_stmt(&mut then_body);
            super::promote_tail_value_stmt(&mut else_body);
        }
        let mut arms = Vec::new();
        Pattern::expand(patterns, then_body, false, &mut arms);
        if !wildcard
            && !(implicit
                && arms[0]
                    .pattern
                    .as_ref()
                    .is_some_and(patterns::irrefutable_product))
        {
            arms.push(MatchArm {
                origin: if implicit {
                    ArmOrigin::Implicit
                } else {
                    ArmOrigin::Written
                },
                inout: false,
                pattern: None,
                binding: None,
                body: else_body,
            });
        }
        self.lower_simple_payloads(&mut arms);
        Ok((scrutinee, arms))
    }

    fn lower_simple_payloads(&mut self, arms: &mut [MatchArm]) {
        if !arms.iter().any(MatchArm::needs_pattern_compilation) {
            for arm in arms {
                self.simple_payload(arm);
            }
        }
    }

    pub(super) fn match_arms(
        &mut self,
        scrutinee: &mut Expr,
        inout: bool,
        value: bool,
        mut parse_body: impl FnMut(&mut Self) -> Result<Vec<Stmt>, String>,
    ) -> Result<Vec<MatchArm>, String> {
        self.expect(TokenKind::LBrace)?;
        let mut cases = Vec::new();
        let mut seen = PatternSet::default();
        let mut subject = None;
        let mode = if inout {
            Ownership::Inout
        } else {
            Ownership::Copy
        };
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let start = self.peek().span;
            let before_pattern = self.pos;
            let mut alternatives = self.match_alternatives()?;
            let binding = if self.pos == before_pattern + 1 {
                self.take_match_binding(&mut alternatives[0])
            } else {
                None
            };
            let guarded = self.peek().kind == TokenKind::If;
            for pat in &alternatives {
                let at = pat.expr.as_ref().map_or(start, |e| e.span);
                seen.insert(pat, true, false)
                    .map_err(|message| self.pattern_error(at, message))?;
                if guarded {
                    seen.remove(pat);
                }
            }
            let before = self.pos + self.expanded_pattern_tokens;
            let arm_names = alternatives[0].names.iter().cloned().collect::<Vec<_>>();
            let mut guard = if guarded {
                self.advance();
                let saved = std::mem::replace(&mut self.allow_implies, false);
                let expr =
                    self.with_local_bindings(arm_names.clone(), Self::parse_expr_allow_struct);
                self.allow_implies = saved;
                Some(expr?)
            } else {
                None
            };
            self.expect(TokenKind::FatArrow)?;
            let mut body = self.with_local_bindings(arm_names, &mut parse_body)?;
            if let Some(name) = binding {
                let local = subject.get_or_insert_with(|| self.fresh_local("subject"));
                crate::for_loop::rename_payload(&mut [], guard.as_mut(), &name, local, start);
                body.insert(
                    0,
                    patterns::binding(
                        name,
                        mode,
                        Type::Infer,
                        patterns::var(local.clone(), start),
                        start,
                    ),
                );
            }
            let size = self.pos + self.expanded_pattern_tokens - before;
            self.charge_expansion(start, size.saturating_mul(alternatives.len() - 1))?;
            let mut arms = Vec::new();
            Pattern::expand(alternatives, body, inout, &mut arms);
            cases.extend(arms.into_iter().map(|arm| Case {
                arm,
                guard: guard.as_ref().map(crate::copy::copy_expr),
                size,
                start,
            }));
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
        }
        self.expect(TokenKind::RBrace)?;
        let Some(name) = subject else {
            return self.lower_cases(scrutinee, cases, value, false);
        };
        let span = scrutinee.span;
        let mut local = patterns::var(name.clone(), span);
        let mut arms = self.lower_cases(&mut local, cases, value, true)?;
        let body = if arms.len() == 1 && arms[0].pattern.is_none() {
            arms.pop().unwrap().body
        } else {
            let kind = if value {
                StmtKind::Expr(Expr {
                    span,
                    kind: ExprKind::MatchExpr {
                        scrutinee: Box::new(local),
                        arms,
                    },
                })
            } else {
                StmtKind::Match {
                    scrutinee: local,
                    arms,
                }
            };
            vec![Stmt { span, kind }]
        };
        Ok(guards::bind_subject(scrutinee, name, mode, body))
    }

    fn take_match_binding(&self, pattern: &mut Pattern) -> Option<String> {
        let ExprKind::Var(name) = &pattern.expr.as_ref()?.kind else {
            return None;
        };
        if !name.starts_with(|c: char| c.is_ascii_lowercase())
            || self.module_const_names.contains(name)
            || self.local_const_exprs.contains_key(name)
            || self.has_local(name)
        {
            return None;
        }
        let name = name.clone();
        pattern.names.insert(name.clone());
        pattern.expr = None;
        Some(name)
    }

    fn lower_cases(
        &mut self,
        scrutinee: &mut Expr,
        mut cases: Vec<Case>,
        value: bool,
        binds_subject: bool,
    ) -> Result<Vec<MatchArm>, String> {
        let guarded_subject = binds_subject && cases.iter().any(|c| c.guard.is_some());
        if cases.iter().any(|c| {
            c.arm.needs_pattern_compilation()
                || guarded_subject
                    && matches!(
                        c.arm.pattern.as_ref().map(|p| &p.kind),
                        Some(ExprKind::EnumVariant { .. })
                    )
        }) {
            return Ok(cases
                .into_iter()
                .map(|mut case| {
                    if let Some(guard) = case.guard {
                        case.arm.body.insert(
                            0,
                            patterns::binding(
                                PATTERN_GUARD.into(),
                                Ownership::Copy,
                                Type::Bool,
                                guard,
                                case.start,
                            ),
                        );
                    }
                    case.arm
                })
                .collect());
        }
        for case in &mut cases {
            self.simple_payload(&mut case.arm);
        }
        self.lower_guards(scrutinee, cases, value)
    }

    pub(super) fn charge_expansion(&mut self, span: Span, size: usize) -> Result<(), String> {
        self.expanded_pattern_tokens = self.expanded_pattern_tokens.saturating_add(size);
        if self.expanded_pattern_tokens > 1 << 16 {
            return Err(self.pattern_error(span, "expanded match patterns exceed size limit"));
        }
        Ok(())
    }

    fn match_alternatives(&mut self) -> Result<Vec<Pattern>, String> {
        let mut seen = PatternSet::default();
        let mut patterns = Vec::new();
        loop {
            let at = self.peek().span;
            let pattern = self.match_pattern()?;
            let more = self.peek().kind == TokenKind::Pipe;
            seen.insert(&pattern, patterns.is_empty(), more)
                .map_err(|message| self.pattern_error(at, message))?;
            patterns.push(pattern);
            if !more {
                return Ok(patterns);
            }
            self.advance();
        }
    }

    pub(super) fn pattern_error(&mut self, span: Span, message: &str) -> String {
        self.record_failure(span);
        format!("line {}:{}: {message}", span.line, span.col)
    }

    pub(super) fn field_name(&mut self) -> Result<(String, Span), String> {
        if let TokenKind::Int(index) = self.peek().kind {
            return Ok((index.to_string(), self.advance().span));
        }
        self.expect_member_ident()
    }
}

fn arity_error(at: Span) -> String {
    format!(
        "line {}:{}: a tuple requires at least two elements",
        at.line, at.col
    )
}
