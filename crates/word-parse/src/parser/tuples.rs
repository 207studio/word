use super::{reject_reserved_ident, Parser, TokenKind};
use std::collections::HashSet;
use word_ast::ast::*;

mod guards;
use guards::Case;

struct Pattern {
    expr: Option<Expr>,
    binding: Option<String>,
    names_payload: bool,
    projections: Vec<Stmt>,
}

#[derive(Default)]
struct PatternSet {
    integers: HashSet<i128>,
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
        if grouped && pattern.names_payload {
            return Err("payload bindings are not supported in OR patterns");
        }
        let Some(expr) = &pattern.expr else {
            if !first {
                return Err("wildcard overlaps earlier alternatives in OR pattern");
            }
            self.wildcard = true;
            return Ok(());
        };
        let unique = if let Some(value) = expr.pattern_integer() {
            self.integers.insert(value)
        } else {
            match &expr.kind {
                ExprKind::Bool(value) => self.booleans.insert(*value),
                ExprKind::EnumVariant { payload: None, .. }
                | ExprKind::Float(_)
                | ExprKind::Var(_) => true,
                ExprKind::UnOp(UnOp::Neg, value) if matches!(value.kind, ExprKind::Float(_)) => {
                    true
                }
                _ if grouped => return Err("expected a scalar or enum variant in OR pattern"),
                _ => true,
            }
        };
        unique.then_some(()).ok_or("duplicate match pattern")
    }
}

impl Pattern {
    fn expand(mut patterns: Vec<Self>, body: Vec<Stmt>, inout: bool, arms: &mut Vec<MatchArm>) {
        let last = patterns.pop().unwrap();
        for pattern in patterns {
            arms.push(pattern.arm(crate::copy::copy_block(&body), inout));
        }
        arms.push(last.arm(body, inout));
    }

    fn binds_move(&self) -> bool {
        self.binding.as_deref() == Some("move")
            || self
                .projections
                .iter()
                .any(|s| matches!(&s.kind, StmtKind::Let {name, ..} if name == "move"))
    }

    fn arm(mut self, body: Vec<Stmt>, inout: bool) -> MatchArm {
        self.projections.extend(body);
        MatchArm {
            inout,
            pattern: self.expr,
            binding: self.binding,
            body: self.projections,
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

    pub(super) fn if_let(&mut self, value: bool) -> Result<(Expr, Vec<MatchArm>), String> {
        self.expect(TokenKind::Let)?;
        let patterns = self.match_alternatives(false)?;
        let wildcard = patterns[0].expr.is_none();
        self.expect(TokenKind::Eq)?;
        let scrutinee = self.parse_expr_no_struct()?;
        let before = self.pos + self.expanded_pattern_tokens;
        let mut then_body = self.with_move_binding(patterns[0].binds_move(), Self::parse_block)?;
        self.charge_expansion(
            scrutinee.span,
            (self.pos + self.expanded_pattern_tokens - before).saturating_mul(patterns.len() - 1),
        )?;
        if wildcard && self.peek().kind == TokenKind::Else {
            return Err(self.pattern_error(self.peek().span, "unreachable else after wildcard"));
        }
        if value && self.peek().kind != TokenKind::Else {
            return Err(
                self.pattern_error(self.peek().span, "expected 'else' in if let expression")
            );
        }
        let mut else_body = self.else_block()?;
        if value {
            super::promote_tail_value_stmt(&mut then_body);
            super::promote_tail_value_stmt(&mut else_body);
        }
        let mut arms = Vec::new();
        Pattern::expand(patterns, then_body, false, &mut arms);
        if !wildcard {
            arms.push(MatchArm {
                inout: false,
                pattern: None,
                binding: None,
                body: else_body,
            });
        }
        Ok((scrutinee, arms))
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
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let start = self.peek().span;
            let alternatives = self.match_alternatives(inout)?;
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
            let binds_move = alternatives[0].binds_move();
            let guard = if guarded {
                self.advance();
                let saved = std::mem::replace(&mut self.allow_implies, false);
                let expr = self.with_move_binding(binds_move, Self::parse_expr_allow_struct);
                self.allow_implies = saved;
                Some(expr?)
            } else {
                None
            };
            self.expect(TokenKind::FatArrow)?;
            let body = self.with_move_binding(binds_move, &mut parse_body)?;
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
        self.lower_guards(scrutinee, cases, value)
    }

    fn charge_expansion(&mut self, span: Span, size: usize) -> Result<(), String> {
        self.expanded_pattern_tokens = self.expanded_pattern_tokens.saturating_add(size);
        if self.expanded_pattern_tokens > 1 << 16 {
            return Err(self.pattern_error(span, "expanded match patterns exceed size limit"));
        }
        Ok(())
    }

    fn match_alternatives(&mut self, inout: bool) -> Result<Vec<Pattern>, String> {
        let mut seen = PatternSet::default();
        let mut patterns = Vec::new();
        loop {
            let at = self.peek().span;
            let pattern = self.match_pattern(inout)?;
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

    fn pattern_error(&mut self, span: Span, message: &str) -> String {
        self.record_failure(span);
        format!("line {}:{}: {message}", span.line, span.col)
    }

    fn match_pattern(&mut self, inout: bool) -> Result<Pattern, String> {
        let expr = self.parse_match_pattern()?;
        let mut result = Pattern {
            expr,
            binding: None,
            names_payload: false,
            projections: Vec::new(),
        };
        if matches!(
            result.expr.as_ref().map(|e| &e.kind),
            Some(ExprKind::EnumVariant { .. })
        ) && self.peek().kind == TokenKind::LParen
        {
            let (binding, projections, names_payload) = self.unpack_bindings(
                true,
                if inout {
                    Ownership::Inout
                } else {
                    Ownership::Copy
                },
            )?;
            result.binding = (binding != "_").then_some(binding);
            result.names_payload = names_payload;
            result.projections = projections;
        }
        Ok(result)
    }

    fn unpack_bindings(
        &mut self,
        pattern: bool,
        ownership: Ownership,
    ) -> Result<(String, Vec<Stmt>, bool), String> {
        let span = self.expect(TokenKind::LParen)?.span;
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        loop {
            let (name, at) = self.expect_ident()?;
            reject_reserved_ident(&name, at)?;
            if name != "_" && !seen.insert(name.clone()) {
                self.record_failure(at);
                return Err(format!(
                    "line {}:{}: duplicate binding '{name}'",
                    at.line, at.col
                ));
            }
            names.push((name, at));
            if self.peek().kind != TokenKind::Comma {
                break;
            }
            self.advance();
            if self.peek().kind == TokenKind::RParen {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        let n = names.len();
        if n == 1 {
            if pattern {
                return Ok((names.remove(0).0, Vec::new(), !seen.is_empty()));
            }
            self.record_failure(span);
            return Err(arity_error(span));
        }
        self.tuples.entry(n).or_insert(span);
        let id = self.desugar_counter;
        self.desugar_counter += 1;
        let temp = format!("__word_unpack{n}_{id}");
        let projections = names
            .into_iter()
            .enumerate()
            .map(|(i, (name, span))| {
                let base = Expr {
                    kind: ExprKind::Var(temp.clone()),
                    span,
                };
                let value = Expr {
                    kind: ExprKind::FieldAccess(Box::new(base), i.to_string()),
                    span,
                };
                let name = if name == "_" {
                    format!("__word_ignore{id}_{i}")
                } else {
                    name
                };
                Stmt {
                    kind: StmtKind::Let {
                        name,
                        ownership,
                        ty: Type::Infer,
                        refinement: None,
                        value,
                    },
                    span,
                }
            })
            .collect();
        Ok((temp, projections, !seen.is_empty()))
    }

    pub(super) fn unpack_let(
        &mut self,
        span: Span,
        ownership: Ownership,
    ) -> Result<Vec<Stmt>, String> {
        let (name, projections, _) = self.unpack_bindings(
            false,
            match ownership {
                Ownership::View | Ownership::Inout => ownership,
                _ => Ownership::Copy,
            },
        )?;
        let ty = if self.peek().kind == TokenKind::Colon {
            self.advance();
            self.parse_unrefined_type("tuple binding")?
        } else {
            Type::Infer
        };
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        let mut stmts = vec![Stmt {
            kind: StmtKind::Let {
                name,
                ownership,
                ty,
                refinement: None,
                value,
            },
            span,
        }];
        stmts.extend(projections);
        Ok(stmts)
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
