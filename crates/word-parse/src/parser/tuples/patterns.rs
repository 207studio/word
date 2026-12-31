use super::{arity_error, reject_reserved_ident, HashSet, Parser, Pattern, TokenKind};
use word_ast::ast::*;
use word_ast::{ExpansionRole, NodeKey};

pub(super) fn binding(
    name: String,
    ownership: Ownership,
    ty: Type,
    value: Expr,
    span: Span,
) -> Stmt {
    Stmt {
        span,
        kind: StmtKind::Let {
            name,
            ownership,
            ty,
            refinement: None,
            value,
        },
    }
}

pub(super) fn var(name: String, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Var(name),
        span,
    }
}

fn project(base: &Expr, field: String, span: Span) -> Expr {
    Expr {
        kind: ExprKind::FieldAccess(Box::new(base.clone()), field),
        span,
    }
}

fn projection_mode(mode: Ownership) -> Ownership {
    match mode {
        Ownership::View | Ownership::Inout => mode,
        _ => Ownership::Copy,
    }
}

pub(super) fn irrefutable_product(expr: &Expr) -> bool {
    matches!(&expr.kind,ExprKind::StructLit{fields,..} if fields.iter().all(|(_,p)|matches!(p.kind,ExprKind::Var(_)) || irrefutable_product(p)))
}

fn flat_tuple(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::StructLit {name,fields,..}
        if tuple_arity(name).is_some() && fields.iter().all(|(_, e)| matches!(e.kind, ExprKind::Var(_))))
}

impl Parser {
    pub(in crate::parser) fn record_ahead(&mut self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_)) {
            return false;
        }
        let mut at = self.pos + 1;
        while self.kind_at(at) == Some(&TokenKind::ColonColon) {
            at += 1;
            if !matches!(self.kind_at(at), Some(TokenKind::Ident(_))) {
                break;
            }
            at += 1;
        }
        if self.kind_at(at) == Some(&TokenKind::Lt) {
            let Some((end, ..)) = self.generic_args_end(at) else {
                return false;
            };
            at = end;
        }
        self.kind_at(at) == Some(&TokenKind::LBrace)
    }

    fn tuple_pattern_ahead(&self) -> bool {
        let mut depth = 0;
        for token in &self.tokens[self.pos + 1..] {
            match token.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace if depth == 0 => break,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => depth -= 1,
                TokenKind::Comma if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }

    pub(in crate::parser) fn record_pattern(
        &mut self,
        name: String,
        type_args: Vec<Type>,
        span: Span,
    ) -> Result<Expr, String> {
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut seen = HashSet::new();
        while self.peek().kind != TokenKind::RBrace {
            if self.peek().kind == TokenKind::DotDot {
                let at = self.advance().span;
                fields.push(("..".into(), var("_".into(), at)));
                if self.peek().kind == TokenKind::Comma {
                    self.advance();
                }
                break;
            }
            let (key, at) = self.expect_member_ident()?;
            reject_reserved_ident(&key, at)?;
            if !seen.insert(key.clone()) {
                return Err(self.pattern_error(at, &format!("duplicate field '{key}' in pattern")));
            }
            let pat = if self.peek().kind == TokenKind::Colon {
                self.advance();
                self.pattern_node(true)?.unwrap()
            } else {
                var(key.clone(), at)
            };
            fields.push((key, pat));
            if self.peek().kind != TokenKind::Comma {
                break;
            }
            self.advance();
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Expr {
            span,
            kind: ExprKind::StructLit {
                name,
                fields,
                type_args,
            },
        })
    }

    fn pattern_list(&mut self, payload: bool) -> Result<Expr, String> {
        let span = self.expect(TokenKind::LParen)?.span;
        let mut args = Vec::new();
        loop {
            args.push(self.pattern_node(true)?.unwrap());
            if self.peek().kind != TokenKind::Comma {
                break;
            }
            self.advance();
            if self.peek().kind == TokenKind::RParen {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        if args.len() == 1 && !payload {
            self.record_failure(span);
            return Err(arity_error(span));
        }
        self.payload_expr(args, span)
    }

    fn pattern_node(&mut self, nested: bool) -> Result<Option<Expr>, String> {
        let span = self.peek().span;
        self.enter_depth(span)?;
        let result = self.pattern_inner(nested, span);
        self.leave_depth();
        result
    }

    fn pattern_inner(&mut self, nested: bool, span: Span) -> Result<Option<Expr>, String> {
        if self.peek().kind == TokenKind::LParen && (nested || self.tuple_pattern_ahead()) {
            return self.pattern_list(false).map(Some);
        }
        let saved = std::mem::replace(&mut self.allow_struct_lit, true);
        let expr = self.parse_match_pattern();
        self.allow_struct_lit = saved;
        let Some(mut expr) = expr? else {
            return Ok(nested.then(|| var("_".into(), span)));
        };
        if let ExprKind::EnumVariant { payload, .. } = &mut expr.kind {
            if self.peek().kind == TokenKind::LParen {
                let argument = self.pattern_list(true)?;
                if !matches!(
                    argument.kind,
                    ExprKind::Var(_)
                        | ExprKind::Bool(_)
                        | ExprKind::EnumVariant { .. }
                        | ExprKind::StructLit { .. }
                ) && argument.pattern_integer().is_none()
                    && argument.range_spec().is_none()
                {
                    return Err(self.pattern_error(argument.span, "E_TYPE_MISMATCH: expected a payload binding, literal, range or destructuring pattern"));
                }
                *payload = Some(Box::new(argument));
            }
        }
        if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
            let upper_closed = self.advance().kind == TokenKind::DotDotEq;
            let upper = self.parse_pattern_expr()?;
            let (Some(lo), Some(hi)) = (expr.pattern_integer(), upper.pattern_integer()) else {
                return Err(self.pattern_error(
                    span,
                    "E_TYPE_MISMATCH: range patterns require integer literal bounds",
                ));
            };
            if lo > hi || (!upper_closed && lo == hi) {
                return Err(self.pattern_error(span, "empty range pattern"));
            }
            expr = RangeSpec {
                lower: expr,
                upper,
                upper_closed,
                subject: Subject::Binding(()),
                origin: NodeKey {
                    source_item: (span.file_id, u32::MAX),
                    lexical_child_path: vec![span.line as u32, span.col as u32],
                    expansion_role: ExpansionRole::Written,
                },
            }
            .into_predicate(span);
        }
        Ok(Some(expr))
    }

    pub(super) fn match_pattern(&mut self) -> Result<Pattern, String> {
        let expr = self.pattern_node(false)?;
        let mut names = HashSet::new();
        if let Some(e) = &expr {
            for (name, span) in e.pattern_bindings() {
                reject_reserved_ident(name, span)?;
                if !names.insert(name.to_owned()) {
                    return Err(self.pattern_error(span, &format!("duplicate binding '{name}'")));
                }
            }
        }
        Ok(Pattern { expr, names })
    }

    fn tuple_projections(
        &mut self,
        fields: Vec<(String, Expr)>,
        mode: Ownership,
    ) -> (String, Vec<Stmt>) {
        let id = self.desugar_counter;
        self.desugar_counter += 1;
        let temp = format!("__word_unpack{}_{id}", fields.len());
        let projections = fields
            .into_iter()
            .map(|(field, e)| {
                let ExprKind::Var(mut name) = e.kind else {
                    unreachable!()
                };
                if name == "_" {
                    name = format!("__word_ignore{id}_{field}");
                }
                let value = project(&var(temp.clone(), e.span), field, e.span);
                binding(name, mode, Type::Infer, value, e.span)
            })
            .collect();
        (temp, projections)
    }

    pub(super) fn simple_payload(&mut self, arm: &mut MatchArm) {
        let Some(Expr {
            kind: ExprKind::EnumVariant { payload, .. },
            ..
        }) = &mut arm.pattern
        else {
            return;
        };
        let Some(pat) = payload.take() else {
            return;
        };
        match pat.kind {
            ExprKind::Var(name) => arm.binding = (name != "_").then_some(name),
            ExprKind::StructLit { fields, .. } => {
                let (name, mut projections) = self.tuple_projections(
                    fields,
                    if arm.inout {
                        Ownership::Inout
                    } else {
                        Ownership::Copy
                    },
                );
                arm.binding = Some(name);
                projections.append(&mut arm.body);
                arm.body = projections;
            }
            _ => unreachable!(),
        }
    }

    pub(in crate::parser) fn unpack_let(
        &mut self,
        span: Span,
        ownership: Ownership,
    ) -> Result<Vec<Stmt>, String> {
        let mut pattern = if self.peek().kind == TokenKind::LParen {
            self.pattern_list(false)?
        } else {
            let at = self.peek().span;
            self.pattern_node(false)?
                .ok_or_else(|| self.pattern_error(at, "expected a struct name before '{'"))?
        };
        let ty = if self.peek().kind == TokenKind::Colon {
            self.advance();
            self.parse_unrefined_type("destructuring binding")?
        } else {
            Type::Infer
        };
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        let mut names = HashSet::new();
        for (name, at) in pattern.pattern_bindings() {
            reject_reserved_ident(name, at)?;
            if !names.insert(name) {
                return Err(self.pattern_error(at, &format!("duplicate binding '{name}'")));
            }
        }
        let mode = projection_mode(ownership);
        if flat_tuple(&pattern) {
            let ExprKind::StructLit { fields, .. } = pattern.kind else {
                unreachable!()
            };
            let (name, mut projections) = self.tuple_projections(fields, mode);
            projections.insert(0, binding(name, ownership, ty, value, span));
            return Ok(projections);
        }
        let mut out = Vec::new();
        let base = if matches!(value.kind, ExprKind::Var(_))
            && ty == Type::Infer
            && ownership == Ownership::Copy
        {
            value
        } else {
            let name = self.fresh_local("unpack");
            out.push(binding(name.clone(), ownership, ty, value, span));
            var(name, span)
        };
        let mut projections = Vec::new();
        self.destructure(&mut pattern, &base, mode, &mut projections)?;
        projections.sort_by_key(|s| matches!((&s.kind,&base.kind),(StmtKind::Let {name,..},ExprKind::Var(root)) if name==root));
        out.push(Stmt {
            span,
            kind: StmtKind::Match {
                scrutinee: base,
                arms: vec![MatchArm {
                    origin: Default::default(),
                    inout: false,
                    pattern: Some(pattern),
                    binding: None,
                    body: Vec::new(),
                }],
            },
        });
        out.extend(projections);
        Ok(out)
    }

    fn destructure(
        &mut self,
        pat: &mut Expr,
        base: &Expr,
        mode: Ownership,
        out: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        match &mut pat.kind {
            ExprKind::StructLit { name, fields, .. }
                if tuple_arity(name).is_some() && mode == Ownership::Copy =>
            {
                let parts = fields
                    .iter()
                    .map(|(field, p)| (field.clone(), var(self.fresh_local("part"), p.span)))
                    .collect::<Vec<_>>();
                let (name, projections) = self.tuple_projections(parts.clone(), mode);
                out.push(binding(name, mode, Type::Infer, base.clone(), pat.span));
                out.extend(projections);
                for ((_, p), (_, source)) in fields.iter_mut().zip(parts) {
                    self.destructure(p, &source, mode, out)?;
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (field, p) in fields {
                    self.destructure(p, &project(base, field.clone(), p.span), mode, out)?;
                }
            }
            ExprKind::Var(name) => {
                if name != "_" {
                    out.push(binding(
                        name.clone(),
                        mode,
                        Type::Infer,
                        base.clone(),
                        pat.span,
                    ));
                    *name = "_".into();
                }
            }
            _ => return Err(self.pattern_error(pat.span, "refutable pattern in let binding")),
        }
        Ok(())
    }
}
