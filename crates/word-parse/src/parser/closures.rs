use super::{
    promote_tail_value_stmt, ranges::literal_value, reject_reserved_ident, Parser, TokenKind,
};
use std::collections::HashSet;
use word_ast::ast::*;

impl Parser {
    pub(super) fn closure_ahead(&self) -> bool {
        let shadowed = self.move_bound
            || self.module_const_names.contains("move")
            || self.local_const_exprs.contains_key("move");
        if self.peek().kind != TokenKind::Pipe {
            return self.peek().kind == TokenKind::OrOr
                && (!shadowed
                    || matches!(
                        self.kind_at(self.pos + 1),
                        Some(TokenKind::LBrace | TokenKind::Arrow)
                    ));
        }
        let mut pos = self.pos + 1;
        while let Some(TokenKind::Ident(name)) = self.kind_at(pos) {
            match self.kind_at(pos + 1) {
                Some(TokenKind::Colon) => return true,
                Some(TokenKind::Pipe) => {
                    return !shadowed
                        || matches!(
                            self.kind_at(pos + 2),
                            Some(TokenKind::LBrace | TokenKind::Arrow)
                        )
                }
                Some(TokenKind::Comma) if !shadowed => pos += 2,
                Some(TokenKind::Ident(_)) => return name == "inout",
                _ => return false,
            }
        }
        matches!(
            self.kind_at(pos),
            Some(TokenKind::Own | TokenKind::View | TokenKind::Pipe)
        )
    }

    pub(super) fn parse_bound(&mut self) -> Result<Bound, String> {
        let (first, span) = self.expect_ident()?;
        if self.peek().kind == TokenKind::LParen {
            let kind = match first.as_str() {
                "Fn" => CallableKind::Fn,
                "FnMut" => CallableKind::FnMut,
                "FnOnce" => CallableKind::FnOnce,
                _ => {
                    self.record_failure(span);
                    return Err(format!(
                        "line {}:{}: expected Fn, FnMut or FnOnce for callable bound",
                        span.line, span.col
                    ));
                }
            };
            return self.parse_callable_bound(kind, span);
        }
        let iface = self.finish_qualified_ident(first)?;
        let args = if self.peek().kind == TokenKind::Lt {
            self.parse_type_args()?
        } else {
            Vec::new()
        };
        Ok(Bound::Interface(TypeBound { iface, args, span }))
    }

    pub(super) fn parse_callable_bound(
        &mut self,
        kind: CallableKind,
        span: Span,
    ) -> Result<Bound, String> {
        self.expect(TokenKind::LParen)?;
        let mut inputs = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            let ownership = self.parameter_mode(true);
            let CallableResult { ty, refinement } = self.callable_type(false)?;
            inputs.push(CallableParam {
                ownership,
                ty,
                refinement,
            });
            if self.peek().kind != TokenKind::Comma {
                break;
            }
            self.advance();
        }
        self.expect(TokenKind::RParen)?;
        self.expect(TokenKind::Arrow)?;
        let result = self.callable_type(false)?;
        let mut allowed_effects = Vec::new();
        if self.peek().kind == TokenKind::Eff {
            self.parse_effect_clause(&mut allowed_effects)?;
        }
        Ok(Bound::Callable(CallableBound {
            kind,
            inputs,
            result,
            allowed_effects,
            span,
        }))
    }

    pub(super) fn parameter_mode(&mut self, unnamed: bool) -> Ownership {
        let mode = match &self.peek().kind {
            TokenKind::Own => Ownership::Own,
            TokenKind::View => Ownership::View,
            TokenKind::Ident(s)
                if s == "inout"
                    && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(_))) =>
            {
                Ownership::Inout
            }
            TokenKind::Ident(s)
                if s == "inout"
                    && unnamed
                    && matches!(
                        self.peek_next().map(|t| &t.kind),
                        Some(
                            TokenKind::I64
                                | TokenKind::Fn
                                | TokenKind::Bool
                                | TokenKind::LBracket
                                | TokenKind::LParen
                        )
                    ) =>
            {
                Ownership::Inout
            }
            _ => return Ownership::Copy,
        };
        self.advance();
        mode
    }

    fn callable_type(&mut self, before_body: bool) -> Result<CallableResult, String> {
        let (ty, mut predicate) = self.parse_type_with_refinement()?;
        let span = self.peek().span;
        let invalid = || {
            format!("line {}:{}: callable refinement requires a closed range with integer literal endpoints", span.line, span.col)
        };
        let separator =
            self.pos + 2 + usize::from(self.kind_at(self.pos + 1) == Some(&TokenKind::Minus));
        if self.peek().kind == TokenKind::LBrace
            && (!before_body
                || matches!(
                    self.kind_at(separator),
                    Some(TokenKind::DotDot | TokenKind::DotDotEq)
                ))
        {
            if predicate.is_some() {
                return Err(invalid());
            }
            predicate = Some(self.parse_refinement_body(&ty, Subject::Param(()))?);
        }
        let refinement = if let Some(expr) = predicate {
            let range = expr.range_spec().ok_or_else(invalid)?;
            Some(CallableRange {
                lower: literal_value(range.lower).ok_or_else(invalid)?,
                upper: literal_value(range.upper).ok_or_else(invalid)?,
                upper_closed: range.upper_closed,
            })
        } else {
            None
        };
        Ok(CallableResult { ty, refinement })
    }

    pub(super) fn parse_closure(
        &mut self,
        origin: Span,
        move_kw: bool,
        open: TokenKind,
    ) -> Result<Expr, String> {
        let mut params = Vec::new();
        if open == TokenKind::Pipe {
            let mut names = HashSet::new();
            while self.peek().kind != TokenKind::Pipe {
                self.start_node();
                let ownership = self.parameter_mode(false);
                let (name, origin) = self.expect_ident()?;
                reject_reserved_ident(&name, origin)?;
                if !names.insert(name.clone()) {
                    self.record_failure(origin);
                    return Err(format!(
                        "line {}:{}: duplicate closure parameter '{}'",
                        origin.line, origin.col, name
                    ));
                }
                let (ty, refinement) = if self.peek().kind == TokenKind::Colon {
                    self.advance();
                    let hint = self.callable_type(false)?;
                    (Some(hint.ty), hint.refinement)
                } else {
                    (None, None)
                };
                self.finish_node();
                params.push(ClosureParam {
                    name,
                    ty,
                    ownership,
                    refinement,
                    origin,
                });
                if self.peek().kind != TokenKind::Comma {
                    break;
                }
                self.advance();
            }
            self.expect(TokenKind::Pipe)?;
        }
        let result_hint = if self.peek().kind == TokenKind::Arrow {
            self.advance();
            Some(self.callable_type(true)?)
        } else {
            None
        };
        let saved = std::mem::take(&mut self.in_postcondition);
        let integer_return = result_hint
            .as_ref()
            .map(|r| &r.ty)
            .filter(|ty| ty.is_integer())
            .cloned();
        let outer_return = std::mem::replace(&mut self.integer_return, integer_return);
        let param_names = params.iter().map(|p| p.name.clone()).collect::<Vec<_>>();
        let body = self.with_local_bindings(param_names, |parser| {
            if parser.peek().kind == TokenKind::LBrace {
                parser.parse_block().map(|mut body| {
                    promote_tail_value_stmt(&mut body);
                    ClosureBody::Block(body)
                })
            } else {
                parser.parse_expr().map(ClosureBody::Expr)
            }
        });
        self.in_postcondition = saved;
        self.integer_return = outer_return;
        Ok(Expr {
            kind: ExprKind::Closure(Box::new(ClosureExpr {
                lexical_path: Vec::new(),
                move_kw,
                params,
                result_hint,
                body: body?,
                origin,
            })),
            span: origin,
        })
    }
}
