use super::{length_const, Parser, TokenKind};
use word_ast::{BoundLit, ExpansionRole, Expr, ExprKind, NodeKey, RangeSpec, Span, Subject, Type};

const POSITIONAL_RANGE_ITEM: u32 = u32::MAX - 1;

impl Parser {
    pub(super) fn range_separator(&mut self) -> Result<Option<usize>, String> {
        let mut depth = 0;
        let mut separator = None;
        let mut question = None;
        for (pos, token) in self.tokens.iter().enumerate().skip(self.pos + 1) {
            match token.kind {
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                TokenKind::In | TokenKind::Let if depth == 0 && separator.is_none() => {
                    return Ok(None)
                }
                TokenKind::Question if question.is_none() => question = Some(token.span),
                TokenKind::DotDot | TokenKind::DotDotEq if depth == 0 => {
                    if separator.replace(pos).is_some() {
                        let span = token.span;
                        self.record_failure(span);
                        return Err(format!(
                            "line {}:{}: expected only one range separator",
                            span.line, span.col
                        ));
                    }
                }
                _ => {}
            }
        }
        if let (Some(_), Some(span)) = (separator, question) {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: E_TYPE_MISMATCH: `?` is not allowed in a range bound [file_id={}]",
                span.line, span.col, span.file_id
            ));
        }
        Ok(separator)
    }

    pub(super) fn parse_refinement_body(
        &mut self,
        ty: &Type,
        subject: Subject,
    ) -> Result<Expr, String> {
        let Some(separator) = self.range_separator()? else {
            let saved = std::mem::replace(&mut self.in_predicate, true);
            let pred = if matches!(subject, Subject::Return(_)) {
                self.parse_postcondition()
            } else {
                self.expect(TokenKind::LBrace)?;
                self.parse_expr().and_then(|expr| {
                    self.expect(TokenKind::RBrace)?;
                    Ok(expr)
                })
            };
            self.in_predicate = saved;
            return pred;
        };
        let start = self.pos;
        let span = self.expect(TokenKind::LBrace)?.span;
        let opaque = matches!(ty, Type::Struct(n) if self.is_opaque_type(n));
        if !opaque && (!ty.is_integer() || *ty == Type::Usize) {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: range refinement requires a fixed-width integer type",
                span.line, span.col
            ));
        }
        let alias = subject == Subject::AliasParam;
        let lower = self.parse_range_bound(ty, alias)?;
        if self.pos != separator {
            let at = self.peek().span;
            return Err(format!(
                "line {}:{}: expected '..' or '..=' after range bound",
                at.line, at.col
            ));
        }
        let upper_closed = self.advance().kind == TokenKind::DotDotEq;
        let upper = self.parse_range_bound(ty, alias)?;
        self.expect(TokenKind::RBrace)?;
        if let (Some(lo), Some(hi)) = (literal_value(&lower), literal_value(&upper)) {
            if lo > hi || (lo == hi && !upper_closed) {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: empty range refinement",
                    span.line, span.col
                ));
            }
        }
        let fallback = || NodeKey {
            source_item: (span.file_id, POSITIONAL_RANGE_ITEM),
            lexical_child_path: vec![span.line as u32, span.col as u32],
            expansion_role: ExpansionRole::Written,
        };
        let can_reparent = self.depth > self.stmt_depth;
        let origin = match &mut self.tracking {
            Some(t) => t.range_site(
                start,
                separator,
                self.pos,
                (alias || can_reparent).then(fallback),
            ),
            None => fallback(),
        };
        Ok(RangeSpec {
            lower,
            upper,
            upper_closed,
            subject,
            origin,
        }
        .into_predicate(span))
    }

    fn parse_range_bound(&mut self, ty: &Type, alias: bool) -> Result<Expr, String> {
        let span = self.peek().span;
        let negative = self.peek().kind == TokenKind::Minus;
        if negative {
            self.advance();
        }
        let value = match self.advance().kind {
            TokenKind::Int(n) => i128::from(n),
            TokenKind::IntMinMag => i128::from(i64::MIN.unsigned_abs()),
            TokenKind::WideMagnitude(n) => i128::from(n),
            TokenKind::Ident(first) if !negative => {
                let name = self.finish_qualified_ident(first)?;
                if !alias {
                    return self.range_path(name, span);
                }
                let kind = self.local_const_exprs.get(&name);
                let deferred = self.peek().kind != TokenKind::Dot
                    && (self.opaque_names || self.module_const_names.contains(&name));
                match kind {
                    Some(ExprKind::Cast(_, Type::Usize)) => {
                        self.record_failure(span);
                        return Err(format!(
                            "line {}:{}: range bound '{}' must have a fixed-width integer type",
                            span.line, span.col, name
                        ));
                    }
                    None | Some(ExprKind::Cast(_, Type::U64)) if deferred => {
                        return self.range_path(name, span);
                    }
                    Some(ExprKind::SpecInt(BoundLit(n))) => *n,
                    _ => i128::from(kind.and_then(length_const).ok_or_else(|| {
                        self.record_failure(span);
                        format!(
                            "line {}:{}: type alias range bound '{}' must be an integer constant",
                            span.line, span.col, name
                        )
                    })?),
                }
            }
            _ => {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: expected integer literal, name or visible path as range bound",
                    span.line, span.col
                ));
            }
        };
        let value = if negative { -value } else { value };
        if ty
            .int_bounds()
            .is_some_and(|(lo, hi)| !(lo..=hi).contains(&value))
        {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: range bound {} is outside {}",
                span.line,
                span.col,
                value,
                ty.display()
            ));
        }
        let kind = match i64::try_from(value) {
            Ok(n) => ExprKind::Int(n),
            Err(_) => ExprKind::SpecInt(BoundLit(value)),
        };
        Ok(Expr { kind, span })
    }

    fn range_path(&mut self, name: String, span: Span) -> Result<Expr, String> {
        if let Some((prefix, last)) = name.rsplit_once("::") {
            return Ok(Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: prefix.into(),
                    variant: last.into(),
                    payload: None,
                    type_args: Vec::new(),
                },
                span,
            });
        }
        let mut path = Expr {
            kind: ExprKind::Var(name),
            span,
        };
        let mut depth = 0;
        while self.peek().kind == TokenKind::Dot {
            let span = self.advance().span;
            depth += 1;
            self.check_chain(depth, "range path", span)?;
            let (field, _) = self.field_name()?;
            path = Expr {
                kind: ExprKind::FieldAccess(Box::new(path), field),
                span,
            };
        }
        Ok(path)
    }
}

pub(super) fn literal_value(expr: &Expr) -> Option<i128> {
    match expr.kind {
        ExprKind::Int(n) => Some(i128::from(n)),
        ExprKind::SpecInt(BoundLit(n)) => Some(n),
        _ => None,
    }
}
