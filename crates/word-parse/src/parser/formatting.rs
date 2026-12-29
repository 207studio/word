use super::*;

impl Parser {
    fn swap_context(&mut self, other: &mut Self) {
        use std::mem::swap;
        swap(self, other);
        swap(&mut self.tokens, &mut other.tokens);
        swap(&mut self.pos, &mut other.pos);
        swap(&mut self.tracking, &mut other.tracking);
        swap(&mut self.not_type_lists, &mut other.not_type_lists);
        swap(
            &mut self.generated_conflicts,
            &mut other.generated_conflicts,
        );
        swap(&mut self.allow_struct_lit, &mut other.allow_struct_lit);
    }

    fn parse_capture(&mut self, capture: &str, start: Span) -> Result<Expr, String> {
        let tokens = crate::lexer::tokenize_at(capture, start)?;
        if tokens.len() == 1 {
            return Err(self.pattern_error(start, "empty expression in format string"));
        }
        let mut child = Self::new_with_file(tokens, start.file_id);
        self.swap_context(&mut child);
        let result = child.parse_complete_expr();
        let at = child.peek().span;
        self.swap_context(&mut child);
        result.inspect_err(|_| self.record_failure(at))
    }

    pub(super) fn parse_format(&mut self, text: &str, span: Span) -> Result<Expr, String> {
        let name = self.internal_name("format");
        let expr = |kind| Expr { kind, span };
        let output = || expr(ExprKind::Var(name.clone()));
        let statement = |value| Stmt {
            kind: StmtKind::Expr(value),
            span,
        };
        let push = |method: &str, part| {
            statement(expr(ExprKind::MethodCall {
                receiver: Box::new(output()),
                method: method.into(),
                args: vec![part],
                type_args: Vec::new(),
            }))
        };
        let mut body = vec![Stmt {
            kind: StmtKind::Let {
                name: name.clone(),
                ownership: Ownership::Own,
                ty: Type::Infer,
                refinement: None,
                value: expr(ExprKind::Call {
                    callee: "std_collections::string_new".into(),
                    args: Vec::new(),
                    type_args: Vec::new(),
                }),
            },
            span,
        }];
        let flush = |body: &mut Vec<Stmt>, text: &mut String| {
            if !text.is_empty() {
                body.push(push("push_str", expr(ExprKind::Str(std::mem::take(text)))));
            }
        };
        let mut literal = String::new();
        let mut chars = text.chars();
        let mut start = Span::with_file(span.file_id, span.line, span.col + 2);
        let mut offset = 0;
        while let Some(c) = chars.next() {
            match c {
                '{' | '}' if chars.as_str().starts_with(c) => {
                    chars.next();
                    literal.push(c);
                }
                '}' => return Err(self.pattern_error(span, "unmatched '}' in format string")),
                '{' => {
                    flush(&mut body, &mut literal);
                    let rest = chars.as_str();
                    let Some((capture, tail)) = crate::lexer::format_capture(rest) else {
                        return Err(self.pattern_error(span, "unclosed '{' in format string"));
                    };
                    let at = text.len() - rest.len();
                    for c in text[offset..at].chars() {
                        if c == '\n' {
                            start.line += 1;
                            start.col = 1;
                        } else {
                            start.col += 1;
                        }
                    }
                    offset = at;
                    let value = self.parse_capture(&capture, start)?;
                    chars = tail.chars();
                    self.charge_expansion(span, 2)?;
                    body.push(push("__format_push", value));
                }
                '\\' => literal.push(crate::lexer::unescape(chars.next().unwrap_or(c))),
                _ => literal.push(c),
            }
        }
        flush(&mut body, &mut literal);
        self.expr_height.extend(3, 3, span)?;
        body.push(statement(output()));
        Ok(expr(ExprKind::MatchExpr {
            scrutinee: Box::new(expr(ExprKind::Bool(true))),
            arms: vec![MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body,
            }],
        }))
    }
}
