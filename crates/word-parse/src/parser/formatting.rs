use super::*;

impl Parser {
    pub(super) fn parse_format(&mut self, text: &str, span: Span) -> Result<Expr, String> {
        self.expr_height.extend(3, 3, span)?;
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
        while let Some(c) = chars.next() {
            match c {
                '{' | '}' if chars.as_str().starts_with(c) => {
                    chars.next();
                    literal.push(c);
                }
                '}' => return Err(self.pattern_error(span, "unmatched '}' in format string")),
                '{' => {
                    flush(&mut body, &mut literal);
                    let Some((capture, rest)) = chars.as_str().split_once('}') else {
                        return Err(self.pattern_error(span, "unclosed '{' in format string"));
                    };
                    chars = rest.chars();
                    let tokens = crate::lexer::tokenize(capture);
                    if !matches!(tokens.as_deref(), Ok([Token { kind: TokenKind::Ident(id), .. }, _]) if id == capture)
                    {
                        return Err(
                            self.pattern_error(span, "expected an identifier in format string")
                        );
                    }
                    reject_reserved_ident(capture, span)?;
                    self.charge_expansion(span, 2)?;
                    body.push(push("__format_push", expr(ExprKind::Var(capture.into()))));
                }
                _ => literal.push(c),
            }
        }
        flush(&mut body, &mut literal);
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
