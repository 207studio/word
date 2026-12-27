use super::{reject_reserved_ident, Parser, TokenKind};
use std::collections::HashSet;
use word_ast::ast::*;

pub(super) struct Pattern {
    expr: Option<Expr>,
    binding: Option<String>,
    projections: Vec<Stmt>,
}

impl Pattern {
    pub(super) fn binds_move(&self) -> bool {
        self.binding.as_deref() == Some("move")
            || self
                .projections
                .iter()
                .any(|s| matches!(&s.kind, StmtKind::Let {name, ..} if name == "move"))
    }

    pub(super) fn arm(mut self, body: Vec<Stmt>, inout: bool) -> MatchArm {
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

    pub(super) fn match_pattern(&mut self, inout: bool) -> Result<Pattern, String> {
        let expr = self.parse_match_pattern()?;
        let mut result = Pattern {
            expr,
            binding: None,
            projections: Vec::new(),
        };
        if matches!(
            result.expr.as_ref().map(|e| &e.kind),
            Some(ExprKind::EnumVariant { .. })
        ) && self.peek().kind == TokenKind::LParen
        {
            let (binding, projections) = self.unpack_bindings(
                true,
                if inout {
                    Ownership::Inout
                } else {
                    Ownership::Copy
                },
            )?;
            result.binding = (binding != "_").then_some(binding);
            result.projections = projections;
        }
        Ok(result)
    }

    fn unpack_bindings(
        &mut self,
        pattern: bool,
        ownership: Ownership,
    ) -> Result<(String, Vec<Stmt>), String> {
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
                return Ok((names.remove(0).0, Vec::new()));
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
        Ok((temp, projections))
    }

    pub(super) fn unpack_let(
        &mut self,
        span: Span,
        ownership: Ownership,
    ) -> Result<Vec<Stmt>, String> {
        let (name, projections) = self.unpack_bindings(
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
