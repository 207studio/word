use super::*;

struct FnHead {
    is_pub: bool,
    span: Span,
    name: String,
    type_params: Vec<String>,
    params: Vec<Param>,
    ret_ty: Type,
    ret_refinement: Option<Expr>,
}

struct FnClauses {
    effects: Vec<String>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    decreases: Option<Expr>,
}

impl Parser {
    pub(super) fn parse_postcondition(&mut self) -> Result<Expr, String> {
        let braced = self.advance().kind == TokenKind::LBrace;
        let prev = std::mem::replace(&mut self.in_postcondition, true);
        let result = if braced {
            self.parse_expr()
        } else {
            self.parse_expr_no_struct()
        };
        self.in_postcondition = prev;
        let expr = result?;
        if braced {
            self.expect(TokenKind::RBrace)?;
        }
        Ok(expr)
    }

    pub(super) fn parse_fn(&mut self, is_pub: bool, proof: bool) -> Result<FnDecl, String> {
        let fn_tok = self.expect(TokenKind::Fn)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let mut generics = self.parse_type_params_with_bounds()?;
        let params = self.parse_params(Some(&mut generics), proof)?;
        let (type_params, type_bounds) = generics;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(true, proof)?;
        let mut f = self.parse_fn_tail(FnHead {
            is_pub,
            span: fn_tok.span,
            name,
            type_params,
            params,
            ret_ty,
            ret_refinement,
        })?;
        f.ret_ownership = ret_ownership;
        f.type_bounds = type_bounds;
        Ok(f)
    }

    fn parse_params(
        &mut self,
        mut generics: Option<&mut BoundedTypeParams>,
        proof: bool,
    ) -> Result<Vec<Param>, String> {
        if let Some((names, _)) = &generics {
            self.type_params.clone_from(names);
        }
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            self.start_node();
            let p_span = self.peek().span;
            self.check_borrow_syntax()?;
            let ownership = self.parameter_mode(false);
            let (pname, p_id_span) = self.expect_ident()?;
            reject_reserved_ident(&pname, p_id_span)?;
            let (ty, refinement) = if pname == "self" && self.peek().kind != TokenKind::Colon {
                let Some(ref self_ty) = self.self_ty else {
                    self.record_failure(p_span);
                    return Err(format!(
                        "line {}:{}: shorthand `self` parameter is only valid inside `impl` blocks",
                        p_span.line, p_span.col
                    ));
                };
                (copy_type(self_ty), None)
            } else {
                self.expect(TokenKind::Colon)?;
                if let (TokenKind::Fn, Some((names, bounds))) =
                    (&self.peek().kind, generics.as_deref_mut())
                {
                    let span = self.advance().span;
                    let bound = self.parse_callable_bound(CallableKind::Fn, span)?;
                    let name = format!("$callback{}", params.len());
                    names.push(name.clone());
                    bounds.push((name.clone(), vec![bound]));
                    (Type::TypeParam(name), None)
                } else if self.peek().kind == TokenKind::Fn {
                    return Err(format!(
                        "line {}:{}: function parameters require a WORD function body",
                        p_span.line, p_span.col
                    ));
                } else if proof && self.peek_proof_collection() {
                    (self.parse_proof_type("proof parameter")?, None)
                } else {
                    self.parse_type_with_opt_refinement(Subject::Param(()))?
                }
            };
            let eff_own = if ty.is_linear() && ownership == Ownership::Copy {
                Ownership::Own
            } else {
                ownership
            };
            self.finish_node();
            params.push(Param {
                name: pname,
                ownership: eff_own,
                ty,
                refinement,
                span: p_span,
            });
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok(params)
    }

    fn parse_return_type(
        &mut self,
        may_have_body: bool,
        proof: bool,
    ) -> Result<(Ownership, Type, Option<Expr>), String> {
        let mut ownership = Ownership::Copy;
        let (ret_ty, ret_refinement) = if self.peek().kind == TokenKind::Arrow {
            self.advance();
            if self.peek().kind == TokenKind::View {
                self.advance();
                ownership = Ownership::View;
            } else if self.peek_contextual("inout")
                && matches!(
                    self.peek_next().map(|t| &t.kind),
                    Some(
                        TokenKind::Ident(_)
                            | TokenKind::I64
                            | TokenKind::Bool
                            | TokenKind::LBracket
                            | TokenKind::LParen
                    )
                )
            {
                self.advance();
                ownership = Ownership::Inout;
            }
            let (ty, mut refinement) = if proof && self.peek_proof_collection() {
                (self.parse_proof_type("proof result")?, None)
            } else {
                self.parse_type_with_refinement()?
            };
            if self.peek().kind == TokenKind::LBrace
                && (!may_have_body || self.looks_like_refinement_brace())
            {
                let pred = self.parse_refinement_body(&ty, Subject::Return(()))?;
                refinement = Some(combine_refinement(refinement, pred)?);
            }
            (ty, refinement)
        } else {
            (Type::Unit, None)
        };
        Ok((ownership, ret_ty, ret_refinement))
    }

    fn parse_fn_tail(&mut self, head: FnHead) -> Result<FnDecl, String> {
        let clauses = self.parse_fn_clauses(&head)?;
        self.parse_fn_body(head, clauses)
    }

    fn check_contract_keyword(&mut self) -> Result<(), String> {
        if self.peek_contextual("requires") || self.peek_contextual("ensures") {
            return Err(self.syntax_error(
                "use `req` and `ens` instead of `requires`/`ensures` in WORD contracts",
            ));
        }
        Ok(())
    }

    fn parse_fn_clauses(&mut self, head: &FnHead) -> Result<FnClauses, String> {
        let FnHead { name, params, .. } = head;
        let outer_move = self.move_bound;
        self.move_bound |= params.iter().any(|p| p.name == "move");
        let mut effects = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut decreases = None;

        loop {
            match self.peek().kind {
                TokenKind::Eff => self.parse_effect_clause(&mut effects)?,
                TokenKind::Req => {
                    self.advance();
                    requires.push(self.parse_expr_no_struct()?);
                }
                TokenKind::Ens => ensures.push(self.parse_postcondition()?),
                TokenKind::Dec => {
                    self.advance();
                    if decreases.is_some() {
                        return Err(format!(
                            "line {}, col {}: duplicate `dec` clause on function '{}'",
                            self.peek().span.line,
                            self.peek().span.col,
                            name
                        ));
                    }
                    decreases = Some(self.parse_expr_no_struct()?);
                }
                _ => break,
            }
        }

        self.check_contract_keyword()?;
        self.move_bound = outer_move;
        Ok(FnClauses {
            effects,
            requires,
            ensures,
            decreases,
        })
    }

    fn parse_fn_body(&mut self, head: FnHead, clauses: FnClauses) -> Result<FnDecl, String> {
        let FnHead {
            is_pub,
            span,
            name,
            type_params,
            params,
            ret_ty,
            ret_refinement,
        } = head;
        let FnClauses {
            effects,
            requires,
            ensures,
            decreases,
        } = clauses;
        let outer_move = self.move_bound;
        self.move_bound |= params.iter().any(|p| p.name == "move");
        let saved = std::mem::replace(
            &mut self.integer_return,
            ret_ty.is_integer().then(|| ret_ty.clone()),
        );
        let param_names = params.iter().map(|p| p.name.clone()).collect::<Vec<_>>();
        let body = self.with_local_bindings(param_names, Self::parse_block);
        self.integer_return = saved;
        self.move_bound = outer_move;
        let body = body?;
        if ret_ty.is_stored_fn() && !super::statements::block_produces_value_or_diverges(&body) {
            return Err(format!(
                "line {}:{}: missing function result",
                span.line, span.col
            ));
        }
        self.type_params.clear();
        Ok(FnDecl {
            is_lemma: false,
            is_ghost: false,
            is_pub,
            crate_name: String::new(),
            name,
            params,
            ret_ty,
            ret_ownership: Ownership::Copy,
            ret_refinement,
            effects,
            requires,
            ensures,
            decreases,
            body,
            type_params,
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_extern_c: false,
            span,
        })
    }

    pub(super) fn parse_iface(&mut self, is_pub: bool) -> Result<IfaceDecl, String> {
        let span = self.advance().span;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let type_params = self.parse_type_params()?;
        let mut scoped_tps = type_params.clone();
        scoped_tps.push("Self".to_string());
        let saved_tps = std::mem::replace(&mut self.type_params, scoped_tps);
        let saved_self = self.self_ty.replace(Type::TypeParam("Self".to_string()));
        self.expect(TokenKind::LBrace)?;
        let mut methods = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let mspan = self.expect(TokenKind::Fn)?.span;
            let (mname, mnspan) = self.expect_member_ident()?;
            reject_reserved_ident(&mname, mnspan)?;
            let params = self.parse_params(None, false)?;
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(false, false)?;
            let mut effects = Vec::new();
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            let mut decreases = None;
            loop {
                match self.peek().kind {
                    TokenKind::Eff => self.parse_effect_clause(&mut effects)?,
                    TokenKind::Req => {
                        self.advance();
                        requires.push(self.parse_expr_no_struct()?);
                    }
                    TokenKind::Ens => ensures.push(self.parse_postcondition()?),
                    TokenKind::Dec => {
                        self.advance();
                        decreases = Some(self.parse_expr_no_struct()?);
                    }
                    _ => break,
                }
            }
            self.check_contract_keyword()?;
            self.eat_optional_semi();
            methods.push(IfaceMethodDecl {
                name: mname,
                params,
                ret_ty,
                ret_ownership,
                ret_refinement,
                effects,
                requires,
                ensures,
                decreases,
                span: mspan,
            });
        }
        self.expect(TokenKind::RBrace)?;
        self.self_ty = saved_self;
        self.type_params = saved_tps;
        Ok(IfaceDecl {
            is_pub,
            crate_name: String::new(),
            name,
            type_params,
            methods,
            span,
        })
    }

    pub(super) fn parse_impl(
        &mut self,
        functions: &mut Vec<FnDecl>,
        iface_impls: &mut Vec<IfaceImplDecl>,
    ) -> Result<(), String> {
        let impl_span = self.advance().span;
        let (impl_type_params, impl_type_bounds) = self.parse_type_params_with_bounds()?;
        let saved_tps = std::mem::replace(&mut self.type_params, impl_type_params.clone());

        let header_pos = self.pos;
        let mut iface_header: Option<(String, Vec<Type>)> = None;
        if let TokenKind::Ident(first) = self.peek().kind.clone() {
            self.advance();
            let candidate_name = self.finish_qualified_ident(first)?;
            let candidate_args = if self.peek().kind == TokenKind::Lt {
                self.parse_type_args()?
            } else {
                Vec::new()
            };
            if self.peek().kind == TokenKind::For {
                self.advance();
                iface_header = Some((candidate_name, candidate_args));
            } else {
                self.pos = header_pos;
            }
        }

        let target_ty = self.parse_unrefined_type("`impl` target type")?;
        let target_base = match &target_ty {
            Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => n.clone(),
            Type::Resource { name, .. } => name.clone(),
            other => display_type(other),
        };
        let saved_self = self.self_ty.replace(copy_type(&target_ty));
        self.expect(TokenKind::LBrace)?;
        let mut method_fns = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let is_pub = if self.peek().kind == TokenKind::Pub {
                self.advance();
                true
            } else {
                iface_header.is_some()
            };
            let proof = iface_header.is_none() && self.peek_contextual("ghost");
            if proof {
                self.advance();
            }
            let fn_tok = self.expect(TokenKind::Fn)?;
            let (mname, mspan) = self.expect_member_ident()?;
            reject_reserved_ident(&mname, mspan)?;
            let (fn_type_params, fn_type_bounds) = self.parse_type_params_with_bounds()?;
            let mut combined_tps = impl_type_params.clone();
            for tp in fn_type_params {
                if combined_tps.contains(&tp) {
                    self.record_failure(fn_tok.span);
                    return Err(format!(
                        "line {}:{}: method type parameter '{}' shadows enclosing impl type parameter",
                        fn_tok.span.line, fn_tok.span.col, tp
                    ));
                }
                combined_tps.push(tp);
            }
            let mut combined_bounds = impl_type_bounds.clone();
            combined_bounds.extend(fn_type_bounds);
            let mut generics = (combined_tps, combined_bounds);
            let params = self.parse_params(Some(&mut generics), proof)?;
            let (combined_tps, combined_bounds) = generics;
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(true, proof)?;
            let target_mangle = mangle_impl_target(&target_ty, &target_base, &impl_type_params);
            let mangled = if let Some((ref iname, ref iargs)) = iface_header {
                let iface_mangle = mangle_impl_iface(iname, iargs, &impl_type_params);
                format!("{}__i_{}__m_{}", target_mangle, iface_mangle, mname)
            } else {
                format!("{}__m_{}", target_mangle, mname)
            };
            let mut f = self.parse_fn_tail(FnHead {
                is_pub,
                span: fn_tok.span,
                name: mangled.clone(),
                type_params: combined_tps,
                params,
                ret_ty,
                ret_refinement,
            })?;
            f.ret_ownership = ret_ownership;
            f.is_ghost = proof;
            f.type_bounds = combined_bounds;
            let specialized_target = matches!(&target_ty, Type::Generic { args, .. } if !args.is_empty() && !args_are_distinct_tps(args, &impl_type_params));
            f.method_of = Some(if specialized_target {
                display_type(&target_ty)
            } else {
                target_base.clone()
            });
            f.method_name = Some(mname.clone());
            if iface_header.is_some() {
                method_fns.push((mname, mangled));
            }
            functions.push(f);
            self.type_params = impl_type_params.clone();
        }
        self.expect(TokenKind::RBrace)?;
        if let Some((iface_name, iface_args)) = iface_header {
            iface_impls.push(IfaceImplDecl {
                crate_name: String::new(),
                type_params: impl_type_params,
                type_bounds: impl_type_bounds,
                iface_name,
                iface_args,
                target_ty,
                target_base,
                target_move_only: false,
                method_fns,
                span: impl_span,
            });
        }
        self.self_ty = saved_self;
        self.type_params = saved_tps;
        Ok(())
    }

    pub(super) fn parse_drop(&mut self) -> Result<DropDecl, String> {
        let span = self.advance().span;
        let (type_name, _) = self.expect_ident()?;
        let type_params = self.parse_type_params()?;
        self.type_params = type_params.clone();
        self.expect(TokenKind::LParen)?;
        if self.peek().kind == TokenKind::Own {
            self.advance();
        }
        let (self_name, sspan) = self.expect_ident()?;
        reject_reserved_ident(&self_name, sspan)?;
        self.expect(TokenKind::RParen)?;
        let mut effects = Vec::new();
        while self.peek().kind == TokenKind::Eff {
            self.parse_effect_clause(&mut effects)?;
        }
        let body = self.with_local_bindings([self_name.clone()], Self::parse_block)?;
        self.type_params.clear();
        Ok(DropDecl {
            crate_name: String::new(),
            type_name,
            type_params,
            self_name,
            effects,
            body,
            mono_origin: None,
            span,
        })
    }

    pub(super) fn parse_extern(
        &mut self,
        is_pub: bool,
        externs: &mut Vec<ExternFnDecl>,
        functions: &mut Vec<FnDecl>,
    ) -> Result<(), String> {
        self.advance();
        let abi = self.advance();
        if !matches!(&abi.kind, TokenKind::Str(s) if s == "C") {
            self.record_failure(abi.span);
            return Err(format!(
                "line {}:{}: expected ABI string \"C\" after 'extern', found {}",
                abi.span.line, abi.span.col, abi.kind
            ));
        }
        if self.peek().kind != TokenKind::LBrace {
            return self.parse_extern_fn(is_pub, true, externs, functions);
        }
        self.advance();
        while self.peek().kind != TokenKind::RBrace {
            self.parse_extern_fn(is_pub, false, externs, functions)?;
        }
        self.advance();
        self.eat_optional_semi();
        Ok(())
    }

    fn parse_extern_fn(
        &mut self,
        is_pub: bool,
        allow_body: bool,
        externs: &mut Vec<ExternFnDecl>,
        functions: &mut Vec<FnDecl>,
    ) -> Result<(), String> {
        let span = self.expect(TokenKind::Fn)?.span;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        if self.peek().kind == TokenKind::Lt {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: extern \"C\" function '{}' cannot be generic",
                span.line, span.col, name
            ));
        }
        let params = self.parse_params(None, false)?;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(allow_body, false)?;
        if ret_ownership != Ownership::Copy {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: extern \"C\" function '{}' cannot return a borrow",
                span.line, span.col, name
            ));
        }
        let head = FnHead {
            is_pub,
            span,
            name,
            type_params: Vec::new(),
            params,
            ret_ty,
            ret_refinement,
        };
        let clauses = self.parse_fn_clauses(&head)?;
        if self.peek().kind != TokenKind::Semi {
            if !allow_body {
                let t = self.peek();
                return Err(format!(
                    "line {}:{}: expected ';' after declaration in extern block, found {}",
                    t.span.line, t.span.col, t.kind
                ));
            }
            let mut f = self.parse_fn_body(head, clauses)?;
            f.is_extern_c = true;
            functions.push(f);
            return Ok(());
        }
        self.advance();
        let FnHead {
            name,
            params,
            ret_ty,
            ret_refinement,
            ..
        } = head;
        let FnClauses {
            mut effects,
            requires,
            ensures,
            decreases,
        } = clauses;
        if let Some(dec) = decreases {
            self.record_failure(dec.span);
            return Err(format!(
                "line {}:{}: extern declaration '{}' cannot have a dec clause",
                dec.span.line, dec.span.col, name
            ));
        }
        if ret_refinement.is_some() {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: extern declaration '{}' cannot have a return refinement",
                span.line, span.col, name
            ));
        }
        effects.push("ffi".to_string());
        let mut seen = HashSet::new();
        effects.retain(|e| seen.insert(e.clone()));
        externs.push(ExternFnDecl {
            is_pub,
            crate_name: String::new(),
            name,
            params,
            ret_ty,
            effects,
            requires,
            ensures,
            span,
        });
        Ok(())
    }
}

fn mangle_ty_arg(ty: &Type) -> String {
    fold_type(ty, |ty, children: Vec<String>| {
        let parts: Vec<String> = children
            .iter()
            .map(|s| format!("{}t{}", s.len(), s))
            .collect();
        let parts = parts.join("_");
        match ty {
            Type::Struct(n) | Type::Enum(n) => n.replace("::", "__"),
            Type::Generic { name, .. } => format!("{}__g_{}", name.replace("::", "__"), parts),
            Type::Slice(_) => format!("Slice__{parts}"),
            Type::Array(_, n) => format!("Arr{n}__{parts}"),
            Type::NamedArray(_, n) => format!("Arr{}__{parts}", n.replace("::", "__")),
            Type::Resource { name, state } => format!("{}_{}", name.replace("::", "__"), state),
            Type::TypeParam(p) => p.clone(),
            other => other.display(),
        }
    })
}

fn args_are_distinct_tps(args: &[Type], impl_tps: &[String]) -> bool {
    let mut seen: Vec<&str> = Vec::new();
    for a in args {
        let Type::TypeParam(p) = a else {
            return false;
        };
        if !impl_tps.contains(p) || seen.contains(&p.as_str()) {
            return false;
        }
        seen.push(p.as_str());
    }
    !args.is_empty()
}

fn mangle_impl_target(target_ty: &Type, target_base: &str, impl_tps: &[String]) -> String {
    match target_ty {
        Type::Generic { args, .. } => {
            let base = target_base.replace("::", "__");
            if !args.is_empty() && !args_are_distinct_tps(args, impl_tps) {
                let parts: Vec<String> = args
                    .iter()
                    .map(|a| {
                        let s = mangle_ty_arg(a);
                        format!("{}t{}", s.len(), s)
                    })
                    .collect();
                return format!("{}__a_{}", base, parts.join("_"));
            }
            base
        }
        Type::Struct(_) | Type::Enum(_) | Type::Resource { .. } => target_base.replace("::", "__"),
        other => mangle_ty_arg(other),
    }
}

fn mangle_impl_iface(iface_name: &str, iface_args: &[Type], impl_tps: &[String]) -> String {
    let base = iface_name.replace("::", "__");
    if iface_args.is_empty() || args_are_distinct_tps(iface_args, impl_tps) {
        return base;
    }
    let parts: Vec<String> = iface_args
        .iter()
        .map(|a| {
            let s = mangle_ty_arg(a);
            format!("{}t{}", s.len(), s)
        })
        .collect();
    format!("{}__a_{}", base, parts.join("_"))
}
