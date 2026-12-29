use super::*;

impl Parser {
    pub fn parse_program(&mut self) -> Result<Program, String> {
        let mut program = self.parse_program_raw()?;
        let has_const_defaults = !program.consts.is_empty()
            && program
                .structs
                .iter()
                .any(|s| s.defaults.iter().any(Option::is_some));
        if self.tokens.iter().any(|t| t.kind == TokenKind::Question)
            || word_surface::program_has_control_exprs(&program)
            || has_const_defaults
            || !self.tuples.is_empty()
        {
            word_surface::resolve_surface(&mut program)?;
        }
        Ok(program)
    }

    pub fn parse_program_raw(&mut self) -> Result<Program, String> {
        self.parse_items(false)
    }

    pub fn parse_program_syntax(&mut self) -> Result<Program, String> {
        self.parse_items(true)
    }

    pub(super) fn reject_reserved_tokens(&mut self) -> Result<(), String> {
        for token in &self.tokens {
            match &token.kind {
                TokenKind::Ident(name) if name.contains("__") => {
                    if let Err(error) = reject_reserved_ident(name, token.span) {
                        self.record_failure(token.span);
                        return Err(error);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn parse_items(&mut self, opaque_names: bool) -> Result<Program, String> {
        if let Some(t) = &mut self.tracking {
            t.failure_span = None;
            t.closing = None;
        }
        let root = self.tracking.as_deref().and_then(Tracking::root);
        let result = self.parse_items_inner(opaque_names);
        if let (Some(t), Some(start)) = (&mut self.tracking, root) {
            t.complete(start, result.is_ok());
        }
        result
    }

    fn parse_items_inner(&mut self, opaque_names: bool) -> Result<Program, String> {
        let mut imports = Vec::new();
        let mut uses = Vec::new();
        let mut consts = Vec::new();
        let mut resources = Vec::new();
        let mut structs = Vec::new();
        let mut enums = Vec::new();
        let mut type_aliases = Vec::new();
        let mut ifaces = Vec::new();
        let mut iface_impls = Vec::new();
        let mut functions = Vec::new();
        let mut drops: Vec<DropDecl> = Vec::new();
        let mut extern_fns = Vec::new();

        self.reject_reserved_tokens()?;
        let tracking = self.tracking.take();
        let (rebound, error) = self.predeclare_types();
        self.tracking = tracking;
        if let Some(error) = error.filter(|_| !opaque_names) {
            return Err(self.record_issue(error));
        }
        self.opaque_names = opaque_names;
        let mut declared = Declared::default();

        while self.peek().kind != TokenKind::Eof {
            if let Some(t) = &mut self.tracking {
                t.item(self.pos);
            }
            if self.peek().kind == TokenKind::Import {
                self.advance();
                let tok = self.advance();
                match tok.kind {
                    TokenKind::Str(p) => {
                        self.eat_optional_semi();
                        imports.push(p);
                    }
                    _ => {
                        self.record_failure(tok.span);
                        return Err(format!(
                            "line {}:{}: expected string path after 'import'",
                            tok.span.line, tok.span.col
                        ));
                    }
                }
                continue;
            }
            if self.peek().kind == TokenKind::Use {
                uses.push(self.parse_use()?);
                continue;
            }

            let is_pub = if self.peek().kind == TokenKind::Pub {
                self.advance();
                true
            } else {
                false
            };

            let is_ghost = self.peek_contextual("ghost");
            if is_ghost || self.peek_contextual("lemma") {
                let span = self.advance().span;
                let mut proof = self.parse_fn(is_pub, true)?;
                proof.span = span;
                proof.is_lemma = !is_ghost;
                proof.is_ghost = is_ghost;
                functions.push(proof);
                continue;
            }
            if self.peek_contextual("extern") {
                self.parse_extern(is_pub, &mut extern_fns, &mut functions)?;
                continue;
            }
            if !is_pub && self.peek_contextual("drop") {
                let d = self.parse_drop()?;
                if drops.iter().any(|x| x.type_name == d.type_name) {
                    self.record_failure(d.span);
                    return Err(format!(
                        "line {}:{}: duplicate drop declaration for type '{}'",
                        d.span.line, d.span.col, d.type_name
                    ));
                }
                drops.push(d);
                continue;
            }
            if self.peek_contextual("iface") {
                ifaces.push(self.parse_iface(is_pub)?);
                continue;
            }
            if !is_pub && self.peek_contextual("impl") {
                self.parse_impl(&mut functions, &mut iface_impls)?;
                continue;
            }

            if self.peek_contextual("opaque")
                && self.peek_next().map(|t| &t.kind) == Some(&TokenKind::Struct)
            {
                self.advance();
                let s = self.parse_struct(is_pub, true)?;
                self.declare_nominal(&mut declared, &rebound, &s.name, s.span)?;
                self.struct_names.insert(s.name.clone());
                structs.push(s);
                continue;
            }

            match self.peek().kind {
                TokenKind::Const => {
                    let c = self.parse_const(is_pub)?;
                    Declared::add(&mut declared.consts, "const", &c.name, c.span)
                        .inspect_err(|_| self.record_failure(c.span))?;
                    let value = self.local_const_exprs.get(&c.name).cloned();
                    if let Some(known) = rebound.consts.get(&c.name) {
                        if !value.as_ref().is_some_and(|v| same_const(v, known)) {
                            let first = "in an imported source file";
                            self.record_failure(c.span);
                            return Err(duplicate_declaration("const", &c.name, c.span, first));
                        }
                    }
                    if let Some(value) = value {
                        self.record_length_const(&c.name, &value);
                    }
                    consts.push(c);
                }
                TokenKind::Resource => resources.push(self.parse_resource(is_pub)?),
                TokenKind::Struct => {
                    let s = self.parse_struct(is_pub, false)?;
                    self.declare_nominal(&mut declared, &rebound, &s.name, s.span)?;
                    self.struct_names.insert(s.name.clone());
                    structs.push(s);
                }
                TokenKind::Enum => {
                    let e = self.parse_enum(is_pub)?;
                    self.declare_nominal(&mut declared, &rebound, &e.name, e.span)?;
                    self.enum_names.insert(e.name.clone());
                    enums.push(e);
                }
                TokenKind::Type => {
                    let alias = self.parse_type_alias(is_pub)?;
                    Declared::add(&mut declared.types, "type", &alias.name, alias.span)
                        .inspect_err(|_| self.record_failure(alias.span))?;
                    if rebound.aliases.contains(&alias.name) {
                        self.check_alias_identity(&alias)
                            .inspect_err(|_| self.record_failure(alias.span))?;
                    }
                    if !self.aliases.contains_key(&alias.name) {
                        check_type_size(&alias.base, &alias.name, alias.span)
                            .inspect_err(|_| self.record_failure(alias.span))?;
                        let mut refinement = alias.refinement.as_ref().map(copy_expr);
                        if let Some(pred) = &mut refinement {
                            check_refinement(pred, Some(&self.local_const_exprs), opaque_names)
                                .map_err(|e| self.record_issue(e))?;
                        }
                        self.aliases
                            .insert(alias.name.clone(), (copy_type(&alias.base), refinement));
                    }
                    type_aliases.push(alias);
                }
                TokenKind::Fn => functions.push(self.parse_fn(is_pub, false)?),
                _ => {
                    let t = self.peek();
                    if let TokenKind::Ident(name) = &t.kind {
                        let hint = match name.as_str() {
                            "trait" => Some("declare an `iface` and provide an `impl`"),
                            "mod" => {
                                Some("import symbols with `use` or configure crates in Word.toml")
                            }
                            "async" => Some("WORD is synchronous, use a regular `fn`"),
                            _ => None,
                        };
                        if let Some(hint) = hint {
                            return Err(format!(
                                "line {}:{}: unsupported `{name}`, {hint}",
                                t.span.line, t.span.col
                            ));
                        }
                    }
                    if is_pub {
                        return Err(format!(
                            "line {}:{}: expected 'fn', 'struct', 'enum', 'resource', 'type', or 'const' after 'pub', found {}",
                            t.span.line, t.span.col, t.kind
                        ));
                    }
                    return Err(format!(
                        "line {}:{}: expected 'import', 'use', 'pub', 'const', 'struct', 'enum', 'fn', 'type', or 'resource', found {}",
                        t.span.line, t.span.col, t.kind
                    ));
                }
            }
        }

        self.finish_node();
        structs.extend(self.tuple_declarations());
        Ok(Program {
            imports,
            uses,
            consts,
            resources,
            structs,
            enums,
            type_aliases,
            ifaces,
            iface_impls,
            functions,
            dispatch_tables: Default::default(),
            drops,
            extern_fns,
        })
    }

    fn parse_use(&mut self) -> Result<UseDecl, String> {
        let tok = self.expect(TokenKind::Use)?;
        let (crate_name, _) = self.expect_ident()?;
        self.expect(TokenKind::ColonColon)?;
        let symbols = match self.peek().kind {
            TokenKind::Star => {
                self.advance();
                vec!["*".to_string()]
            }
            TokenKind::LBrace => {
                self.advance();
                let mut syms = Vec::new();
                while self.peek().kind != TokenKind::RBrace {
                    let (sym, sspan) = self.expect_ident()?;
                    reject_reserved_ident(&sym, sspan)?;
                    syms.push(sym);
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect(TokenKind::RBrace)?;
                if syms.is_empty() {
                    self.record_failure(tok.span);
                    return Err(format!(
                        "line {}:{}: empty symbol list in 'use' declaration",
                        tok.span.line, tok.span.col
                    ));
                }
                syms
            }
            _ => {
                let (sym, sspan) = self.expect_ident()?;
                reject_reserved_ident(&sym, sspan)?;
                vec![sym]
            }
        };
        self.eat_optional_semi();
        Ok(UseDecl {
            crate_name,
            symbols,
            span: tok.span,
        })
    }

    pub(super) fn parse_const(&mut self, is_pub: bool) -> Result<ConstDecl, String> {
        let tok = self.expect(TokenKind::Const)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_unrefined_type("`const` declaration")?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.check_literal_type(&value, &ty)?;
        self.eat_optional_semi();
        Ok(ConstDecl {
            is_pub,
            crate_name: String::new(),
            name,
            ty,
            value,
            span: tok.span,
        })
    }

    fn parse_model_field(&mut self, is_ghost: bool) -> Result<ModelField, String> {
        let is_key = !is_ghost
            && self.peek_contextual("key")
            && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(_)));
        if is_key {
            self.advance();
        }
        let (name, span) = self.expect_ident()?;
        reject_reserved_ident(&name, span)?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_proof_type("struct model field")?;
        let expr = if !is_ghost || self.peek().kind == TokenKind::Eq {
            self.expect(TokenKind::Eq)?;
            self.parse_expr_no_struct()?
        } else {
            let kind = match &ty {
                Type::Generic { name, .. } if matches!(name.as_str(), "Seq" | "Map") => {
                    ExprKind::Call {
                        callee: if name == "Seq" {
                            "seq_empty"
                        } else {
                            "map_empty"
                        }
                        .into(),
                        args: Vec::new(),
                        type_args: Vec::new(),
                    }
                }
                Type::Bool => ExprKind::Bool(false),
                t if t.is_integer() => ExprKind::Int(0),
                t if t.is_float() => ExprKind::Float(0),
                _ => {
                    self.record_failure(span);
                    return Err(format!(
                        "line {}:{}: ghost field '{name}' of type {} requires an initializer",
                        span.line,
                        span.col,
                        ty.display()
                    ));
                }
            };
            Expr { kind, span }
        };
        Ok(ModelField {
            is_ghost,
            is_key,
            name,
            ty,
            expr,
            span,
        })
    }

    fn parse_struct(&mut self, is_pub: bool, is_opaque: bool) -> Result<StructDecl, String> {
        let tok = self.expect(TokenKind::Struct)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let type_params = self.parse_type_params()?;
        self.type_params = type_params.clone();
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut defaults = Vec::new();
        let mut field_ranges = Vec::new();
        let mut view_fields = Vec::new();
        let mut models = Vec::new();
        let mut invariants = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            if (self.peek_contextual("ghost") || self.peek_contextual("model"))
                && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(_)))
            {
                let is_ghost = self.peek_contextual("ghost");
                self.advance();
                models.push(self.parse_model_field(is_ghost)?);
                if matches!(self.peek().kind, TokenKind::Comma | TokenKind::Semi) {
                    self.advance();
                    continue;
                }
                break;
            }
            let (fname, fspan) = self.expect_ident()?;
            reject_reserved_ident(&fname, fspan)?;
            self.expect(TokenKind::Colon)?;
            if self.peek().kind == TokenKind::View {
                self.advance();
                view_fields.push(fname.clone());
            }
            let (fty, range) = self.parse_type_with_opt_refinement(Subject::Binding(()))?;
            if range.as_ref().is_some_and(|r| r.range_spec().is_none()) {
                self.record_failure(fspan);
                return Err(format!(
                    "line {}:{}: struct field refinement must be a single integer range",
                    fspan.line, fspan.col
                ));
            }
            field_ranges.push(range);
            let default_expr = if self.peek().kind == TokenKind::Eq {
                self.advance();
                Some(self.parse_expr()?)
            } else {
                None
            };
            fields.push((fname, fty));
            defaults.push(default_expr);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        loop {
            if self.peek().kind == TokenKind::Inv {
                self.advance();
                invariants.push(self.parse_expr_no_struct()?);
            } else if self.peek_contextual("model")
                || (self.peek_contextual("ghost")
                    && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "model"))
            {
                let is_ghost = self.peek_contextual("ghost");
                if is_ghost {
                    self.advance();
                }
                self.advance();
                models.push(self.parse_model_field(is_ghost)?);
            } else {
                break;
            }
            self.eat_optional_semi();
        }
        self.type_params.clear();
        Ok(StructDecl {
            view_fields,
            is_pub,
            crate_name: String::new(),
            name,
            fields,
            defaults,
            field_ranges,
            is_opaque,
            models,
            invariants,
            type_params,
            mono_origin: None,
            instance_args: Vec::new(),
            span: tok.span,
        })
    }

    fn parse_enum(&mut self, is_pub: bool) -> Result<EnumDecl, String> {
        let tok = self.expect(TokenKind::Enum)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let type_params = self.parse_type_params()?;
        self.type_params = type_params.clone();
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        let mut next_val: Option<i64> = Some(0);
        let mut seen_vals: BTreeMap<i64, String> = BTreeMap::new();
        let mut seen_names: BTreeSet<String> = BTreeSet::new();

        while self.peek().kind != TokenKind::RBrace {
            let (vname, vspan) = self.expect_ident()?;
            reject_reserved_ident(&vname, vspan)?;
            if !seen_names.insert(vname.clone()) {
                self.record_failure(vspan);
                return Err(format!(
                    "line {}:{}: duplicate enum variant '{}' in enum '{}'",
                    vspan.line, vspan.col, vname, name
                ));
            }
            let payload = if self.peek().kind == TokenKind::LParen {
                Some(self.parenthesized_type(true)?)
            } else {
                None
            };
            let val = if self.peek().kind == TokenKind::Eq {
                self.advance();
                if self.peek().kind == TokenKind::Minus {
                    let mspan = self.advance().span;
                    let vtok = self.advance();
                    match vtok.kind {
                        TokenKind::Int(v) => v.checked_neg().ok_or_else(|| {
                            format!(
                                "line {}:{}: enum discriminant overflow for variant '{}'",
                                mspan.line, mspan.col, vname
                            )
                        })?,
                        TokenKind::IntMinMag => i64::MIN,
                        other => {
                            self.record_failure(vtok.span);
                            return Err(format!(
                                "line {}:{}: expected integer literal after '-' in enum discriminant, found {}",
                                vtok.span.line, vtok.span.col, other
                            ));
                        }
                    }
                } else {
                    let vtok = self.advance();
                    match vtok.kind {
                        TokenKind::Int(v) => v,
                        TokenKind::IntMinMag => {
                            self.record_failure(vtok.span);
                            return Err(format!(
                                "line {}:{}: enum discriminant exceeds i64::MAX for variant '{}'",
                                vtok.span.line, vtok.span.col, vname
                            ));
                        }
                        other => {
                            self.record_failure(vtok.span);
                            return Err(format!(
                                "line {}:{}: expected integer literal for enum discriminant, found {}",
                                vtok.span.line, vtok.span.col, other
                            ));
                        }
                    }
                }
            } else {
                next_val.ok_or_else(|| {
                    self.record_failure(vspan);
                    format!(
                        "line {}:{}: enum discriminant overflow for variant '{}'",
                        vspan.line, vspan.col, vname
                    )
                })?
            };

            if let Some(prev) = seen_vals.get(&val) {
                self.record_failure(vspan);
                return Err(format!(
                    "line {}:{}: duplicate enum discriminant {} for variant '{}' (already assigned to '{}')",
                    vspan.line, vspan.col, val, vname, prev
                ));
            }
            seen_vals.insert(val, vname.clone());
            next_val = val.checked_add(1);
            variants.push(EnumVariantDecl {
                name: vname,
                discriminant: val,
                payload,
            });

            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        self.type_params.clear();
        Ok(EnumDecl {
            is_pub,
            crate_name: String::new(),
            name,
            variants,
            type_params,
            mono_origin: None,
            span: tok.span,
        })
    }

    fn parse_resource(&mut self, is_pub: bool) -> Result<ResourceDecl, String> {
        let tok = self.expect(TokenKind::Resource)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::LBracket)?;
        let mut states = Vec::new();
        while self.peek().kind != TokenKind::RBracket {
            let (st, sspan) = self.expect_ident()?;
            reject_reserved_ident(&st, sspan)?;
            states.push(st);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RBracket)?;
        Ok(ResourceDecl {
            is_pub,
            crate_name: String::new(),
            name,
            states,
            span: tok.span,
        })
    }

    pub(super) fn parse_type_alias(&mut self, is_pub: bool) -> Result<TypeAlias, String> {
        let tok = self.expect(TokenKind::Type)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::Eq)?;
        let (base, refinement) = self.parse_type_with_opt_refinement(Subject::AliasParam)?;
        self.eat_optional_semi();
        Ok(TypeAlias {
            is_pub,
            crate_name: String::new(),
            name,
            base,
            refinement,
            span: tok.span,
        })
    }
}
