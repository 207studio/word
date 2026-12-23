use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use crate::ast::*;
use crate::lexer::{Token, TokenKind};

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    #[allow(dead_code)]
    file_id: u32,
    aliases: HashMap<String, (Type, Option<Expr>)>,
    struct_names: HashSet<String>,
    enum_names: HashSet<String>,
    local_consts: BTreeMap<String, i64>,
    desugar_counter: usize,
    allow_struct_lit: bool,
}

impl Parser {
    #[allow(dead_code)]
    pub fn new(tokens: Vec<Token>) -> Self {
        Self::new_with_file(tokens, 0)
    }

    pub fn new_with_file(mut tokens: Vec<Token>, file_id: u32) -> Self {
        for t in &mut tokens {
            t.span.file_id = file_id;
        }
        Self {
            tokens,
            pos: 0,
            file_id,
            aliases: HashMap::new(),
            struct_names: HashSet::new(),
            enum_names: HashSet::new(),
            local_consts: BTreeMap::new(),
            desugar_counter: 0,
            allow_struct_lit: true,
        }
    }

    pub fn with_known_types(
        tokens: Vec<Token>,
        aliases: HashMap<String, (Type, Option<Expr>)>,
        struct_names: HashSet<String>,
        enum_names: HashSet<String>,
    ) -> Self {
        Self::with_known_types_and_file(tokens, aliases, struct_names, enum_names, 0)
    }

    pub fn with_known_types_and_file(
        mut tokens: Vec<Token>,
        aliases: HashMap<String, (Type, Option<Expr>)>,
        struct_names: HashSet<String>,
        enum_names: HashSet<String>,
        file_id: u32,
    ) -> Self {
        for t in &mut tokens {
            t.span.file_id = file_id;
        }
        Self {
            tokens,
            pos: 0,
            file_id,
            aliases,
            struct_names,
            enum_names,
            local_consts: BTreeMap::new(),
            desugar_counter: 0,
            allow_struct_lit: true,
        }
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_next(&self) -> Option<&Token> {
        self.tokens.get(self.pos + 1)
    }

    fn advance(&mut self) -> Token {
        let t = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: TokenKind) -> Result<Token, String> {
        let t = self.peek().clone();
        if t.kind == expected {
            Ok(self.advance())
        } else {
            Err(format!(
                "line {}:{}: expected {:?}, found {:?}",
                t.span.line, t.span.col, expected, t.kind
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), String> {
        let t = self.advance();
        match t.kind {
            TokenKind::Ident(s) => Ok((s, t.span)),
            _ => Err(format!(
                "line {}:{}: expected identifier, found {:?}",
                t.span.line, t.span.col, t.kind
            )),
        }
    }

    fn finish_qualified_ident(&mut self, first: String) -> Result<String, String> {
        let mut full = first;
        while self.peek().kind == TokenKind::ColonColon {
            self.advance();
            let (seg, _) = self.expect_ident()?;
            full.push_str("::");
            full.push_str(&seg);
        }
        Ok(full)
    }

    fn expect_type_gt(&mut self) -> Result<(), String> {
        match self.peek().kind {
            TokenKind::Gt => {
                self.advance();
                Ok(())
            }
            TokenKind::Shr => {
                // Split `>>` into two `>` tokens for nested generic types like `Slice<Slice<u8>>`.
                self.tokens[self.pos].kind = TokenKind::Gt;
                self.tokens[self.pos].span.col += 1;
                Ok(())
            }
            TokenKind::Ge => {
                // Split `>=` into `>` + `=` for bindings like `let s: Slice<u8>= x`.
                self.tokens[self.pos].kind = TokenKind::Eq;
                self.tokens[self.pos].span.col += 1;
                Ok(())
            }
            _ => {
                let t = self.peek();
                Err(format!(
                    "line {}:{}: expected '>', found {:?}",
                    t.span.line, t.span.col, t.kind
                ))
            }
        }
    }

    fn eat_optional_semi(&mut self) {
        if self.peek().kind == TokenKind::Semi {
            self.advance();
        }
    }

    fn parse_expr_no_struct(&mut self) -> Result<Expr, String> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let res = self.parse_expr();
        self.allow_struct_lit = prev;
        res
    }

    fn parse_expr_allow_struct(&mut self) -> Result<Expr, String> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        let res = self.parse_expr();
        self.allow_struct_lit = prev;
        res
    }

    fn eval_const_i64(&self, expr: &Expr) -> Option<i64> {
        match &expr.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Var(name) => self.local_consts.get(name).copied(),
            ExprKind::UnOp(UnOp::Neg, e) => self.eval_const_i64(e)?.checked_neg(),
            ExprKind::BinOp(op, l, r) => {
                let lv = self.eval_const_i64(l)?;
                let rv = self.eval_const_i64(r)?;
                match op {
                    BinOp::Add => lv.checked_add(rv),
                    BinOp::Sub => lv.checked_sub(rv),
                    BinOp::Mul => lv.checked_mul(rv),
                    BinOp::Div => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_div(rv)
                        }
                    }
                    BinOp::Mod => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_rem(rv)
                        }
                    }
                    BinOp::BitAnd => Some(lv & rv),
                    BinOp::BitOr => Some(lv | rv),
                    BinOp::BitXor => Some(lv ^ rv),
                    BinOp::Shl => u32::try_from(rv)
                        .ok()
                        .and_then(|s| if s < 64 { Some(lv.wrapping_shl(s)) } else { None }),
                    BinOp::Shr => u32::try_from(rv)
                        .ok()
                        .and_then(|s| if s < 64 { Some(lv.wrapping_shr(s)) } else { None }),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub fn parse_program(&mut self) -> Result<Program, String> {
        let mut imports = Vec::new();
        let mut uses = Vec::new();
        let mut consts = Vec::new();
        let mut resources = Vec::new();
        let mut structs = Vec::new();
        let mut enums = Vec::new();
        let mut type_aliases = Vec::new();
        let mut functions = Vec::new();

        while self.peek().kind != TokenKind::Eof {
            if self.peek().kind == TokenKind::Import {
                self.advance();
                let tok = self.advance();
                match tok.kind {
                    TokenKind::Str(p) => {
                        self.eat_optional_semi();
                        imports.push(p);
                    }
                    _ => {
                        return Err(format!(
                            "line {}:{}: expected string path after 'import'",
                            tok.span.line, tok.span.col
                        ))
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

            match self.peek().kind {
                TokenKind::Const => {
                    let c = self.parse_const(is_pub)?;
                    consts.push(c);
                }
                TokenKind::Resource => resources.push(self.parse_resource(is_pub)?),
                TokenKind::Struct => {
                    let s = self.parse_struct(is_pub)?;
                    self.struct_names.insert(s.name.clone());
                    structs.push(s);
                }
                TokenKind::Enum => {
                    let e = self.parse_enum(is_pub)?;
                    self.enum_names.insert(e.name.clone());
                    enums.push(e);
                }
                TokenKind::Type => {
                    let alias = self.parse_type_alias(is_pub)?;
                    self.aliases
                        .insert(alias.name.clone(), (alias.base.clone(), alias.refinement.clone()));
                    type_aliases.push(alias);
                }
                TokenKind::Fn => functions.push(self.parse_fn(is_pub)?),
                _ => {
                    let t = self.peek();
                    if is_pub {
                        return Err(format!(
                            "line {}:{}: expected 'fn', 'struct', 'enum', 'resource', 'type', or 'const' after 'pub', found {:?}",
                            t.span.line, t.span.col, t.kind
                        ));
                    }
                    return Err(format!(
                        "line {}:{}: expected 'import', 'use', 'pub', 'const', 'struct', 'enum', 'fn', 'type', or 'resource', found {:?}",
                        t.span.line, t.span.col, t.kind
                    ));
                }
            }
        }

        Ok(Program {
            imports,
            uses,
            consts,
            resources,
            structs,
            enums,
            type_aliases,
            functions,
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
                    let (sym, _) = self.expect_ident()?;
                    syms.push(sym);
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect(TokenKind::RBrace)?;
                if syms.is_empty() {
                    return Err(format!(
                        "line {}:{}: empty symbol list in 'use' declaration",
                        tok.span.line, tok.span.col
                    ));
                }
                syms
            }
            _ => {
                let (sym, _) = self.expect_ident()?;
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

    fn parse_const(&mut self, is_pub: bool) -> Result<ConstDecl, String> {
        let tok = self.expect(TokenKind::Const)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        let (ty, _) = self.parse_type_with_refinement()?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.eat_optional_semi();
        if let Some(v) = self.eval_const_i64(&value) {
            self.local_consts.insert(name.clone(), v);
        }
        Ok(ConstDecl {
            is_pub,
            crate_name: String::new(),
            name,
            ty,
            value,
            span: tok.span,
        })
    }

    fn parse_struct(&mut self, is_pub: bool) -> Result<StructDecl, String> {
        let tok = self.expect(TokenKind::Struct)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut defaults = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            let (fname, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let (fty, _) = self.parse_type_with_refinement()?;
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
        Ok(StructDecl {
            is_pub,
            crate_name: String::new(),
            name,
            fields,
            defaults,
            span: tok.span,
        })
    }

    fn parse_enum(&mut self, is_pub: bool) -> Result<EnumDecl, String> {
        let tok = self.expect(TokenKind::Enum)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        let mut next_val: Option<i64> = Some(0);
        let mut seen_vals: BTreeMap<i64, String> = BTreeMap::new();
        let mut seen_names: BTreeSet<String> = BTreeSet::new();

        while self.peek().kind != TokenKind::RBrace {
            let (vname, vspan) = self.expect_ident()?;
            if !seen_names.insert(vname.clone()) {
                return Err(format!(
                    "line {}:{}: duplicate enum variant '{}' in enum '{}'",
                    vspan.line, vspan.col, vname, name
                ));
            }
            let payload = if self.peek().kind == TokenKind::LParen {
                self.advance();
                let (payload_ty, _) = self.parse_type_with_refinement()?;
                self.expect(TokenKind::RParen)?;
                Some(payload_ty)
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
                            return Err(format!(
                                "line {}:{}: expected integer literal after '-' in enum discriminant, found {:?}",
                                vtok.span.line, vtok.span.col, other
                            ));
                        }
                    }
                } else {
                    let vtok = self.advance();
                    match vtok.kind {
                        TokenKind::Int(v) => v,
                        TokenKind::IntMinMag => {
                            return Err(format!(
                                "line {}:{}: enum discriminant exceeds i64::MAX for variant '{}'",
                                vtok.span.line, vtok.span.col, vname
                            ));
                        }
                        other => {
                            return Err(format!(
                                "line {}:{}: expected integer literal for enum discriminant, found {:?}",
                                vtok.span.line, vtok.span.col, other
                            ));
                        }
                    }
                }
            } else {
                next_val.ok_or_else(|| {
                    format!(
                        "line {}:{}: enum discriminant overflow for variant '{}'",
                        vspan.line, vspan.col, vname
                    )
                })?
            };

            if let Some(prev) = seen_vals.get(&val) {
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
        Ok(EnumDecl {
            is_pub,
            crate_name: String::new(),
            name,
            variants,
            span: tok.span,
        })
    }

    fn parse_resource(&mut self, is_pub: bool) -> Result<ResourceDecl, String> {
        let tok = self.expect(TokenKind::Resource)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::LBracket)?;
        let mut states = Vec::new();
        while self.peek().kind != TokenKind::RBracket {
            let (st, _) = self.expect_ident()?;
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

    fn parse_type_alias(&mut self, is_pub: bool) -> Result<TypeAlias, String> {
        let tok = self.expect(TokenKind::Type)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Eq)?;
        let (base, refinement) = self.parse_type_with_opt_refinement(true)?;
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

    fn parse_type_with_refinement(&mut self) -> Result<(Type, Option<Expr>), String> {
        let (ty, alias_ref) = match self.peek().kind.clone() {
            TokenKind::I64 => {
                self.advance();
                (Type::I64, None)
            }
            TokenKind::Bool => {
                self.advance();
                (Type::Bool, None)
            }
            TokenKind::LParen => {
                self.advance();
                self.expect(TokenKind::RParen)?;
                (Type::Unit, None)
            }
            TokenKind::LBracket => {
                self.advance();
                let (elem, _) = self.parse_type_with_refinement()?;
                self.expect(TokenKind::Semi)?;
                let len_tok = self.advance();
                let arr_ty = match len_tok.kind {
                    TokenKind::Int(v) if v >= 0 => Type::Array(Box::new(elem), v as usize),
                    TokenKind::Ident(const_name) => {
                        let full_name = self.finish_qualified_ident(const_name)?;
                        if let Some(&v) = self.local_consts.get(&full_name) {
                            if v < 0 {
                                return Err(format!(
                                    "line {}:{}: negative array length const '{}' = {}",
                                    len_tok.span.line, len_tok.span.col, full_name, v
                                ));
                            }
                            Type::Array(Box::new(elem), v as usize)
                        } else {
                            Type::NamedArray(Box::new(elem), full_name)
                        }
                    }
                    _ => {
                        return Err(format!(
                            "line {}:{}: expected non-negative integer or const identifier for array length",
                            len_tok.span.line, len_tok.span.col
                        ))
                    }
                };
                self.expect(TokenKind::RBracket)?;
                (arr_ty, None)
            }
            TokenKind::Ident(name) => {
                let id_span = self.advance().span;
                if name == "u8" {
                    (Type::U8, None)
                } else if name == "Slice" {
                    self.expect(TokenKind::Lt)?;
                    let (elem, _) = self.parse_type_with_refinement()?;
                    self.expect_type_gt()?;
                    (Type::Slice(Box::new(elem)), None)
                } else {
                    let full_name = if self.peek().kind == TokenKind::ColonColon {
                        self.advance();
                        let (sub, _) = self.expect_ident()?;
                        format!("{}::{}", name, sub)
                    } else {
                        name
                    };
                    if self.peek().kind == TokenKind::At {
                        self.advance();
                        let (state, _) = self.expect_ident()?;
                        (Type::Resource { name: full_name, state }, None)
                    } else if let Some((base, r)) = self.aliases.get(&full_name).cloned() {
                        (base, r)
                    } else if self.struct_names.contains(&full_name) {
                        (Type::Struct(full_name), None)
                    } else if self.enum_names.contains(&full_name)
                        || is_builtin_os_result_enum(&full_name)
                    {
                        (Type::Enum(full_name), None)
                    } else {
                        return Err(format!(
                            "line {}:{}: unknown type '{}'",
                            id_span.line, id_span.col, full_name
                        ));
                    }
                }
            }
            _ => {
                let t = self.peek();
                return Err(format!(
                    "line {}:{}: expected type, found {:?}",
                    t.span.line, t.span.col, t.kind
                ));
            }
        };
        Ok((ty, alias_ref))
    }

    fn parse_type_with_opt_refinement(
        &mut self,
        allow_brace_refinement: bool,
    ) -> Result<(Type, Option<Expr>), String> {
        let (ty, mut ref_expr) = self.parse_type_with_refinement()?;
        if allow_brace_refinement && self.peek().kind == TokenKind::LBrace {
            self.advance();
            let pred = self.parse_expr()?;
            self.expect(TokenKind::RBrace)?;
            ref_expr = match ref_expr {
                Some(prev) => Some(Expr {
                    span: pred.span,
                    kind: ExprKind::BinOp(BinOp::And, Box::new(prev), Box::new(pred)),
                }),
                None => Some(pred),
            };
        }
        Ok((ty, ref_expr))
    }

    fn parse_fn(&mut self, is_pub: bool) -> Result<FnDecl, String> {
        let fn_tok = self.expect(TokenKind::Fn)?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            let p_span = self.peek().span;
            let ownership = match self.peek().kind {
                TokenKind::Own => {
                    self.advance();
                    Ownership::Own
                }
                TokenKind::View => {
                    self.advance();
                    Ownership::View
                }
                _ => Ownership::Copy,
            };
            let (pname, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let (ty, refinement) = self.parse_type_with_opt_refinement(true)?;
            let eff_own = if ty.is_linear() && ownership == Ownership::Copy {
                Ownership::Own
            } else {
                ownership
            };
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

        let (ret_ty, ret_refinement) = if self.peek().kind == TokenKind::Arrow {
            self.advance();
            let (t, mut r) = self.parse_type_with_refinement()?;
            if self.peek().kind == TokenKind::LBrace && self.looks_like_refinement_brace() {
                self.advance();
                let pred = self.parse_expr()?;
                self.expect(TokenKind::RBrace)?;
                r = match r {
                    Some(prev) => Some(Expr {
                        span: pred.span,
                        kind: ExprKind::BinOp(BinOp::And, Box::new(prev), Box::new(pred)),
                    }),
                    None => Some(pred),
                };
            }
            (t, r)
        } else {
            (Type::Unit, None)
        };

        let mut effects = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut decreases = None;

        loop {
            match self.peek().kind {
                TokenKind::Eff => {
                    self.advance();
                    self.expect(TokenKind::LBrace)?;
                    while self.peek().kind != TokenKind::RBrace {
                        let (mut eff_name, _) = self.expect_ident()?;
                        while self.peek().kind == TokenKind::Dot {
                            self.advance();
                            let (sub, _) = self.expect_ident()?;
                            eff_name.push('.');
                            eff_name.push_str(&sub);
                        }
                        effects.push(eff_name);
                        if self.peek().kind == TokenKind::Comma {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                    self.expect(TokenKind::RBrace)?;
                }
                TokenKind::Req => {
                    self.advance();
                    requires.push(self.parse_expr_no_struct()?);
                }
                TokenKind::Ens => {
                    self.advance();
                    ensures.push(self.parse_expr_no_struct()?);
                }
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

        let body = self.parse_block()?;
        Ok(FnDecl {
            is_pub,
            crate_name: String::new(),
            name,
            params,
            ret_ty,
            ret_refinement,
            effects,
            requires,
            ensures,
            decreases,
            body,
            span: fn_tok.span,
        })
    }

    fn looks_like_refinement_brace(&self) -> bool {
        let mut depth = 0usize;
        let mut j = self.pos;
        while j < self.tokens.len() {
            match self.tokens[j].kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        if let Some(after) = self.tokens.get(j + 1) {
                            return matches!(
                                after.kind,
                                TokenKind::LBrace
                                    | TokenKind::Req
                                    | TokenKind::Ens
                                    | TokenKind::Eff
                                    | TokenKind::Dec
                            );
                        }
                        return false;
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            j += 1;
        }
        false
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect(TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            stmts.extend(self.parse_stmts()?);
            while self.peek().kind == TokenKind::Semi {
                self.advance();
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(stmts)
    }

    fn infer_expr_type(value: &Expr) -> Type {
        match &value.kind {
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Unit => Type::Unit,
            ExprKind::ArrayLit(elems) => Type::Array(Box::new(Type::I64), elems.len()),
            ExprKind::ArrayRepeat(_, n) => Type::Array(Box::new(Type::I64), *n),
            ExprKind::ArrayRepeatConst(_, name) => Type::NamedArray(Box::new(Type::I64), name.clone()),
            ExprKind::StructLit { name, .. } => Type::Struct(name.clone()),
            ExprKind::EnumVariant { enum_name, .. } => Type::Enum(enum_name.clone()),
            ExprKind::NewResource { name: r, state: s } => Type::Resource {
                name: r.clone(),
                state: s.clone(),
            },
            ExprKind::Call { callee, .. } => match callee.as_str() {
                "fs.open" => Type::Enum("FileResult".to_string()),
                "net.tcp_listen" => Type::Enum("TcpListenerResult".to_string()),
                "net.tcp_accept" | "net.tcp_connect" => Type::Enum("TcpStreamResult".to_string()),
                _ => Type::I64,
            },
            _ => Type::I64,
        }
    }

    fn parse_match_pattern(&mut self) -> Result<(Option<Expr>, Option<String>), String> {
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "_" {
                self.advance();
                return Ok((None, None));
            }
            if matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::ColonColon)) {
                let start_span = self.peek().span;
                let (first, _) = self.expect_ident()?;
                let mut segments = vec![first];
                while self.peek().kind == TokenKind::ColonColon {
                    self.advance();
                    let (seg, _) = self.expect_ident()?;
                    segments.push(seg);
                }
                let variant = segments.pop().unwrap();
                let enum_name = segments.join("::");
                let binding = if self.peek().kind == TokenKind::LParen {
                    self.advance();
                    let (bind_ident, _) = self.expect_ident()?;
                    self.expect(TokenKind::RParen)?;
                    if bind_ident == "_" {
                        None
                    } else {
                        Some(bind_ident)
                    }
                } else {
                    None
                };
                return Ok((
                    Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name,
                            variant,
                            payload: None,
                        },
                        span: start_span,
                    }),
                    binding,
                ));
            }
        }
        let expr = self.parse_expr_no_struct()?;
        Ok((Some(expr), None))
    }

    fn parse_match_expr_arms<F>(
        &mut self,
        mut wrap_expr: F,
    ) -> Result<(Expr, Vec<MatchArm>, Option<Expr>), String>
    where
        F: FnMut(Expr) -> Stmt,
    {
        self.expect(TokenKind::Match)?;
        let scrutinee = self.parse_expr_no_struct()?;
        self.expect(TokenKind::LBrace)?;
        let mut arms = Vec::new();
        let mut first_arm_expr: Option<Expr> = None;

        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let (pattern, binding) = self.parse_match_pattern()?;
            self.expect(TokenKind::FatArrow)?;
            let body = if self.peek().kind == TokenKind::LBrace {
                let mut block = self.parse_block()?;
                if let Some(last) = block.pop() {
                    match last.kind {
                        StmtKind::Expr(e) => {
                            if first_arm_expr.is_none() {
                                first_arm_expr = Some(e.clone());
                            }
                            block.push(wrap_expr(e));
                        }
                        _ => block.push(last),
                    }
                }
                block
            } else {
                let e = self.parse_expr_allow_struct()?;
                if first_arm_expr.is_none() {
                    first_arm_expr = Some(e.clone());
                }
                vec![wrap_expr(e)]
            };
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
            arms.push(MatchArm {
                pattern,
                binding,
                body,
            });
        }
        self.expect(TokenKind::RBrace)?;
        Ok((scrutinee, arms, first_arm_expr))
    }

    fn parse_stmts(&mut self) -> Result<Vec<Stmt>, String> {
        let span = self.peek().span;
        match self.peek().kind.clone() {
            TokenKind::Let => {
                self.advance();
                let ownership = match self.peek().kind {
                    TokenKind::Own => {
                        self.advance();
                        Ownership::Own
                    }
                    TokenKind::View => {
                        self.advance();
                        Ownership::View
                    }
                    _ => Ownership::Copy,
                };
                let (name, _) = self.expect_ident()?;
                let (explicit_ty, refinement) = if self.peek().kind == TokenKind::Colon {
                    self.advance();
                    let (t, r) = self.parse_type_with_opt_refinement(true)?;
                    (Some(t), r)
                } else {
                    (None, None)
                };
                self.expect(TokenKind::Eq)?;

                // Emit dedicated `StmtKind::LetMatch` directly (no dummy zero-init).
                if self.peek().kind == TokenKind::Match {
                    let (scrutinee, arms, first_expr) = self.parse_match_expr_arms(|e| {
                        let e_span = e.span;
                        Stmt {
                            kind: StmtKind::Expr(e),
                            span: e_span,
                        }
                    })?;
                    let ty = match explicit_ty {
                        Some(t) => t,
                        None => first_expr
                            .as_ref()
                            .map(Self::infer_expr_type)
                            .unwrap_or(Type::I64),
                    };
                    let eff_own = if ty.is_linear() && ownership == Ownership::Copy {
                        Ownership::Own
                    } else {
                        ownership
                    };
                    return Ok(vec![Stmt {
                        kind: StmtKind::LetMatch {
                            name,
                            ownership: eff_own,
                            ty,
                            refinement,
                            scrutinee,
                            arms,
                        },
                        span,
                    }]);
                }

                let value = self.parse_expr()?;
                let ty = match explicit_ty {
                    Some(t) => t,
                    None => Self::infer_expr_type(&value),
                };
                let eff_own = if ty.is_linear() && ownership == Ownership::Copy {
                    Ownership::Own
                } else {
                    ownership
                };
                Ok(vec![Stmt {
                    kind: StmtKind::Let {
                        name,
                        ownership: eff_own,
                        ty,
                        refinement,
                        value,
                    },
                    span,
                }])
            }
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr_no_struct()?;
                let then_body = self.parse_block()?;
                let else_body = if self.peek().kind == TokenKind::Else {
                    self.advance();
                    if self.peek().kind == TokenKind::If {
                        self.parse_stmts()?
                    } else {
                        self.parse_block()?
                    }
                } else {
                    Vec::new()
                };
                Ok(vec![Stmt {
                    kind: StmtKind::If {
                        cond,
                        then_body,
                        else_body,
                    },
                    span,
                }])
            }
            TokenKind::Match => {
                self.advance();
                let scrutinee = self.parse_expr_no_struct()?;
                self.expect(TokenKind::LBrace)?;
                let mut arms = Vec::new();
                while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                    let (pattern, binding) = self.parse_match_pattern()?;
                    self.expect(TokenKind::FatArrow)?;
                    let body = if self.peek().kind == TokenKind::LBrace {
                        self.parse_block()?
                    } else {
                        let stmts = self.parse_stmts()?;
                        self.eat_optional_semi();
                        stmts
                    };
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                    }
                    arms.push(MatchArm {
                        pattern,
                        binding,
                        body,
                    });
                }
                self.expect(TokenKind::RBrace)?;
                Ok(vec![Stmt {
                    kind: StmtKind::Match { scrutinee, arms },
                    span,
                }])
            }
            TokenKind::While => {
                self.advance();
                let cond = self.parse_expr_no_struct()?;
                let mut invariants = Vec::new();
                let mut decreases = None;
                loop {
                    match self.peek().kind {
                        TokenKind::Inv => {
                            self.advance();
                            invariants.push(self.parse_expr_no_struct()?);
                        }
                        TokenKind::Dec => {
                            self.advance();
                            decreases = Some(self.parse_expr_no_struct()?);
                        }
                        _ => break,
                    }
                }
                let body = self.parse_block()?;
                Ok(vec![Stmt {
                    kind: StmtKind::While {
                        cond,
                        invariants,
                        decreases,
                        body,
                    },
                    span,
                }])
            }
            TokenKind::For => {
                self.advance();
                let (var_name, var_span) = self.expect_ident()?;
                self.expect(TokenKind::In)?;
                let lo = self.parse_expr_no_struct()?;
                let inclusive = match self.peek().kind {
                    TokenKind::DotDot => {
                        self.advance();
                        false
                    }
                    TokenKind::DotDotEq => {
                        self.advance();
                        true
                    }
                    _ => {
                        let t = self.peek();
                        return Err(format!(
                            "line {}:{}: expected '..' or '..=' in for loop range, found {:?}",
                            t.span.line, t.span.col, t.kind
                        ));
                    }
                };
                let hi = self.parse_expr_no_struct()?;
                let mut user_invs = Vec::new();
                while self.peek().kind == TokenKind::Inv {
                    self.advance();
                    user_invs.push(self.parse_expr_no_struct()?);
                }

                let idx = self.desugar_counter;
                self.desugar_counter += 1;
                let mut body = self.parse_block()?;

                let lo_var = format!("__for_lo_{}", idx);
                let hi_var = format!("__for_hi_{}", idx);

                let var_expr = Expr {
                    kind: ExprKind::Var(var_name.clone()),
                    span: var_span,
                };
                let lo_ref = Expr {
                    kind: ExprKind::Var(lo_var.clone()),
                    span,
                };
                let hi_ref = Expr {
                    kind: ExprKind::Var(hi_var.clone()),
                    span,
                };

                let mut invariants = vec![
                    Expr {
                        kind: ExprKind::BinOp(
                            BinOp::Ge,
                            Box::new(var_expr.clone()),
                            Box::new(lo_ref.clone()),
                        ),
                        span,
                    },
                    Expr {
                        kind: ExprKind::BinOp(
                            BinOp::Le,
                            Box::new(var_expr.clone()),
                            Box::new(hi_ref.clone()),
                        ),
                        span,
                    },
                ];
                invariants.extend(user_invs);

                let decreases = Some(Expr {
                    kind: ExprKind::BinOp(
                        BinOp::Sub,
                        Box::new(hi_ref.clone()),
                        Box::new(var_expr.clone()),
                    ),
                    span,
                });

                let inc_stmt = Stmt {
                    kind: StmtKind::Assign {
                        name: var_name.clone(),
                        value: Expr {
                            kind: ExprKind::BinOp(
                                BinOp::Add,
                                Box::new(var_expr.clone()),
                                Box::new(Expr {
                                    kind: ExprKind::Int(1),
                                    span,
                                }),
                            ),
                            span,
                        },
                    },
                    span,
                };

                let let_i = Stmt {
                    kind: StmtKind::Let {
                        name: var_name,
                        ownership: Ownership::Copy,
                        ty: Type::I64,
                        refinement: None,
                        value: lo_ref.clone(),
                    },
                    span: var_span,
                };

                let while_cond = Expr {
                    kind: ExprKind::BinOp(
                        BinOp::Lt,
                        Box::new(var_expr),
                        Box::new(hi_ref.clone()),
                    ),
                    span,
                };

                let guard_cmp = if inclusive { BinOp::Le } else { BinOp::Lt };
                let then_body = if inclusive {
                    if !contains_direct_break(&body) {
                        let peeled_body = body.clone();
                        body.push(inc_stmt);
                        let while_stmt = Stmt {
                            kind: StmtKind::While {
                                cond: while_cond,
                                invariants,
                                decreases,
                                body,
                            },
                            span,
                        };
                        let mut stmts = Vec::with_capacity(2 + peeled_body.len());
                        stmts.push(let_i);
                        stmts.push(while_stmt);
                        stmts.extend(peeled_body);
                        stmts
                    } else {
                        let broke_var = format!("__for_broke_{}", idx);
                        let let_broke = Stmt {
                            kind: StmtKind::Let {
                                name: broke_var.clone(),
                                ownership: Ownership::Copy,
                                ty: Type::Bool,
                                refinement: None,
                                value: Expr {
                                    kind: ExprKind::Bool(false),
                                    span,
                                },
                            },
                            span,
                        };
                        let mut loop_body = rewrite_loop_break(&body, &broke_var);
                        loop_body.push(inc_stmt);
                        let while_stmt = Stmt {
                            kind: StmtKind::While {
                                cond: while_cond,
                                invariants,
                                decreases,
                                body: loop_body,
                            },
                            span,
                        };
                        let peeled_body = rewrite_peeled_break(&body, &broke_var);
                        let peeled_if = Stmt {
                            kind: StmtKind::If {
                                cond: Expr {
                                    kind: ExprKind::UnOp(
                                        UnOp::Not,
                                        Box::new(Expr {
                                            kind: ExprKind::Var(broke_var),
                                            span,
                                        }),
                                    ),
                                    span,
                                },
                                then_body: peeled_body,
                                else_body: Vec::new(),
                            },
                            span,
                        };
                        vec![let_broke, let_i, while_stmt, peeled_if]
                    }
                } else {
                    body.push(inc_stmt);
                    let while_stmt = Stmt {
                        kind: StmtKind::While {
                            cond: while_cond,
                            invariants,
                            decreases,
                            body,
                        },
                        span,
                    };
                    vec![let_i, while_stmt]
                };

                let guard_if = Stmt {
                    kind: StmtKind::If {
                        cond: Expr {
                            kind: ExprKind::BinOp(guard_cmp, Box::new(lo_ref), Box::new(hi_ref)),
                            span,
                        },
                        then_body,
                        else_body: Vec::new(),
                    },
                    span,
                };

                Ok(vec![
                    Stmt {
                        kind: StmtKind::Let {
                            name: lo_var,
                            ownership: Ownership::Copy,
                            ty: Type::I64,
                            refinement: None,
                            value: lo,
                        },
                        span,
                    },
                    Stmt {
                        kind: StmtKind::Let {
                            name: hi_var,
                            ownership: Ownership::Copy,
                            ty: Type::I64,
                            refinement: None,
                            value: hi,
                        },
                        span,
                    },
                    guard_if,
                ])
            }
            TokenKind::Break => {
                self.advance();
                Ok(vec![Stmt {
                    kind: StmtKind::Break,
                    span,
                }])
            }
            TokenKind::Ret => {
                self.advance();
                // Desugar `ret match s { P => e1, _ => e2 }`
                if self.peek().kind == TokenKind::Match {
                    let (scrutinee, arms, _) = self.parse_match_expr_arms(|e| {
                        let e_span = e.span;
                        Stmt {
                            kind: StmtKind::Return(e),
                            span: e_span,
                        }
                    })?;
                    return Ok(vec![Stmt {
                        kind: StmtKind::Match { scrutinee, arms },
                        span,
                    }]);
                }
                let val = if self.peek().kind == TokenKind::RBrace
                    || self.peek().kind == TokenKind::Comma
                    || self.peek().kind == TokenKind::Semi
                {
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    }
                } else {
                    self.parse_expr()?
                };
                Ok(vec![Stmt {
                    kind: StmtKind::Return(val),
                    span,
                }])
            }
            TokenKind::Transition => {
                self.advance();
                let (var, _) = self.expect_ident()?;
                self.expect(TokenKind::Arrow)?;
                let (new_state, _) = self.expect_ident()?;
                Ok(vec![Stmt {
                    kind: StmtKind::Transition { var, new_state },
                    span,
                }])
            }
            TokenKind::Consume => {
                self.advance();
                let (var, _) = self.expect_ident()?;
                Ok(vec![Stmt {
                    kind: StmtKind::Consume { var },
                    span,
                }])
            }
            TokenKind::Ident(name) => {
                if let Some(next) = self.peek_next().cloned() {
                    if next.kind == TokenKind::Eq {
                        self.advance();
                        self.advance();
                        let value = self.parse_expr()?;
                        return Ok(vec![Stmt {
                            kind: StmtKind::Assign { name, value },
                            span,
                        }]);
                    }
                    if next.kind == TokenKind::Dot {
                        let saved = self.pos;
                        self.advance(); // ident
                        let mut fields = Vec::new();
                        let mut ok = true;
                        while self.peek().kind == TokenKind::Dot {
                            self.advance(); // .
                            match self.expect_ident() {
                                Ok((field, _)) => fields.push(field),
                                Err(_) => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok && !fields.is_empty() && self.peek().kind == TokenKind::Eq {
                            self.advance(); // =
                            let value = self.parse_expr()?;
                            return Ok(vec![Stmt {
                                kind: StmtKind::FieldAssign {
                                    target: name,
                                    fields,
                                    value,
                                },
                                span,
                            }]);
                        }
                        self.pos = saved;
                    }
                    if next.kind == TokenKind::LBracket {
                        let saved = self.pos;
                        self.advance();
                        self.advance();
                        if let Ok(idx) = self.parse_expr() {
                            if self.peek().kind == TokenKind::RBracket {
                                self.advance();
                                if self.peek().kind == TokenKind::Eq {
                                    self.advance();
                                    let value = self.parse_expr()?;
                                    return Ok(vec![Stmt {
                                        kind: StmtKind::IndexAssign {
                                            array: name,
                                            index: idx,
                                            value,
                                        },
                                        span,
                                    }]);
                                }
                            }
                        }
                        self.pos = saved;
                    }
                }
                let e = self.parse_expr()?;
                Ok(vec![Stmt {
                    kind: StmtKind::Expr(e),
                    span,
                }])
            }
            _ => {
                let e = self.parse_expr()?;
                Ok(vec![Stmt {
                    kind: StmtKind::Expr(e),
                    span,
                }])
            }
        }
    }

    pub fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_and()?;
        while self.peek().kind == TokenKind::OrOr {
            let span = self.advance().span;
            let right = self.parse_and()?;
            left = Expr {
                kind: ExprKind::BinOp(BinOp::Or, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_bitor()?;
        while self.peek().kind == TokenKind::AndAnd {
            let span = self.advance().span;
            let right = self.parse_bitor()?;
            left = Expr {
                kind: ExprKind::BinOp(BinOp::And, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitor(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_bitxor()?;
        while self.peek().kind == TokenKind::Pipe {
            let span = self.advance().span;
            let right = self.parse_bitxor()?;
            left = Expr {
                kind: ExprKind::BinOp(BinOp::BitOr, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_bitand()?;
        while self.peek().kind == TokenKind::Caret {
            let span = self.advance().span;
            let right = self.parse_bitand()?;
            left = Expr {
                kind: ExprKind::BinOp(BinOp::BitXor, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitand(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_cmp()?;
        while self.peek().kind == TokenKind::Amp {
            let span = self.advance().span;
            let right = self.parse_cmp()?;
            left = Expr {
                kind: ExprKind::BinOp(BinOp::BitAnd, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_shift()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::Ne => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            let span = self.advance().span;
            let right = self.parse_shift()?;
            left = Expr {
                kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            let span = self.advance().span;
            let right = self.parse_add()?;
            left = Expr {
                kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            let span = self.advance().span;
            let right = self.parse_mul()?;
            left = Expr {
                kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            let span = self.advance().span;
            let right = self.parse_unary()?;
            left = Expr {
                kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        match self.peek().kind {
            TokenKind::Minus => {
                let span = self.advance().span;
                if self.peek().kind == TokenKind::IntMinMag {
                    self.advance();
                    return Ok(Expr {
                        kind: ExprKind::Int(i64::MIN),
                        span,
                    });
                }
                let inner = self.parse_unary()?;
                Ok(Expr {
                    kind: ExprKind::UnOp(UnOp::Neg, Box::new(inner)),
                    span,
                })
            }
            TokenKind::Bang => {
                let span = self.advance().span;
                let inner = self.parse_unary()?;
                Ok(Expr {
                    kind: ExprKind::UnOp(UnOp::Not, Box::new(inner)),
                    span,
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.peek().kind == TokenKind::LBracket {
                let span = self.advance().span;
                let idx = self.parse_expr_allow_struct()?;
                self.expect(TokenKind::RBracket)?;
                expr = Expr {
                    kind: ExprKind::Index(Box::new(expr), Box::new(idx)),
                    span,
                };
            } else if self.peek().kind == TokenKind::Dot {
                let span = self.advance().span;
                let (field, _) = self.expect_ident()?;
                expr = Expr {
                    kind: ExprKind::FieldAccess(Box::new(expr), field),
                    span,
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_call_args(&mut self) -> Result<Vec<Expr>, String> {
        self.expect(TokenKind::LParen)?;
        let mut args = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            args.push(self.parse_expr_allow_struct()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok(args)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Int(n) => Ok(Expr {
                kind: ExprKind::Int(n),
                span: tok.span,
            }),
            TokenKind::IntMinMag => Err(format!(
                "line {}:{}: integer literal 9223372036854775808 exceeds i64::MAX (only valid with unary '-')",
                tok.span.line, tok.span.col
            )),
            TokenKind::True => Ok(Expr {
                kind: ExprKind::Bool(true),
                span: tok.span,
            }),
            TokenKind::False => Ok(Expr {
                kind: ExprKind::Bool(false),
                span: tok.span,
            }),
            TokenKind::Str(s) => Ok(Expr {
                kind: ExprKind::Str(s),
                span: tok.span,
            }),
            TokenKind::LParen => {
                if self.peek().kind == TokenKind::RParen {
                    self.advance();
                    return Ok(Expr {
                        kind: ExprKind::Unit,
                        span: tok.span,
                    });
                }
                let inner = self.parse_expr_allow_struct()?;
                self.expect(TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::LBracket => {
                if self.peek().kind == TokenKind::RBracket {
                    self.advance();
                    return Ok(Expr {
                        kind: ExprKind::ArrayLit(Vec::new()),
                        span: tok.span,
                    });
                }
                let first = self.parse_expr_allow_struct()?;
                if self.peek().kind == TokenKind::Semi {
                    self.advance();
                    let len_tok = self.advance();
                    let kind = match len_tok.kind {
                        TokenKind::Int(v) if v >= 0 => {
                            ExprKind::ArrayRepeat(Box::new(first), v as usize)
                        }
                        TokenKind::Ident(const_name) => {
                            let full_name = self.finish_qualified_ident(const_name)?;
                            if let Some(&v) = self.local_consts.get(&full_name) {
                                if v < 0 {
                                    return Err(format!(
                                        "line {}:{}: negative array repeat length const '{}' = {}",
                                        len_tok.span.line, len_tok.span.col, full_name, v
                                    ));
                                }
                                ExprKind::ArrayRepeat(Box::new(first), v as usize)
                            } else {
                                ExprKind::ArrayRepeatConst(Box::new(first), full_name)
                            }
                        }
                        _ => {
                            return Err(format!(
                                "line {}:{}: expected non-negative integer or const identifier in array repeat literal",
                                len_tok.span.line, len_tok.span.col
                            ));
                        }
                    };
                    self.expect(TokenKind::RBracket)?;
                    return Ok(Expr {
                        kind,
                        span: tok.span,
                    });
                }
                let mut elems = vec![first];
                while self.peek().kind == TokenKind::Comma {
                    self.advance();
                    if self.peek().kind == TokenKind::RBracket {
                        break;
                    }
                    elems.push(self.parse_expr_allow_struct()?);
                }
                self.expect(TokenKind::RBracket)?;
                Ok(Expr {
                    kind: ExprKind::ArrayLit(elems),
                    span: tok.span,
                })
            }
            TokenKind::New => {
                let (first, _) = self.expect_ident()?;
                let name = self.finish_qualified_ident(first)?;
                self.expect(TokenKind::At)?;
                let (state, _) = self.expect_ident()?;
                Ok(Expr {
                    kind: ExprKind::NewResource { name, state },
                    span: tok.span,
                })
            }
            TokenKind::Ident(name) => {
                // Qualified path: `crate_name::func(args)`, `crate_name::MyStruct { ... }`,
                // `EnumName::Variant`, `EnumName::Variant(payload)`, or `dep::EnumName::Variant(payload)`
                if self.peek().kind == TokenKind::ColonColon {
                    let mut segments = vec![name];
                    while self.peek().kind == TokenKind::ColonColon {
                        self.advance();
                        let (seg, _) = self.expect_ident()?;
                        segments.push(seg);
                    }
                    let full_path = segments.join("::");
                    if self.peek().kind == TokenKind::LParen {
                        let args = self.parse_call_args()?;
                        if args.len() == 1 {
                            let variant_seg = segments.last().unwrap();
                            let type_seg = &segments[segments.len() - 2];
                            let enum_path = segments[..segments.len() - 1].join("::");
                            let is_known_enum = self.enum_names.contains(&enum_path);
                            let looks_like_enum =
                                starts_with_ascii_upper(type_seg) && starts_with_ascii_upper(variant_seg);
                            if is_known_enum || looks_like_enum {
                                let variant = segments.pop().unwrap();
                                let enum_name = segments.join("::");
                                let payload = args.into_iter().next().unwrap();
                                return Ok(Expr {
                                    kind: ExprKind::EnumVariant {
                                        enum_name,
                                        variant,
                                        payload: Some(Box::new(payload)),
                                    },
                                    span: tok.span,
                                });
                            }
                        }
                        return Ok(Expr {
                            kind: ExprKind::Call {
                                callee: full_path,
                                args,
                            },
                            span: tok.span,
                        });
                    }
                    if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
                        return self.parse_struct_lit(full_path, tok.span);
                    }
                    let variant = segments.pop().unwrap();
                    let enum_name = segments.join("::");
                    return Ok(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name,
                            variant,
                            payload: None,
                        },
                        span: tok.span,
                    });
                }
                // Struct literal `StructName { field: expr, ... }`
                if self.allow_struct_lit
                    && self.struct_names.contains(&name)
                    && self.peek().kind == TokenKind::LBrace
                {
                    return self.parse_struct_lit(name, tok.span);
                }
                // Qualified intrinsic call `io.println(...)`, `os.syscall6(...)`, `mem.load_u8(...)`, etc.
                if self.peek().kind == TokenKind::Dot && is_builtin_ns(&name) {
                    let mut full = name;
                    while self.peek().kind == TokenKind::Dot {
                        self.advance();
                        let (sub, _) = self.expect_ident()?;
                        full.push('.');
                        full.push_str(&sub);
                    }
                    if self.peek().kind == TokenKind::LParen {
                        let args = self.parse_call_args()?;
                        return Ok(Expr {
                            kind: ExprKind::Call { callee: full, args },
                            span: tok.span,
                        });
                    }
                    return Ok(Expr {
                        kind: ExprKind::Var(full),
                        span: tok.span,
                    });
                }
                // Function call `foo(args...)`
                if self.peek().kind == TokenKind::LParen {
                    let args = self.parse_call_args()?;
                    return Ok(Expr {
                        kind: ExprKind::Call { callee: name, args },
                        span: tok.span,
                    });
                }
                Ok(Expr {
                    kind: ExprKind::Var(name),
                    span: tok.span,
                })
            }
            TokenKind::Ret => Ok(Expr {
                kind: ExprKind::Var("ret".to_string()),
                span: tok.span,
            }),
            other => Err(format!(
                "line {}:{}: unexpected token {:?} in expression",
                tok.span.line, tok.span.col, other
            )),
        }
    }

    fn parse_struct_lit(&mut self, name: String, span: Span) -> Result<Expr, String> {
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            let (fname, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let fval = self.parse_expr_allow_struct()?;
            fields.push((fname, fval));
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Expr {
            kind: ExprKind::StructLit { name, fields },
            span,
        })
    }
}

fn contains_direct_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Break => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if contains_direct_break(then_body) || contains_direct_break(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                if arms.iter().any(|a| contains_direct_break(&a.body)) {
                    return true;
                }
            }
            // Breaks inside nested loops belong to the inner loop, not this one.
            StmtKind::While { .. } => {}
            _ => {}
        }
    }
    false
}

fn rewrite_loop_break(stmts: &[Stmt], broke_var: &str) -> Vec<Stmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match &s.kind {
            StmtKind::Break => {
                out.push(Stmt {
                    kind: StmtKind::Assign {
                        name: broke_var.to_string(),
                        value: Expr {
                            kind: ExprKind::Bool(true),
                            span: s.span,
                        },
                    },
                    span: s.span,
                });
                out.push(s.clone());
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                out.push(Stmt {
                    kind: StmtKind::If {
                        cond: cond.clone(),
                        then_body: rewrite_loop_break(then_body, broke_var),
                        else_body: rewrite_loop_break(else_body, broke_var),
                    },
                    span: s.span,
                });
            }
            StmtKind::Match { scrutinee, arms } => {
                let new_arms = arms
                    .iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern.clone(),
                        binding: arm.binding.clone(),
                        body: rewrite_loop_break(&arm.body, broke_var),
                    })
                    .collect();
                out.push(Stmt {
                    kind: StmtKind::Match {
                        scrutinee: scrutinee.clone(),
                        arms: new_arms,
                    },
                    span: s.span,
                });
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                let new_arms = arms
                    .iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern.clone(),
                        binding: arm.binding.clone(),
                        body: rewrite_loop_break(&arm.body, broke_var),
                    })
                    .collect();
                out.push(Stmt {
                    kind: StmtKind::LetMatch {
                        name: name.clone(),
                        ownership: *ownership,
                        ty: ty.clone(),
                        refinement: refinement.clone(),
                        scrutinee: scrutinee.clone(),
                        arms: new_arms,
                    },
                    span: s.span,
                });
            }
            StmtKind::While { .. } => out.push(s.clone()),
            _ => out.push(s.clone()),
        }
    }
    out
}

fn rewrite_peeled_break(stmts: &[Stmt], broke_var: &str) -> Vec<Stmt> {
    let mut out = Vec::new();
    for (idx, s) in stmts.iter().enumerate() {
        match &s.kind {
            StmtKind::Break => {
                out.push(Stmt {
                    kind: StmtKind::Assign {
                        name: broke_var.to_string(),
                        value: Expr {
                            kind: ExprKind::Bool(true),
                            span: s.span,
                        },
                    },
                    span: s.span,
                });
                break;
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } if contains_direct_break(then_body) || contains_direct_break(else_body) => {
                out.push(Stmt {
                    kind: StmtKind::If {
                        cond: cond.clone(),
                        then_body: rewrite_peeled_break(then_body, broke_var),
                        else_body: rewrite_peeled_break(else_body, broke_var),
                    },
                    span: s.span,
                });
                let rest = &stmts[idx + 1..];
                if !rest.is_empty() {
                    let rest_span = rest[0].span;
                    out.push(Stmt {
                        kind: StmtKind::If {
                            cond: Expr {
                                kind: ExprKind::UnOp(
                                    UnOp::Not,
                                    Box::new(Expr {
                                        kind: ExprKind::Var(broke_var.to_string()),
                                        span: rest_span,
                                    }),
                                ),
                                span: rest_span,
                            },
                            then_body: rewrite_peeled_break(rest, broke_var),
                            else_body: Vec::new(),
                        },
                        span: rest_span,
                    });
                }
                break;
            }
            StmtKind::Match { scrutinee, arms }
                if arms.iter().any(|a| contains_direct_break(&a.body)) =>
            {
                let new_arms = arms
                    .iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern.clone(),
                        binding: arm.binding.clone(),
                        body: rewrite_peeled_break(&arm.body, broke_var),
                    })
                    .collect();
                out.push(Stmt {
                    kind: StmtKind::Match {
                        scrutinee: scrutinee.clone(),
                        arms: new_arms,
                    },
                    span: s.span,
                });
                let rest = &stmts[idx + 1..];
                if !rest.is_empty() {
                    let rest_span = rest[0].span;
                    out.push(Stmt {
                        kind: StmtKind::If {
                            cond: Expr {
                                kind: ExprKind::UnOp(
                                    UnOp::Not,
                                    Box::new(Expr {
                                        kind: ExprKind::Var(broke_var.to_string()),
                                        span: rest_span,
                                    }),
                                ),
                                span: rest_span,
                            },
                            then_body: rewrite_peeled_break(rest, broke_var),
                            else_body: Vec::new(),
                        },
                        span: rest_span,
                    });
                }
                break;
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } if arms.iter().any(|a| contains_direct_break(&a.body)) => {
                // Lower to `StmtKind::Match` so arms that broke do not end in an unvalued
                // non-diverging statement inside a `LetMatch`. Each value-producing arm binds
                // `let name = <val>` and executes the remaining statements in the peeled body.
                let rest = &stmts[idx + 1..];
                let new_arms = arms
                    .iter()
                    .map(|arm| {
                        let lowered_body = if let Some(Stmt {
                            kind: StmtKind::Expr(val_expr),
                            ..
                        }) = arm.body.last()
                        {
                            let mut arm_stmts =
                                Vec::with_capacity(arm.body.len() + rest.len());
                            arm_stmts.extend_from_slice(&arm.body[..arm.body.len() - 1]);
                            arm_stmts.push(Stmt {
                                kind: StmtKind::Let {
                                    name: name.clone(),
                                    ownership: *ownership,
                                    ty: ty.clone(),
                                    refinement: refinement.clone(),
                                    value: val_expr.clone(),
                                },
                                span: s.span,
                            });
                            arm_stmts.extend_from_slice(rest);
                            rewrite_peeled_break(&arm_stmts, broke_var)
                        } else {
                            rewrite_peeled_break(&arm.body, broke_var)
                        };
                        MatchArm {
                            pattern: arm.pattern.clone(),
                            binding: arm.binding.clone(),
                            body: lowered_body,
                        }
                    })
                    .collect();
                out.push(Stmt {
                    kind: StmtKind::Match {
                        scrutinee: scrutinee.clone(),
                        arms: new_arms,
                    },
                    span: s.span,
                });
                break;
            }
            StmtKind::While { .. } => out.push(s.clone()),
            _ => out.push(s.clone()),
        }
    }
    out
}

fn starts_with_ascii_upper(s: &str) -> bool {
    s.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
}

fn is_builtin_ns(name: &str) -> bool {
    matches!(
        name,
        "io" | "os" | "mem" | "str" | "clock" | "hw" | "slice" | "fs" | "net"
    )
}
