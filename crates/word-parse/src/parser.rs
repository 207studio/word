use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;
use crate::lexer::{Token, TokenKind};

const MAX_PARSE_DEPTH: usize = 48;
const MAX_STMT_DEPTH: usize = 32;

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    #[allow(dead_code)]
    file_id: u32,
    aliases: HashMap<String, (Type, Option<Expr>)>,
    struct_names: HashSet<String>,
    enum_names: HashSet<String>,
    generic_types: HashSet<String>,
    generic_fns: HashSet<String>,
    type_params: Vec<String>,
    local_consts: BTreeMap<String, i64>,
    local_const_exprs: BTreeMap<String, ExprKind>,
    desugar_counter: usize,
    allow_struct_lit: bool,
    allow_implies: bool,
    self_ty: Option<Type>,
    depth: usize,
    stmt_depth: usize,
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
        let (generic_types, generic_fns) = scan_generic_decls(&tokens);
        Self {
            tokens,
            pos: 0,
            file_id,
            aliases: HashMap::new(),
            struct_names: HashSet::new(),
            enum_names: HashSet::new(),
            generic_types,
            generic_fns,
            type_params: Vec::new(),
            local_consts: BTreeMap::new(),
            local_const_exprs: BTreeMap::new(),
            desugar_counter: 0,
            allow_struct_lit: true,
            allow_implies: true,
            self_ty: None,
            depth: 0,
            stmt_depth: 0,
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
        let (generic_types, generic_fns) = scan_generic_decls(&tokens);
        Self {
            tokens,
            pos: 0,
            file_id,
            aliases,
            struct_names,
            enum_names,
            generic_types,
            generic_fns,
            type_params: Vec::new(),
            local_consts: BTreeMap::new(),
            local_const_exprs: BTreeMap::new(),
            desugar_counter: 0,
            allow_struct_lit: true,
            allow_implies: true,
            self_ty: None,
            depth: 0,
            stmt_depth: 0,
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

    fn expect_member_ident(&mut self) -> Result<(String, Span), String> {
        let t = self.advance();
        match t.kind {
            TokenKind::Ident(s) => Ok((s, t.span)),
            TokenKind::New => Ok(("new".to_string(), t.span)),
            _ => Err(format!(
                "line {}:{}: expected identifier, found {:?}",
                t.span.line, t.span.col, t.kind
            )),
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

    fn split_token(&mut self, rest: TokenKind) {
        self.tokens[self.pos].kind = TokenKind::Gt;
        let mut span = self.tokens[self.pos].span;
        span.col += 1;
        self.tokens.insert(self.pos + 1, Token { kind: rest, span });
        self.pos += 1;
    }

    fn peek_contextual(&self, word: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == word)
    }

    fn kind_at(&self, idx: usize) -> Option<&TokenKind> {
        self.tokens.get(idx).map(|t| &t.kind)
    }

    fn scan_type(&self, mut i: usize, closes: &mut usize, keyword: &mut bool) -> Option<usize> {
        match self.kind_at(i)? {
            TokenKind::I64 | TokenKind::Bool => {
                *keyword = true;
                Some(i + 1)
            }
            TokenKind::LParen => {
                (self.kind_at(i + 1) == Some(&TokenKind::RParen)).then_some(i + 2)
            }
            TokenKind::LBracket => {
                i = self.scan_type(i + 1, closes, keyword)?;
                if *closes != 0 || self.kind_at(i) != Some(&TokenKind::Semi) {
                    return None;
                }
                i += 1;
                if !matches!(self.kind_at(i), Some(TokenKind::Int(_) | TokenKind::Ident(_))) {
                    return None;
                }
                i += 1;
                while self.kind_at(i) == Some(&TokenKind::ColonColon) {
                    i += 2;
                }
                (self.kind_at(i) == Some(&TokenKind::RBracket)).then_some(i + 1)
            }
            TokenKind::Ident(_) => {
                i += 1;
                for sep in [TokenKind::ColonColon, TokenKind::At] {
                    if self.kind_at(i) == Some(&sep)
                        && matches!(self.kind_at(i + 1), Some(TokenKind::Ident(_)))
                    {
                        i += 2;
                    }
                }
                if self.kind_at(i) == Some(&TokenKind::Lt) {
                    let (end, _) = self.scan_type_list(i, closes, keyword)?;
                    i = end;
                }
                Some(i)
            }
            _ => None,
        }
    }

    fn scan_type_list(
        &self,
        lt: usize,
        closes: &mut usize,
        keyword: &mut bool,
    ) -> Option<(usize, usize)> {
        let mut i = lt + 1;
        let mut count = 1;
        loop {
            i = self.scan_type(i, closes, keyword)?;
            if *closes > 0 {
                *closes -= 1;
                return Some((i, count));
            }
            match self.kind_at(i)? {
                TokenKind::Comma => {
                    i += 1;
                    count += 1;
                }
                TokenKind::Gt => return Some((i + 1, count)),
                TokenKind::Shr => {
                    *closes = 1;
                    return Some((i + 1, count));
                }
                _ => return None,
            }
        }
    }

    fn generic_args_end(&self, lt: usize) -> Option<(usize, usize, bool)> {
        let mut closes = 0;
        let mut keyword = false;
        let (end, count) = self.scan_type_list(lt, &mut closes, &mut keyword)?;
        (closes == 0).then_some((end, count, keyword))
    }

    fn generic_args_ahead(&self, path: &[String]) -> bool {
        let Some((end, count, keyword)) = self.generic_args_end(self.pos) else {
            return false;
        };
        match self.kind_at(end) {
            Some(TokenKind::ColonColon) => true,
            Some(TokenKind::LBrace) => self.allow_struct_lit,
            Some(TokenKind::LParen) => {
                let full = path.join("::");
                let last = path.last().map_or("", String::as_str);
                let known = self.struct_names.contains(&full)
                    || self.enum_names.contains(&full)
                    || self.generic_types.contains(last)
                    || self.generic_fns.contains(last);
                let builtin_arg = count == 1
                    && matches!(
                        self.kind_at(self.pos + 1),
                        Some(TokenKind::Ident(s))
                            if s == "u8" || Type::from_contextual_numeric(s).is_some()
                    );
                known || keyword || builtin_arg
            }
            _ => false,
        }
    }

    fn enter_depth(&mut self, span: Span) -> Result<(), String> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(format!(
                "line {}:{}: nesting depth exceeds maximum limit ({})",
                span.line, span.col, MAX_PARSE_DEPTH
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn enter_stmt_depth(&mut self, span: Span) -> Result<(), String> {
        if self.stmt_depth >= MAX_STMT_DEPTH || self.depth >= MAX_PARSE_DEPTH {
            return Err(format!(
                "line {}:{}: nesting depth exceeds maximum limit ({})",
                span.line, span.col, MAX_STMT_DEPTH
            ));
        }
        self.stmt_depth += 1;
        self.depth += 1;
        Ok(())
    }

    fn leave_stmt_depth(&mut self) {
        self.stmt_depth = self.stmt_depth.saturating_sub(1);
        self.depth = self.depth.saturating_sub(1);
    }

    fn parse_unrefined_type(&mut self, ctx: &str) -> Result<Type, String> {
        let span = self.peek().span;
        let (ty, alias_ref) = self.parse_type_with_refinement()?;
        if alias_ref.is_some() {
            return Err(format!(
                "line {}:{}: refined type alias cannot be used in {}; attach refinements on parameters, `let` bindings, or return types",
                span.line, span.col, ctx
            ));
        }
        Ok(ty)
    }

    fn parse_type_args(&mut self) -> Result<Vec<Type>, String> {
        self.expect(TokenKind::Lt)?;
        let mut args = vec![self.parse_unrefined_type("generic type argument")?];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            args.push(self.parse_unrefined_type("generic type argument")?);
        }
        self.expect_type_gt()?;
        Ok(args)
    }

    fn parse_type_params(&mut self) -> Result<Vec<String>, String> {
        let (params, bounds) = self.parse_type_params_with_bounds()?;
        if let Some((tp, bs)) = bounds.first() {
            let sp = bs.first().map_or(self.peek().span, |b| b.span);
            return Err(format!(
                "line {}:{}: interface bounds on type parameter '{}' are only supported on `fn` and `impl` declarations",
                sp.line, sp.col, tp
            ));
        }
        Ok(params)
    }

    fn parse_type_params_with_bounds(
        &mut self,
    ) -> Result<(Vec<String>, Vec<(String, Vec<TypeBound>)>), String> {
        let mut params: Vec<String> = Vec::new();
        let mut bounds: Vec<(String, Vec<TypeBound>)> = Vec::new();
        if self.peek().kind != TokenKind::Lt {
            return Ok((params, bounds));
        }
        self.advance();
        loop {
            let (name, span) = self.expect_ident()?;
            reject_reserved_ident(&name, span)?;
            if name == "u8" || name == "Slice" || Type::from_contextual_numeric(&name).is_some() {
                return Err(format!(
                    "line {}:{}: type parameter '{}' shadows a builtin type",
                    span.line, span.col, name
                ));
            }
            if params.contains(&name) {
                return Err(format!(
                    "line {}:{}: duplicate type parameter '{}'",
                    span.line, span.col, name
                ));
            }
            params.push(name.clone());
            if self.peek().kind == TokenKind::Colon {
                self.advance();
                let mut param_bounds = Vec::new();
                loop {
                    let bspan = self.peek().span;
                    let (first, _) = self.expect_ident()?;
                    let iface = self.finish_qualified_ident(first)?;
                    let args = if self.peek().kind == TokenKind::Lt {
                        let saved = std::mem::replace(&mut self.type_params, params.clone());
                        let res = self.parse_type_args();
                        self.type_params = saved;
                        res?
                    } else {
                        Vec::new()
                    };
                    param_bounds.push(TypeBound {
                        iface,
                        args,
                        span: bspan,
                    });
                    if self.peek().kind == TokenKind::Plus {
                        self.advance();
                    } else {
                        break;
                    }
                }
                bounds.push((name, param_bounds));
            }
            if self.peek().kind != TokenKind::Comma {
                break;
            }
            self.advance();
        }
        self.expect_type_gt()?;
        Ok((params, bounds))
    }

    fn parse_effect_clause(&mut self, effects: &mut Vec<String>) -> Result<(), String> {
        self.expect(TokenKind::Eff)?;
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
        Ok(())
    }

    fn expect_type_gt(&mut self) -> Result<(), String> {
        match self.peek().kind {
            TokenKind::Gt => {
                self.advance();
                Ok(())
            }
            TokenKind::Shr => {
                // Split `>>` into two `>` tokens for nested generic types like `Slice<Slice<u8>>`.
                self.split_token(TokenKind::Gt);
                Ok(())
            }
            TokenKind::Ge => {
                // Split `>=` into `>` + `=` for bindings like `let s: Slice<u8>= x`.
                self.split_token(TokenKind::Eq);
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
            ExprKind::Cast(e, ty) => {
                let v = self.eval_const_i64(e)?;
                let (lo, hi) = ty.int_bounds()?;
                (lo..=hi).contains(&i128::from(v)).then_some(v)
            }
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

    fn predeclare_types(&mut self) {
        let mut const_positions = Vec::new();
        let mut aliases = Vec::new();
        let mut declared = HashSet::new();
        for (at, w) in self.tokens.windows(2).enumerate() {
            let TokenKind::Ident(name) = &w[1].kind else {
                continue;
            };
            if w[0].kind == TokenKind::Const {
                const_positions.push(at);
                continue;
            }
            if !matches!(w[0].kind, TokenKind::Struct | TokenKind::Enum | TokenKind::Type)
                || !declared.insert(name.clone())
                || self.aliases.contains_key(name)
                || self.struct_names.contains(name)
                || self.enum_names.contains(name)
                || Type::from_contextual_numeric(name).is_some()
                || is_builtin_os_result_enum(name)
            {
                continue;
            }
            match w[0].kind {
                TokenKind::Struct => {
                    self.struct_names.insert(name.clone());
                }
                TokenKind::Enum => {
                    self.enum_names.insert(name.clone());
                }
                _ => aliases.push(at),
            }
        }
        let pre_consts = self.scan_predeclared_consts(const_positions);
        self.predeclare_aliases(aliases, &pre_consts);
    }

    fn eval_const_expr_kind(&self, expr: &Expr, target_ty: &Type) -> Option<ExprKind> {
        let raw = self.eval_const_raw(expr)?;
        Some(match (target_ty, raw) {
            (ty, ExprKind::Int(n)) if ty.is_integer() => {
                if *ty == Type::I64 {
                    ExprKind::Int(n)
                } else {
                    ExprKind::Cast(
                        Box::new(Expr {
                            kind: ExprKind::Int(n),
                            span: expr.span,
                        }),
                        ty.clone(),
                    )
                }
            }
            (ty, ExprKind::Float(bits)) if ty.is_float() => ExprKind::Cast(
                Box::new(Expr {
                    kind: ExprKind::Float(bits),
                    span: expr.span,
                }),
                ty.clone(),
            ),
            (_, other) => other,
        })
    }

    fn eval_const_raw(&self, expr: &Expr) -> Option<ExprKind> {
        match &expr.kind {
            ExprKind::Int(n) => Some(ExprKind::Int(*n)),
            ExprKind::Bool(b) => Some(ExprKind::Bool(*b)),
            ExprKind::Float(bits) => Some(ExprKind::Float(*bits)),
            ExprKind::Var(name) => match self.local_const_exprs.get(name)? {
                ExprKind::Cast(inner, _) => Some(inner.kind.clone()),
                other => Some(other.clone()),
            },
            ExprKind::UnOp(UnOp::Neg, e) => match self.eval_const_raw(e)? {
                ExprKind::Int(n) => n.checked_neg().map(ExprKind::Int),
                ExprKind::Float(bits) => {
                    let v = -f64::from_bits(bits);
                    v.is_finite().then(|| ExprKind::Float(v.to_bits()))
                }
                _ => None,
            },
            ExprKind::UnOp(UnOp::Not, e) => match self.eval_const_raw(e)? {
                ExprKind::Bool(b) => Some(ExprKind::Bool(!b)),
                _ => None,
            },
            ExprKind::Cast(e, ty) => match self.eval_const_raw(e)? {
                ExprKind::Int(v) if ty.is_integer() => {
                    let (lo, hi) = ty.int_bounds()?;
                    (lo..=hi).contains(&i128::from(v)).then_some(ExprKind::Int(v))
                }
                ExprKind::Int(v) if ty.is_float() => {
                    let fv = if *ty == Type::F32 { (v as f32) as f64 } else { v as f64 };
                    fv.is_finite().then(|| ExprKind::Float(fv.to_bits()))
                }
                ExprKind::Float(bits) if ty.is_float() => {
                    let v = f64::from_bits(bits);
                    let fv = if *ty == Type::F32 { (v as f32) as f64 } else { v };
                    fv.is_finite().then(|| ExprKind::Float(fv.to_bits()))
                }
                _ => None,
            },
            ExprKind::BinOp(op, l, r) => match (self.eval_const_raw(l)?, self.eval_const_raw(r)?) {
                (ExprKind::Int(lv), ExprKind::Int(rv)) => match op {
                    BinOp::Add => lv.checked_add(rv).map(ExprKind::Int),
                    BinOp::Sub => lv.checked_sub(rv).map(ExprKind::Int),
                    BinOp::Mul => lv.checked_mul(rv).map(ExprKind::Int),
                    BinOp::Div if rv != 0 => lv.checked_div(rv).map(ExprKind::Int),
                    BinOp::Mod if rv != 0 => lv.checked_rem(rv).map(ExprKind::Int),
                    BinOp::BitAnd => Some(ExprKind::Int(lv & rv)),
                    BinOp::BitOr => Some(ExprKind::Int(lv | rv)),
                    BinOp::BitXor => Some(ExprKind::Int(lv ^ rv)),
                    BinOp::Shl => u32::try_from(rv)
                        .ok()
                        .and_then(|s| (s < 64).then(|| ExprKind::Int(lv.wrapping_shl(s)))),
                    BinOp::Shr => u32::try_from(rv)
                        .ok()
                        .and_then(|s| (s < 64).then(|| ExprKind::Int(lv.wrapping_shr(s)))),
                    BinOp::Eq => Some(ExprKind::Bool(lv == rv)),
                    BinOp::Ne => Some(ExprKind::Bool(lv != rv)),
                    BinOp::Lt => Some(ExprKind::Bool(lv < rv)),
                    BinOp::Le => Some(ExprKind::Bool(lv <= rv)),
                    BinOp::Gt => Some(ExprKind::Bool(lv > rv)),
                    BinOp::Ge => Some(ExprKind::Bool(lv >= rv)),
                    _ => None,
                },
                (ExprKind::Bool(a), ExprKind::Bool(b)) => match op {
                    BinOp::And => Some(ExprKind::Bool(a && b)),
                    BinOp::Or => Some(ExprKind::Bool(a || b)),
                    BinOp::Eq => Some(ExprKind::Bool(a == b)),
                    BinOp::Ne => Some(ExprKind::Bool(a != b)),
                    _ => None,
                },
                (ExprKind::Float(ab), ExprKind::Float(bb)) => {
                    let (a, b) = (f64::from_bits(ab), f64::from_bits(bb));
                    match op {
                        BinOp::Add => { let v = a + b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                        BinOp::Sub => { let v = a - b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                        BinOp::Mul => { let v = a * b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                        BinOp::Div if b != 0.0 => { let v = a / b; v.is_finite().then(|| ExprKind::Float(v.to_bits())) }
                        BinOp::Eq => Some(ExprKind::Bool(a == b)),
                        BinOp::Ne => Some(ExprKind::Bool(a != b)),
                        BinOp::Lt => Some(ExprKind::Bool(a < b)),
                        BinOp::Le => Some(ExprKind::Bool(a <= b)),
                        BinOp::Gt => Some(ExprKind::Bool(a > b)),
                        BinOp::Ge => Some(ExprKind::Bool(a >= b)),
                        _ => None,
                    }
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn scan_predeclared_consts(&mut self, mut pending: Vec<usize>) -> BTreeMap<String, ExprKind> {
        let mut out = BTreeMap::new();
        if pending.is_empty() {
            return out;
        }
        let tokens = self.tokens.clone();
        let saved_consts = self.local_consts.clone();
        let saved_exprs = self.local_const_exprs.clone();
        let (pos, counter, allow) = (self.pos, self.desugar_counter, self.allow_struct_lit);
        for _ in 0..8 {
            let before = pending.len();
            pending.retain(|&at| {
                self.pos = at;
                let parsed = self.parse_const(false);
                if self.tokens.len() != tokens.len() {
                    self.tokens.clone_from(&tokens);
                }
                match parsed {
                    Ok(c) => {
                        if let Some(v) = self.eval_const_i64(&c.value) {
                            self.local_consts.insert(c.name.clone(), v);
                        }
                        if let Some(ek) = self.eval_const_expr_kind(&c.value, &c.ty) {
                            self.local_const_exprs.insert(c.name.clone(), ek.clone());
                            out.insert(c.name, ek);
                            return false;
                        }
                        true
                    }
                    Err(_) => true,
                }
            });
            if pending.len() == before || pending.is_empty() {
                break;
            }
        }
        self.local_consts = saved_consts;
        self.local_const_exprs = saved_exprs;
        self.pos = pos;
        self.desugar_counter = counter;
        self.allow_struct_lit = allow;
        out
    }

    fn predeclare_aliases(&mut self, mut pending: Vec<usize>, pre_consts: &BTreeMap<String, ExprKind>) {
        if pending.is_empty() {
            return;
        }
        let tokens = self.tokens.clone();
        let (pos, counter, allow) = (self.pos, self.desugar_counter, self.allow_struct_lit);
        loop {
            let before = pending.len();
            pending.retain(|&at| {
                self.pos = at;
                let parsed = self.parse_type_alias(false);
                if self.tokens.len() != tokens.len() {
                    self.tokens.clone_from(&tokens);
                }
                match parsed {
                    Ok(mut a) if !has_named_array(&a.base) => {
                        if let Some(ref mut ref_expr) = a.refinement {
                            subst_local_consts_in_expr(ref_expr, pre_consts);
                        }
                        self.aliases.insert(a.name, (a.base, a.refinement));
                        false
                    }
                    _ => true,
                }
            });
            if pending.len() == before {
                break;
            }
        }
        self.pos = pos;
        self.desugar_counter = counter;
        self.allow_struct_lit = allow;
    }

    pub fn parse_program(&mut self) -> Result<Program, String> {
        let mut program = self.parse_program_raw()?;
        let has_const_defaults = !program.consts.is_empty()
            && program
                .structs
                .iter()
                .any(|s| s.defaults.iter().any(Option::is_some));
        if word_surface::program_has_control_exprs(&program) || has_const_defaults {
            word_surface::resolve_surface(&mut program)?;
        }
        Ok(program)
    }

    pub fn parse_program_raw(&mut self) -> Result<Program, String> {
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

        self.predeclare_types();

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

            if self.peek_contextual("extern") {
                self.parse_extern(is_pub, &mut extern_fns, &mut functions)?;
                continue;
            }
            if !is_pub && self.peek_contextual("drop") {
                let d = self.parse_drop()?;
                if drops.iter().any(|x| x.type_name == d.type_name) {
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
                self.struct_names.insert(s.name.clone());
                structs.push(s);
                continue;
            }

            match self.peek().kind {
                TokenKind::Const => {
                    let c = self.parse_const(is_pub)?;
                    consts.push(c);
                }
                TokenKind::Resource => resources.push(self.parse_resource(is_pub)?),
                TokenKind::Struct => {
                    let s = self.parse_struct(is_pub, false)?;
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
                    let mut expanded_ref = alias.refinement.clone();
                    if let Some(ref mut ref_expr) = expanded_ref {
                        subst_local_consts_in_expr(ref_expr, &self.local_const_exprs);
                    }
                    self.aliases
                        .insert(alias.name.clone(), (alias.base.clone(), expanded_ref));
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
            ifaces,
            iface_impls,
            functions,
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

    fn parse_const(&mut self, is_pub: bool) -> Result<ConstDecl, String> {
        let tok = self.expect(TokenKind::Const)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_unrefined_type("`const` declaration")?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.eat_optional_semi();
        if let Some(v) = self.eval_const_i64(&value) {
            self.local_consts.insert(name.clone(), v);
        }
        if let Some(ek) = self.eval_const_expr_kind(&value, &ty) {
            self.local_const_exprs.insert(name.clone(), ek);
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

    fn parse_struct(&mut self, is_pub: bool, is_opaque: bool) -> Result<StructDecl, String> {
        let tok = self.expect(TokenKind::Struct)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let type_params = self.parse_type_params()?;
        self.type_params = type_params.clone();
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        let mut defaults = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            let (fname, fspan) = self.expect_ident()?;
            reject_reserved_ident(&fname, fspan)?;
            self.expect(TokenKind::Colon)?;
            let fty = self.parse_unrefined_type("struct field")?;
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
        let mut models = Vec::new();
        let mut invariants = Vec::new();
        loop {
            if self.peek().kind == TokenKind::Inv {
                let inv = self.advance();
                if !is_opaque {
                    return Err(format!(
                        "line {}:{}: `inv` requires an `opaque struct`, '{}' is not opaque",
                        inv.span.line, inv.span.col, name
                    ));
                }
                invariants.push(self.parse_expr_no_struct()?);
            } else if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "model") {
                let mtok = self.advance();
                if !is_opaque {
                    return Err(format!(
                        "line {}:{}: `model` requires an `opaque struct`, '{}' is not opaque",
                        mtok.span.line, mtok.span.col, name
                    ));
                }
                let (mname, mspan) = self.expect_ident()?;
                reject_reserved_ident(&mname, mspan)?;
                self.expect(TokenKind::Colon)?;
                let mty = self.parse_unrefined_type("struct model field")?;
                self.expect(TokenKind::Eq)?;
                let mexpr = self.parse_expr_no_struct()?;
                models.push(ModelField {
                    name: mname,
                    ty: mty,
                    expr: mexpr,
                    span: mspan,
                });
            } else {
                break;
            }
        }
        self.type_params.clear();
        Ok(StructDecl {
            is_pub,
            crate_name: String::new(),
            name,
            fields,
            defaults,
            is_opaque,
            models,
            invariants,
            type_params,
            mono_origin: None,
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
                return Err(format!(
                    "line {}:{}: duplicate enum variant '{}' in enum '{}'",
                    vspan.line, vspan.col, vname, name
                ));
            }
            let payload = if self.peek().kind == TokenKind::LParen {
                self.advance();
                let payload_ty = self.parse_unrefined_type("enum variant payload")?;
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

    fn parse_type_alias(&mut self, is_pub: bool) -> Result<TypeAlias, String> {
        let tok = self.expect(TokenKind::Type)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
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
        let start_span = self.peek().span;
        self.enter_depth(start_span)?;
        let res = self.parse_type_with_refinement_inner();
        self.leave_depth();
        res
    }

    fn parse_type_with_refinement_inner(&mut self) -> Result<(Type, Option<Expr>), String> {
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
                let elem = self.parse_unrefined_type("array element type")?;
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
                reject_reserved_ident(&name, id_span)?;
                if name == "u8" {
                    (Type::U8, None)
                } else if name == "Slice" {
                    self.expect(TokenKind::Lt)?;
                    let elem = self.parse_unrefined_type("`Slice` element type")?;
                    self.expect_type_gt()?;
                    (Type::Slice(Box::new(elem)), None)
                } else {
                    self.parse_named_type(name, id_span)?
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

    fn parse_named_type(
        &mut self,
        name: String,
        id_span: Span,
    ) -> Result<(Type, Option<Expr>), String> {
        let mut full_name = name;
        if self.peek().kind == TokenKind::ColonColon {
            self.advance();
            if self.peek().kind != TokenKind::Lt {
                let (sub, _) = self.expect_ident()?;
                full_name = format!("{}::{}", full_name, sub);
            }
        }
        if full_name == "Self" {
            if let Some(ref self_ty) = self.self_ty {
                return Ok((self_ty.clone(), None));
            }
        }
        if self.type_params.contains(&full_name) {
            return Ok((Type::TypeParam(full_name), None));
        }
        if self.peek().kind == TokenKind::At {
            self.advance();
            let (state, _) = self.expect_ident()?;
            let ty = Type::Resource {
                name: full_name,
                state,
            };
            return Ok((ty, None));
        }
        if let Some(found) = self.aliases.get(&full_name).cloned() {
            return Ok(found);
        }
        let is_struct = self.struct_names.contains(&full_name);
        let is_enum =
            self.enum_names.contains(&full_name) || is_builtin_os_result_enum(&full_name);
        if self.peek().kind == TokenKind::Lt
            && (is_struct || is_enum || self.generic_types.contains(&full_name))
        {
            let args = self.parse_type_args()?;
            return Ok((
                Type::Generic {
                    name: full_name,
                    args,
                },
                None,
            ));
        }
        let ty = if is_struct {
            Type::Struct(full_name)
        } else if is_enum {
            Type::Enum(full_name)
        } else if let Some(numeric) = Type::from_contextual_numeric(&full_name) {
            numeric
        } else {
            return Err(format!(
                "line {}:{}: unknown type '{}'",
                id_span.line, id_span.col, full_name
            ));
        };
        Ok((ty, None))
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
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let (type_params, type_bounds) = self.parse_type_params_with_bounds()?;
        self.type_params = type_params.clone();
        let params = self.parse_params()?;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type()?;
        let mut f = self.parse_fn_tail(
            is_pub,
            fn_tok.span,
            name,
            type_params,
            params,
            ret_ty,
            ret_refinement,
        )?;
        f.ret_ownership = ret_ownership;
        f.type_bounds = type_bounds;
        Ok(f)
    }

    fn parse_params(&mut self) -> Result<Vec<Param>, String> {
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
                TokenKind::Ident(ref s)
                    if s == "inout"
                        && matches!(
                            self.peek_next().map(|t| &t.kind),
                            Some(TokenKind::Ident(_))
                        ) =>
                {
                    self.advance();
                    Ownership::Inout
                }
                _ => Ownership::Copy,
            };
            let (pname, p_id_span) = self.expect_ident()?;
            reject_reserved_ident(&pname, p_id_span)?;
            let (ty, refinement) = if pname == "self" && self.peek().kind != TokenKind::Colon {
                let Some(ref self_ty) = self.self_ty else {
                    return Err(format!(
                        "line {}:{}: shorthand `self` parameter is only valid inside `impl` blocks",
                        p_span.line, p_span.col
                    ));
                };
                (self_ty.clone(), None)
            } else {
                self.expect(TokenKind::Colon)?;
                self.parse_type_with_opt_refinement(true)?
            };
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
        Ok(params)
    }

    fn parse_return_type(&mut self) -> Result<(Ownership, Type, Option<Expr>), String> {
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
        Ok((ownership, ret_ty, ret_refinement))
    }

    fn parse_fn_tail(
        &mut self,
        is_pub: bool,
        span: Span,
        name: String,
        type_params: Vec<String>,
        params: Vec<Param>,
        ret_ty: Type,
        ret_refinement: Option<Expr>,
    ) -> Result<FnDecl, String> {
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
        self.type_params.clear();
        Ok(FnDecl {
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

    fn parse_iface(&mut self, is_pub: bool) -> Result<IfaceDecl, String> {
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
            let params = self.parse_params()?;
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type()?;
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
                    TokenKind::Ens => {
                        self.advance();
                        ensures.push(self.parse_expr_no_struct()?);
                    }
                    TokenKind::Dec => {
                        self.advance();
                        decreases = Some(self.parse_expr_no_struct()?);
                    }
                    _ => break,
                }
            }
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

    fn parse_impl(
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
            other => other.display(),
        };
        let saved_self = self.self_ty.replace(target_ty.clone());
        self.expect(TokenKind::LBrace)?;
        let mut method_fns = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let is_pub = if self.peek().kind == TokenKind::Pub {
                self.advance();
                true
            } else {
                iface_header.is_some()
            };
            let fn_tok = self.expect(TokenKind::Fn)?;
            let (mname, mspan) = self.expect_member_ident()?;
            reject_reserved_ident(&mname, mspan)?;
            let (fn_type_params, fn_type_bounds) = self.parse_type_params_with_bounds()?;
            let mut combined_tps = impl_type_params.clone();
            for tp in fn_type_params {
                if combined_tps.contains(&tp) {
                    return Err(format!(
                        "line {}:{}: method type parameter '{}' shadows enclosing impl type parameter",
                        fn_tok.span.line, fn_tok.span.col, tp
                    ));
                }
                combined_tps.push(tp);
            }
            let mut combined_bounds = impl_type_bounds.clone();
            combined_bounds.extend(fn_type_bounds);
            self.type_params = combined_tps.clone();
            let params = self.parse_params()?;
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type()?;
            let target_mangle = mangle_impl_target(&target_ty, &target_base, &impl_type_params);
            let mangled = if let Some((ref iname, ref iargs)) = iface_header {
                let iface_mangle = mangle_impl_iface(iname, iargs, &impl_type_params);
                format!("{}__i_{}__m_{}", target_mangle, iface_mangle, mname)
            } else {
                format!("{}__m_{}", target_mangle, mname)
            };
            let mut f = self.parse_fn_tail(
                is_pub,
                fn_tok.span,
                mangled.clone(),
                combined_tps,
                params,
                ret_ty,
                ret_refinement,
            )?;
            f.ret_ownership = ret_ownership;
            f.type_bounds = combined_bounds;
            let specialized_target = matches!(&target_ty, Type::Generic { args, .. } if !args.is_empty() && !args_are_distinct_tps(args, &impl_type_params));
            f.method_of = Some(if specialized_target {
                target_ty.display()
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
                method_fns,
                span: impl_span,
            });
        }
        self.self_ty = saved_self;
        self.type_params = saved_tps;
        Ok(())
    }

    fn parse_drop(&mut self) -> Result<DropDecl, String> {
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
        let body = self.parse_block()?;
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

    fn parse_extern(
        &mut self,
        is_pub: bool,
        externs: &mut Vec<ExternFnDecl>,
        functions: &mut Vec<FnDecl>,
    ) -> Result<(), String> {
        self.advance();
        let abi = self.advance();
        if !matches!(&abi.kind, TokenKind::Str(s) if s == "C") {
            return Err(format!(
                "line {}:{}: expected ABI string \"C\" after 'extern', found {:?}",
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
            return Err(format!(
                "line {}:{}: extern \"C\" function '{}' cannot be generic",
                span.line, span.col, name
            ));
        }
        let params = self.parse_params()?;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type()?;
        if ret_ownership != Ownership::Copy {
            return Err(format!(
                "line {}:{}: extern \"C\" function '{}' cannot return a borrow",
                span.line, span.col, name
            ));
        }
        let mut effects = Vec::new();
        let after_effects = self.pos;
        while self.peek().kind == TokenKind::Eff {
            self.parse_effect_clause(&mut effects)?;
        }
        if self.peek().kind != TokenKind::Semi {
            if !allow_body {
                let t = self.peek();
                return Err(format!(
                    "line {}:{}: expected ';' after declaration in extern block, found {:?}",
                    t.span.line, t.span.col, t.kind
                ));
            }
            self.pos = after_effects;
            let mut f = self.parse_fn_tail(
                is_pub,
                span,
                name,
                Vec::new(),
                params,
                ret_ty,
                ret_refinement,
            )?;
            f.is_extern_c = true;
            functions.push(f);
            return Ok(());
        }
        self.advance();
        if ret_refinement.is_some() {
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
            span,
        });
        Ok(())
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
                                    | TokenKind::Semi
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
        let lbrace = self.expect(TokenKind::LBrace)?;
        self.enter_stmt_depth(lbrace.span)?;
        let res = (|| {
            let mut stmts = Vec::new();
            while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                stmts.extend(self.parse_stmts()?);
                while self.peek().kind == TokenKind::Semi {
                    self.advance();
                }
            }
            self.expect(TokenKind::RBrace)?;
            Ok(stmts)
        })();
        self.leave_stmt_depth();
        res
    }

    fn infer_expr_type(&self, value: &Expr) -> Type {
        let is_int_literal = |e: &Expr| match &e.kind {
            ExprKind::Int(_) => true,
            ExprKind::UnOp(UnOp::Neg, inner) => matches!(inner.kind, ExprKind::Int(_)),
            _ => false,
        };
        let nominal = |name: &str, type_args: &[Type], ty: fn(String) -> Type| {
            let last = name.rsplit("::").next().unwrap_or(name);
            if !type_args.is_empty() {
                Type::Generic {
                    name: name.to_string(),
                    args: type_args.to_vec(),
                }
            } else if self.generic_types.contains(last) {
                Type::Infer
            } else {
                ty(name.to_string())
            }
        };
        let int = || Box::new(Type::I64);
        match &value.kind {
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Unit => Type::Unit,
            ExprKind::ArrayLit(elems) if elems.iter().all(is_int_literal) => {
                Type::Array(int(), elems.len())
            }
            ExprKind::ArrayRepeat(elem, n) if is_int_literal(elem) => Type::Array(int(), *n),
            ExprKind::ArrayRepeatConst(elem, name) if is_int_literal(elem) => {
                Type::NamedArray(int(), name.clone())
            }
            ExprKind::StructLit {
                name, type_args, ..
            } => nominal(name, type_args, Type::Struct),
            ExprKind::EnumVariant {
                enum_name,
                type_args,
                ..
            } => nominal(enum_name, type_args, Type::Enum),
            ExprKind::NewResource { name, state } => Type::Resource {
                name: name.clone(),
                state: state.clone(),
            },
            ExprKind::Call { callee, .. } => match callee.as_str() {
                "fs.open" => Type::Enum("FileResult".to_string()),
                "net.tcp_listen" => Type::Enum("TcpListenerResult".to_string()),
                "net.tcp_accept" | "net.tcp_connect" => Type::Enum("TcpStreamResult".to_string()),
                "thread.spawn" => Type::Resource {
                    name: "Thread".to_string(),
                    state: "Running".to_string(),
                },
                "os.env" => Type::Slice(Box::new(Type::U8)),
                _ => Type::Infer,
            },
            _ => Type::Infer,
        }
    }

    fn parse_match_pattern(&mut self) -> Result<(Option<Expr>, Option<String>), String> {
        if self.peek().kind == TokenKind::Dot {
            let start_span = self.advance().span;
            let (variant, _) = self.expect_ident()?;
            let binding = if self.peek().kind == TokenKind::LParen {
                self.advance();
                let (bind_ident, bspan) = self.expect_ident()?;
                reject_reserved_ident(&bind_ident, bspan)?;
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
                        enum_name: String::new(),
                        variant,
                        payload: None,
                        type_args: Vec::new(),
                    },
                    span: start_span,
                }),
                binding,
            ));
        }
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "_" {
                self.advance();
                return Ok((None, None));
            }
            let generic_path = matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Lt))
                && self
                    .generic_args_end(self.pos + 1)
                    .is_some_and(|(end, ..)| self.kind_at(end) == Some(&TokenKind::ColonColon));
            if generic_path
                || matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::ColonColon))
            {
                let start_span = self.peek().span;
                let (first, _) = self.expect_ident()?;
                let mut segments = vec![first];
                let mut type_args = Vec::new();
                let mut generic_at = 0;
                loop {
                    let turbofish = self.peek().kind == TokenKind::ColonColon
                        && self.peek_next().map(|t| &t.kind) == Some(&TokenKind::Lt);
                    if turbofish {
                        self.advance();
                    }
                    if type_args.is_empty() && self.peek().kind == TokenKind::Lt {
                        type_args = self.parse_type_args()?;
                        generic_at = segments.len();
                    } else if self.peek().kind == TokenKind::ColonColon {
                        self.advance();
                        let (seg, _) = self.expect_ident()?;
                        segments.push(seg);
                    } else {
                        break;
                    }
                }
                if !type_args.is_empty() && segments.len() != generic_at + 1 {
                    return Err(format!(
                        "line {}:{}: expected one variant name after generic arguments in pattern",
                        start_span.line, start_span.col
                    ));
                }
                let variant = segments.pop().unwrap();
                let enum_name = segments.join("::");
                let binding = if self.peek().kind == TokenKind::LParen {
                    self.advance();
                    let (bind_ident, bspan) = self.expect_ident()?;
                    reject_reserved_ident(&bind_ident, bspan)?;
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
                            type_args,
                        },
                        span: start_span,
                    }),
                    binding,
                ));
            }
        }
        let saved_implies = self.allow_implies;
        self.allow_implies = false;
        let expr_res = self.parse_expr_no_struct();
        self.allow_implies = saved_implies;
        let expr = expr_res?;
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
                promote_tail_value_stmt(&mut block);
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
                let (name, nspan) = self.expect_ident()?;
                reject_reserved_ident(&name, nspan)?;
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
                    let ty = explicit_ty.unwrap_or_else(|| {
                        first_expr
                            .as_ref()
                            .map_or(Type::Infer, |e| self.infer_expr_type(e))
                    });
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
                let ty = explicit_ty.unwrap_or_else(|| self.infer_expr_type(&value));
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
                        let if_span = self.peek().span;
                        self.enter_depth(if_span)?;
                        let r = self.parse_stmts();
                        self.leave_depth();
                        r?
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
                        self.enter_stmt_depth(span)?;
                        let res = self.parse_stmts();
                        self.leave_stmt_depth();
                        let stmts = res?;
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
                reject_reserved_ident(&var_name, var_span)?;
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
                        name: var_name.clone(),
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
                        let peel_invs = invariants.clone();
                        let while_stmt = Stmt {
                            kind: StmtKind::While {
                                cond: while_cond,
                                invariants,
                                decreases,
                                body: loop_body,
                            },
                            span,
                        };
                        let peeled_body = if contains_direct_break_in_expr(&body)
                            || contains_let_match_break(&body)
                        {
                            let peel_var = format!("__for_peel_{}", idx);
                            let peel_ref = Expr {
                                kind: ExprKind::Var(peel_var.clone()),
                                span,
                            };
                            let mut wbody = Vec::with_capacity(1 + body.len());
                            wbody.push(Stmt {
                                kind: StmtKind::Assign {
                                    name: peel_var.clone(),
                                    value: Expr {
                                        kind: ExprKind::Int(0),
                                        span,
                                    },
                                },
                                span,
                            });
                            wbody.extend(body.clone());
                            let mut peel_while_invs = vec![
                                Expr {
                                    kind: ExprKind::BinOp(
                                        BinOp::Ge,
                                        Box::new(peel_ref.clone()),
                                        Box::new(Expr {
                                            kind: ExprKind::Int(0),
                                            span,
                                        }),
                                    ),
                                    span,
                                },
                                Expr {
                                    kind: ExprKind::BinOp(
                                        BinOp::Le,
                                        Box::new(peel_ref.clone()),
                                        Box::new(Expr {
                                            kind: ExprKind::Int(1),
                                            span,
                                        }),
                                    ),
                                    span,
                                },
                            ];
                            let peel_is_zero = Expr {
                                kind: ExprKind::BinOp(
                                    BinOp::Eq,
                                    Box::new(peel_ref.clone()),
                                    Box::new(Expr {
                                        kind: ExprKind::Int(0),
                                        span,
                                    }),
                                ),
                                span,
                            };
                            for inv in peel_invs {
                                let mut conjuncts = Vec::new();
                                split_and_conjuncts(inv, &mut conjuncts);
                                for c in conjuncts {
                                    if expr_mentions_ident(&c, &var_name) {
                                        let c_span = c.span;
                                        peel_while_invs.push(Expr {
                                            kind: ExprKind::BinOp(
                                                BinOp::Or,
                                                Box::new(peel_is_zero.clone()),
                                                Box::new(c),
                                            ),
                                            span: c_span,
                                        });
                                    } else {
                                        peel_while_invs.push(c);
                                    }
                                }
                            }
                            vec![
                                Stmt {
                                    kind: StmtKind::Let {
                                        name: peel_var,
                                        ownership: Ownership::Copy,
                                        ty: Type::I64,
                                        refinement: None,
                                        value: Expr {
                                            kind: ExprKind::Int(1),
                                            span,
                                        },
                                    },
                                    span,
                                },
                                Stmt {
                                    kind: StmtKind::While {
                                        cond: Expr {
                                            kind: ExprKind::BinOp(
                                                BinOp::Gt,
                                                Box::new(peel_ref.clone()),
                                                Box::new(Expr {
                                                    kind: ExprKind::Int(0),
                                                    span,
                                                }),
                                            ),
                                            span,
                                        },
                                        invariants: peel_while_invs,
                                        decreases: Some(peel_ref),
                                        body: wbody,
                                    },
                                    span,
                                },
                            ]
                        } else {
                            rewrite_peeled_break(&body, &broke_var)
                        };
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
                reject_reserved_ident(&name, span)?;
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
        let top = self.depth == 0;
        let mut left = self.parse_binop_prec(1)?;
        if self.allow_implies {
            if self.peek().kind == TokenKind::FatArrow {
                let span = self.advance().span;
                self.enter_depth(span)?;
                let right = self.parse_expr();
                self.leave_depth();
                let right = right?;
                let not_left = Expr {
                    kind: ExprKind::UnOp(UnOp::Not, Box::new(left)),
                    span,
                };
                left = Expr {
                    kind: ExprKind::BinOp(BinOp::Or, Box::new(not_left), Box::new(right)),
                    span,
                };
            } else if self.peek().kind == TokenKind::Iff {
                let span = self.advance().span;
                let right = self.parse_binop_prec(1)?;
                left = Expr {
                    kind: ExprKind::BinOp(BinOp::Eq, Box::new(left), Box::new(right)),
                    span,
                };
            }
        }
        if top {
            check_non_binop_height(&left, MAX_PARSE_DEPTH)?;
        }
        Ok(left)
    }

    fn peek_binop(&self) -> Option<(BinOp, u8)> {
        match self.peek().kind {
            TokenKind::OrOr => Some((BinOp::Or, 1)),
            TokenKind::AndAnd => Some((BinOp::And, 2)),
            TokenKind::Pipe => Some((BinOp::BitOr, 3)),
            TokenKind::Caret => Some((BinOp::BitXor, 4)),
            TokenKind::Amp => Some((BinOp::BitAnd, 5)),
            TokenKind::EqEq => Some((BinOp::Eq, 6)),
            TokenKind::Ne => Some((BinOp::Ne, 6)),
            TokenKind::Lt => Some((BinOp::Lt, 6)),
            TokenKind::Le => Some((BinOp::Le, 6)),
            TokenKind::Gt => Some((BinOp::Gt, 6)),
            TokenKind::Ge => Some((BinOp::Ge, 6)),
            TokenKind::Shl => Some((BinOp::Shl, 7)),
            TokenKind::Shr => Some((BinOp::Shr, 7)),
            TokenKind::Plus => Some((BinOp::Add, 8)),
            TokenKind::Minus => Some((BinOp::Sub, 8)),
            TokenKind::Star => Some((BinOp::Mul, 9)),
            TokenKind::Slash => Some((BinOp::Div, 9)),
            TokenKind::Percent => Some((BinOp::Mod, 9)),
            _ => None,
        }
    }

    fn parse_binop_prec(&mut self, min_prec: u8) -> Result<Expr, String> {
        let mut left = self.parse_cast()?;
        let mut count = 0usize;
        while let Some((op, prec)) = self.peek_binop() {
            if prec < min_prec {
                break;
            }
            let span = self.advance().span;
            count += 1;
            if count > 2048 {
                return Err(format!(
                    "line {}:{}: binary expression chain exceeds maximum length (2048)",
                    span.line, span.col
                ));
            }
            let right = self.parse_binop_prec(prec + 1)?;
            left = Expr {
                kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                span,
            };
        }
        Ok(left)
    }

    fn parse_cast(&mut self) -> Result<Expr, String> {
        let mut expr = self.parse_unary()?;
        let mut count = 0usize;
        while self.peek_contextual("as")
            && matches!(
                self.peek_next().map(|t| &t.kind),
                Some(TokenKind::Ident(_) | TokenKind::I64 | TokenKind::Bool)
            )
        {
            let span = self.advance().span;
            count += 1;
            if self.depth + count > MAX_PARSE_DEPTH {
                return Err(format!(
                    "line {}:{}: cast chain depth exceeds maximum limit ({})",
                    span.line, span.col, MAX_PARSE_DEPTH
                ));
            }
            let (ty, refinement) = self.parse_type_with_refinement()?;
            if refinement.is_some() || !(ty.is_numeric() || matches!(ty, Type::TypeParam(_))) {
                return Err(format!(
                    "line {}:{}: cast target must be an unrefined numeric type, found '{}'",
                    span.line,
                    span.col,
                    ty.display()
                ));
            }
            expr = Expr {
                kind: ExprKind::Cast(Box::new(expr), ty),
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        let mut ops: Vec<(UnOp, Span)> = Vec::new();
        loop {
            match self.peek().kind {
                TokenKind::Minus => {
                    let span = self.advance().span;
                    if self.peek().kind == TokenKind::IntMinMag {
                        self.advance();
                        let mut expr = Expr {
                            kind: ExprKind::Int(i64::MIN),
                            span,
                        };
                        for (op, op_span) in ops.into_iter().rev() {
                            expr = Expr {
                                kind: ExprKind::UnOp(op, Box::new(expr)),
                                span: op_span,
                            };
                        }
                        return Ok(expr);
                    }
                    if self.depth + ops.len() >= MAX_PARSE_DEPTH {
                        return Err(format!(
                            "line {}:{}: unary operator nesting depth exceeds maximum limit ({})",
                            span.line, span.col, MAX_PARSE_DEPTH
                        ));
                    }
                    ops.push((UnOp::Neg, span));
                }
                TokenKind::Bang => {
                    let span = self.advance().span;
                    if self.depth + ops.len() >= MAX_PARSE_DEPTH {
                        return Err(format!(
                            "line {}:{}: unary operator nesting depth exceeds maximum limit ({})",
                            span.line, span.col, MAX_PARSE_DEPTH
                        ));
                    }
                    ops.push((UnOp::Not, span));
                }
                _ => break,
            }
        }
        let added = ops.len();
        self.depth += added;
        let res = self.parse_postfix();
        self.depth -= added;
        let mut expr = res?;
        for (op, op_span) in ops.into_iter().rev() {
            expr = Expr {
                kind: ExprKind::UnOp(op, Box::new(expr)),
                span: op_span,
            };
        }
        Ok(expr)
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let mut expr = self.parse_primary()?;
        let mut count = 0usize;
        loop {
            if self.peek().kind == TokenKind::LBracket {
                let span = self.advance().span;
                count += 1;
                if self.depth + count > MAX_PARSE_DEPTH {
                    return Err(format!(
                        "line {}:{}: postfix expression depth exceeds maximum limit ({})",
                        span.line, span.col, MAX_PARSE_DEPTH
                    ));
                }
                self.enter_depth(span)?;
                let idx_res = self.parse_expr_allow_struct();
                self.leave_depth();
                let idx = idx_res?;
                self.expect(TokenKind::RBracket)?;
                expr = Expr {
                    kind: ExprKind::Index(Box::new(expr), Box::new(idx)),
                    span,
                };
            } else if self.peek().kind == TokenKind::Dot {
                let span = self.advance().span;
                count += 1;
                if self.depth + count > MAX_PARSE_DEPTH {
                    return Err(format!(
                        "line {}:{}: postfix expression depth exceeds maximum limit ({})",
                        span.line, span.col, MAX_PARSE_DEPTH
                    ));
                }
                let (field, _) = self.expect_member_ident()?;
                let mut type_args = Vec::new();
                if self.peek().kind == TokenKind::ColonColon
                    && self.peek_next().map(|t| &t.kind) == Some(&TokenKind::Lt)
                {
                    self.advance();
                    type_args = self.parse_type_args()?;
                }
                if self.peek().kind == TokenKind::LParen {
                    self.enter_depth(span)?;
                    let args_res = self.parse_call_args();
                    self.leave_depth();
                    let args = args_res?;
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: field,
                            args,
                            type_args,
                        },
                        span,
                    };
                } else {
                    expr = Expr {
                        kind: ExprKind::FieldAccess(Box::new(expr), field),
                        span,
                    };
                }
            } else if self.peek().kind == TokenKind::Question {
                let span = self.advance().span;
                count += 1;
                if self.depth + count > MAX_PARSE_DEPTH {
                    return Err(format!(
                        "line {}:{}: postfix expression depth exceeds maximum limit ({})",
                        span.line, span.col, MAX_PARSE_DEPTH
                    ));
                }
                expr = Expr {
                    kind: ExprKind::Try(Box::new(expr)),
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
        let start_span = self.peek().span;
        self.enter_depth(start_span)?;
        let res = self.parse_primary_inner();
        self.leave_depth();
        res
    }

    fn parse_primary_inner(&mut self) -> Result<Expr, String> {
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
            TokenKind::Float(bits) => Ok(Expr {
                kind: ExprKind::Float(bits),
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
            TokenKind::Dot => self.parse_contextual_variant(tok.span),
            TokenKind::If => self.parse_if_expr(tok.span),
            TokenKind::Match => self.parse_match_expr(tok.span),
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
                reject_reserved_ident(&name, tok.span)?;
                // Qualified path: `crate_name::func(args)`, `crate_name::MyStruct { ... }`,
                // `EnumName::Variant`, `EnumName::Variant(payload)`, or `dep::EnumName::Variant(payload)`
                let mut segments = vec![if name == "Self" {
                    if let Some(ref self_ty) = self.self_ty {
                        match self_ty {
                            Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
                                n.clone()
                            }
                            _ => name,
                        }
                    } else {
                        name
                    }
                } else {
                    name
                }];
                let mut type_args = Vec::new();
                let mut generic_at = 0;
                loop {
                    if self.peek().kind == TokenKind::ColonColon {
                        self.advance();
                        if type_args.is_empty() && self.peek().kind == TokenKind::Lt {
                            type_args = self.parse_type_args()?;
                            generic_at = segments.len();
                        } else {
                            let (seg, sspan) = self.expect_member_ident()?;
                            reject_reserved_ident(&seg, sspan)?;
                            segments.push(seg);
                        }
                    } else if type_args.is_empty()
                        && self.peek().kind == TokenKind::Lt
                        && self.generic_args_ahead(&segments)
                    {
                        type_args = self.parse_type_args()?;
                        generic_at = segments.len();
                    } else {
                        break;
                    }
                }
                if !type_args.is_empty() {
                    return self.finish_generic_path(segments, type_args, generic_at, tok.span);
                }
                if segments.len() > 1 {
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
                                        type_args,
                                    },
                                    span: tok.span,
                                });
                            }
                        }
                        return Ok(Expr {
                            kind: ExprKind::Call {
                                callee: full_path,
                                args,
                                type_args,
                            },
                            span: tok.span,
                        });
                    }
                    if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
                        return self.parse_struct_lit(full_path, type_args, tok.span);
                    }
                    let variant = segments.pop().unwrap();
                    let enum_name = segments.join("::");
                    return Ok(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name,
                            variant,
                            payload: None,
                            type_args,
                        },
                        span: tok.span,
                    });
                }
                let name = segments.remove(0);
                // Struct literal `StructName { field: expr, ... }`
                if self.allow_struct_lit
                    && self.struct_names.contains(&name)
                    && self.peek().kind == TokenKind::LBrace
                {
                    return self.parse_struct_lit(name, type_args, tok.span);
                }
                // Qualified intrinsic call `io.println(...)`, `os.syscall6(...)`, `mem.load_u8(...)`, etc.
                if self.peek().kind == TokenKind::Dot
                    && (is_builtin_ns(&name) || self.intrinsic_call_ahead(&name))
                {
                    let mut full = name;
                    while self.peek().kind == TokenKind::Dot {
                        self.advance();
                        let (sub, _) = self.expect_ident()?;
                        full.push('.');
                        full.push_str(&sub);
                    }
                    if self.peek().kind == TokenKind::ColonColon {
                        let sep = self.advance();
                        if !full.starts_with("mem.") || self.peek().kind != TokenKind::Lt {
                            return Err(format!(
                                "line {}:{}: unexpected `::` after '{}' (type arguments are only accepted on `mem.*` intrinsics)",
                                sep.span.line, sep.span.col, full
                            ));
                        }
                        type_args = self.parse_type_args()?;
                        if self.peek().kind != TokenKind::LParen {
                            return Err(format!(
                                "line {}:{}: type arguments on '{}' must be followed by `(`",
                                sep.span.line, sep.span.col, full
                            ));
                        }
                    }
                    if self.peek().kind == TokenKind::LParen {
                        let args = self.parse_call_args()?;
                        return Ok(Expr {
                            kind: ExprKind::Call {
                                callee: full,
                                args,
                                type_args,
                            },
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
                        kind: ExprKind::Call {
                            callee: name,
                            args,
                            type_args,
                        },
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

    #[inline(never)]
    fn parse_contextual_variant(&mut self, span: Span) -> Result<Expr, String> {
        let (variant, _) = self.expect_ident()?;
        let payload = if self.peek().kind == TokenKind::LParen {
            let mut args = self.parse_call_args()?;
            if args.len() != 1 {
                return Err(format!(
                    "line {}:{}: contextual enum variant `.{}` takes exactly one payload",
                    span.line, span.col, variant
                ));
            }
            args.pop().map(Box::new)
        } else {
            None
        };
        Ok(Expr {
            kind: ExprKind::EnumVariant {
                enum_name: String::new(),
                variant,
                payload,
                type_args: Vec::new(),
            },
            span,
        })
    }

    #[inline(never)]
    fn parse_if_expr(&mut self, span: Span) -> Result<Expr, String> {
        let cond = self.parse_expr_no_struct()?;
        let mut then_body = self.parse_block()?;
        promote_tail_value_stmt(&mut then_body);
        self.expect(TokenKind::Else)?;
        let else_body = if self.peek().kind == TokenKind::If {
            let nested = self.parse_primary()?;
            let nspan = nested.span;
            vec![Stmt {
                kind: StmtKind::Expr(nested),
                span: nspan,
            }]
        } else {
            let mut b = self.parse_block()?;
            promote_tail_value_stmt(&mut b);
            b
        };
        Ok(Expr {
            kind: ExprKind::IfExpr {
                cond: Box::new(cond),
                then_body,
                else_body,
            },
            span,
        })
    }

    #[inline(never)]
    fn parse_match_expr(&mut self, span: Span) -> Result<Expr, String> {
        self.pos -= 1;
        let (scrutinee, arms, _) = self.parse_match_expr_arms(|e| {
            let e_span = e.span;
            Stmt {
                kind: StmtKind::Expr(e),
                span: e_span,
            }
        })?;
        Ok(Expr {
            kind: ExprKind::MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span,
        })
    }

    fn intrinsic_call_ahead(&self, name: &str) -> bool {
        matches!(name, "thread" | "atomic" | "rt")
            && matches!(self.kind_at(self.pos + 1), Some(TokenKind::Ident(_)))
            && self.kind_at(self.pos + 2) == Some(&TokenKind::LParen)
    }

    fn finish_generic_path(
        &mut self,
        mut segments: Vec<String>,
        type_args: Vec<Type>,
        generic_at: usize,
        span: Span,
    ) -> Result<Expr, String> {
        let error = |what: &str| format!("line {}:{}: {}", span.line, span.col, what);
        if segments.len() > generic_at {
            if segments.len() != generic_at + 1 {
                return Err(error("expected one variant name after generic arguments"));
            }
            let last_seg = segments.last().unwrap().clone();
            if !starts_with_ascii_upper(&last_seg) && self.peek().kind == TokenKind::LParen {
                let args = self.parse_call_args()?;
                return Ok(Expr {
                    kind: ExprKind::Call {
                        callee: segments.join("::"),
                        args,
                        type_args,
                    },
                    span,
                });
            }
            let variant = segments.pop().unwrap();
            let payload = if self.peek().kind == TokenKind::LParen {
                let mut args = self.parse_call_args()?;
                if args.len() != 1 {
                    return Err(error("enum variant takes exactly one payload"));
                }
                args.pop().map(Box::new)
            } else {
                None
            };
            return Ok(Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: segments.join("::"),
                    variant,
                    payload,
                    type_args,
                },
                span,
            });
        }
        let path = segments.join("::");
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: path,
                    args,
                    type_args,
                },
                span,
            });
        }
        if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
            return self.parse_struct_lit(path, type_args, span);
        }
        Err(error(
            "generic arguments must be followed by `(`, `{` or `::`",
        ))
    }

    fn parse_struct_lit(
        &mut self,
        name: String,
        type_args: Vec<Type>,
        span: Span,
    ) -> Result<Expr, String> {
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
            kind: ExprKind::StructLit {
                name,
                fields,
                type_args,
            },
            span,
        })
    }
}

fn block_always_diverges(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty() => {
                if block_always_diverges(then_body) && block_always_diverges(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } if !arms.is_empty() => {
                if arms.iter().all(|a| block_always_diverges(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn block_produces_value_or_diverges(stmts: &[Stmt]) -> bool {
    if block_always_diverges(stmts) {
        return true;
    }
    matches!(stmts.last().map(|s| &s.kind), Some(StmtKind::Expr(_)))
}

fn promote_tail_value_stmt(stmts: &mut [Stmt]) {
    let Some(last) = stmts.last_mut() else {
        return;
    };
    let span = last.span;
    match &mut last.kind {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } if !else_body.is_empty() => {
            promote_tail_value_stmt(then_body);
            promote_tail_value_stmt(else_body);
            let has_val = |b: &[Stmt]| matches!(b.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if block_produces_value_or_diverges(then_body)
                && block_produces_value_or_diverges(else_body)
                && (has_val(then_body) || has_val(else_body))
            {
                let c = cond.clone();
                let t = std::mem::take(then_body);
                let e = std::mem::take(else_body);
                last.kind = StmtKind::Expr(Expr {
                    kind: ExprKind::IfExpr {
                        cond: Box::new(c),
                        then_body: t,
                        else_body: e,
                    },
                    span,
                });
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            for a in arms.iter_mut() {
                promote_tail_value_stmt(&mut a.body);
            }
            let has_val = |b: &[Stmt]| matches!(b.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if !arms.is_empty()
                && arms.iter().all(|a| block_produces_value_or_diverges(&a.body))
                && arms.iter().any(|a| has_val(&a.body))
            {
                let s = scrutinee.clone();
                let a = std::mem::take(arms);
                last.kind = StmtKind::Expr(Expr {
                    kind: ExprKind::MatchExpr {
                        scrutinee: Box::new(s),
                        arms: a,
                    },
                    span,
                });
            }
        }
        _ => {}
    }
}

fn contains_let_match_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::LetMatch { arms, .. } => {
                if arms.iter().any(|a| contains_direct_break(&a.body)) {
                    return true;
                }
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                if contains_let_match_break(then_body) || contains_let_match_break(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. } => {
                if arms.iter().any(|a| contains_let_match_break(&a.body)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn contains_direct_break_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            contains_direct_break_expr(cond)
                || contains_direct_break(then_body)
                || contains_direct_break(else_body)
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            contains_direct_break_expr(scrutinee)
                || arms.iter().any(|a| contains_direct_break(&a.body))
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            contains_direct_break_expr(l) || contains_direct_break_expr(r)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => contains_direct_break_expr(x),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            args.iter().any(contains_direct_break_expr)
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            contains_direct_break_expr(receiver) || args.iter().any(contains_direct_break_expr)
        }
        ExprKind::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| contains_direct_break_expr(v))
        }
        ExprKind::EnumVariant { payload, .. } => {
            payload.as_deref().is_some_and(contains_direct_break_expr)
        }
        _ => false,
    }
}

fn contains_direct_break_in_expr(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                if contains_direct_break_expr(value) {
                    return true;
                }
            }
            StmtKind::IndexAssign { index, value, .. } => {
                if contains_direct_break_expr(index) || contains_direct_break_expr(value) {
                    return true;
                }
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if contains_direct_break_expr(cond)
                    || contains_direct_break_in_expr(then_body)
                    || contains_direct_break_in_expr(else_body)
                {
                    return true;
                }
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                if contains_direct_break_expr(scrutinee)
                    || arms.iter().any(|a| contains_direct_break_in_expr(&a.body))
                {
                    return true;
                }
            }
            StmtKind::While { .. }
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
    false
}

fn contains_direct_break(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Break => return true,
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                if contains_direct_break_expr(cond)
                    || contains_direct_break(then_body)
                    || contains_direct_break(else_body)
                {
                    return true;
                }
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                if contains_direct_break_expr(scrutinee)
                    || arms.iter().any(|a| contains_direct_break(&a.body))
                {
                    return true;
                }
            }
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => {
                if contains_direct_break_expr(value) {
                    return true;
                }
            }
            StmtKind::IndexAssign { index, value, .. } => {
                if contains_direct_break_expr(index) || contains_direct_break_expr(value) {
                    return true;
                }
            }
            StmtKind::While { .. } => {}
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
    false
}

fn rewrite_loop_break_expr(e: &Expr, broke_var: &str) -> Expr {
    let kind = match &e.kind {
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => ExprKind::IfExpr {
            cond: Box::new(rewrite_loop_break_expr(cond, broke_var)),
            then_body: rewrite_loop_break(then_body, broke_var),
            else_body: rewrite_loop_break(else_body, broke_var),
        },
        ExprKind::MatchExpr { scrutinee, arms } => ExprKind::MatchExpr {
            scrutinee: Box::new(rewrite_loop_break_expr(scrutinee, broke_var)),
            arms: arms
                .iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern.clone(),
                    binding: arm.binding.clone(),
                    body: rewrite_loop_break(&arm.body, broke_var),
                })
                .collect(),
        },
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
            *op,
            Box::new(rewrite_loop_break_expr(l, broke_var)),
            Box::new(rewrite_loop_break_expr(r, broke_var)),
        ),
        ExprKind::UnOp(op, x) => {
            ExprKind::UnOp(*op, Box::new(rewrite_loop_break_expr(x, broke_var)))
        }
        ExprKind::Cast(x, ty) => {
            ExprKind::Cast(Box::new(rewrite_loop_break_expr(x, broke_var)), ty.clone())
        }
        ExprKind::Index(l, r) => ExprKind::Index(
            Box::new(rewrite_loop_break_expr(l, broke_var)),
            Box::new(rewrite_loop_break_expr(r, broke_var)),
        ),
        ExprKind::FieldAccess(x, f) => {
            ExprKind::FieldAccess(Box::new(rewrite_loop_break_expr(x, broke_var)), f.clone())
        }
        ExprKind::Try(x) => ExprKind::Try(Box::new(rewrite_loop_break_expr(x, broke_var))),
        ExprKind::ArrayLit(es) => {
            ExprKind::ArrayLit(es.iter().map(|x| rewrite_loop_break_expr(x, broke_var)).collect())
        }
        ExprKind::ArrayRepeat(x, n) => {
            ExprKind::ArrayRepeat(Box::new(rewrite_loop_break_expr(x, broke_var)), *n)
        }
        ExprKind::ArrayRepeatConst(x, c) => ExprKind::ArrayRepeatConst(
            Box::new(rewrite_loop_break_expr(x, broke_var)),
            c.clone(),
        ),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|x| rewrite_loop_break_expr(x, broke_var))
                .collect(),
            type_args: type_args.clone(),
        },
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => ExprKind::MethodCall {
            receiver: Box::new(rewrite_loop_break_expr(receiver, broke_var)),
            method: method.clone(),
            args: args
                .iter()
                .map(|x| rewrite_loop_break_expr(x, broke_var))
                .collect(),
            type_args: type_args.clone(),
        },
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => ExprKind::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rewrite_loop_break_expr(v, broke_var)))
                .collect(),
            type_args: type_args.clone(),
        },
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => ExprKind::EnumVariant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            payload: payload
                .as_ref()
                .map(|p| Box::new(rewrite_loop_break_expr(p, broke_var))),
            type_args: type_args.clone(),
        },
        other => other.clone(),
    };
    Expr { kind, span: e.span }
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
                        cond: rewrite_loop_break_expr(cond, broke_var),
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
                        scrutinee: rewrite_loop_break_expr(scrutinee, broke_var),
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
                        scrutinee: rewrite_loop_break_expr(scrutinee, broke_var),
                        arms: new_arms,
                    },
                    span: s.span,
                });
            }
            StmtKind::Let {
                name,
                ownership,
                ty,
                refinement,
                value,
            } => {
                out.push(Stmt {
                    kind: StmtKind::Let {
                        name: name.clone(),
                        ownership: *ownership,
                        ty: ty.clone(),
                        refinement: refinement.clone(),
                        value: rewrite_loop_break_expr(value, broke_var),
                    },
                    span: s.span,
                });
            }
            StmtKind::Assign { name, value } => {
                out.push(Stmt {
                    kind: StmtKind::Assign {
                        name: name.clone(),
                        value: rewrite_loop_break_expr(value, broke_var),
                    },
                    span: s.span,
                });
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                out.push(Stmt {
                    kind: StmtKind::FieldAssign {
                        target: target.clone(),
                        fields: fields.clone(),
                        value: rewrite_loop_break_expr(value, broke_var),
                    },
                    span: s.span,
                });
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
            } => {
                out.push(Stmt {
                    kind: StmtKind::IndexAssign {
                        array: array.clone(),
                        index: rewrite_loop_break_expr(index, broke_var),
                        value: rewrite_loop_break_expr(value, broke_var),
                    },
                    span: s.span,
                });
            }
            StmtKind::Return(value) => {
                out.push(Stmt {
                    kind: StmtKind::Return(rewrite_loop_break_expr(value, broke_var)),
                    span: s.span,
                });
            }
            StmtKind::Expr(value) => {
                out.push(Stmt {
                    kind: StmtKind::Expr(rewrite_loop_break_expr(value, broke_var)),
                    span: s.span,
                });
            }
            StmtKind::While { .. } => out.push(s.clone()),
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => out.push(s.clone()),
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

fn scan_generic_decls(tokens: &[Token]) -> (HashSet<String>, HashSet<String>) {
    let mut types = HashSet::new();
    let mut fns = HashSet::new();
    for w in tokens.windows(3) {
        if let (TokenKind::Ident(name), TokenKind::Lt) = (&w[1].kind, &w[2].kind) {
            match w[0].kind {
                TokenKind::Struct | TokenKind::Enum => types.insert(name.clone()),
                TokenKind::Fn => fns.insert(name.clone()),
                _ => false,
            };
        }
    }
    (types, fns)
}

fn has_named_array(ty: &Type) -> bool {
    match ty {
        Type::NamedArray(..) => true,
        Type::Array(e, _) | Type::Slice(e) => has_named_array(e),
        Type::Generic { args, .. } => args.iter().any(has_named_array),
        _ => false,
    }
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

fn mangle_ty_arg(ty: &Type) -> String {
    match ty {
        Type::Struct(n) | Type::Enum(n) => n.replace("::", "__"),
        Type::Generic { name, args } => {
            let parts: Vec<String> = args
                .iter()
                .map(|a| {
                    let s = mangle_ty_arg(a);
                    format!("{}t{}", s.len(), s)
                })
                .collect();
            format!("{}__g_{}", name.replace("::", "__"), parts.join("_"))
        }
        Type::Slice(e) => {
            let s = mangle_ty_arg(e);
            format!("Slice__{}t{}", s.len(), s)
        }
        Type::Array(e, n) => {
            let s = mangle_ty_arg(e);
            format!("Arr{}__{}t{}", n, s.len(), s)
        }
        Type::NamedArray(e, n) => {
            let s = mangle_ty_arg(e);
            format!("Arr{}__{}t{}", n.replace("::", "__"), s.len(), s)
        }
        Type::Resource { name, state } => format!("{}_{}", name.replace("::", "__"), state),
        Type::TypeParam(p) => p.clone(),
        other => other.display(),
    }
}

fn reject_reserved_ident(name: &str, span: Span) -> Result<(), String> {
    if name.starts_with("__iface")
        || name.starts_with("__for_lo_")
        || name.starts_with("__for_hi_")
        || name.starts_with("__for_broke_")
        || name.starts_with("__for_peel_")
        || name.contains("__i_")
        || name.contains("__m_")
        || name.contains("__a_")
        || name.contains("__g_")
    {
        return Err(format!(
            "line {}:{}: identifier '{}' uses reserved compiler mangling marker (`__iface`/`__i_`/`__m_`/`__a_`/`__g_`)",
            span.line, span.col, name
        ));
    }
    Ok(())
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

fn subst_local_consts_in_expr(expr: &mut Expr, consts: &BTreeMap<String, ExprKind>) {
    if consts.is_empty() {
        return;
    }
    let mut stack: Vec<&mut Expr> = vec![expr];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Var(n) = &cur.kind {
            if n != "v" {
                if let Some(val) = consts.get(n) {
                    cur.kind = val.clone();
                    continue;
                }
            }
        }
        match &mut cur.kind {
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                stack.push(r.as_mut());
                stack.push(l.as_mut());
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => stack.push(x.as_mut()),
            ExprKind::Call { args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push(receiver.as_mut());
                for a in args {
                    stack.push(a);
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push(v);
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => stack.push(p.as_mut()),
            _ => {}
        }
    }
}

fn split_and_conjuncts(e: Expr, out: &mut Vec<Expr>) {
    match e.kind {
        ExprKind::BinOp(BinOp::And, l, r) => {
            split_and_conjuncts(*l, out);
            split_and_conjuncts(*r, out);
        }
        _ => out.push(e),
    }
}

fn expr_mentions_ident(e: &Expr, name: &str) -> bool {
    let mut stack: Vec<&Expr> = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(v) if v == name => return true,
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                stack.push(r);
                stack.push(l);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => stack.push(x),
            ExprKind::Call { args, .. } => stack.extend(args.iter()),
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push(receiver);
                stack.extend(args.iter());
            }
            ExprKind::ArrayLit(xs) => stack.extend(xs.iter()),
            ExprKind::StructLit { fields, .. } => stack.extend(fields.iter().map(|(_, v)| v)),
            ExprKind::EnumVariant { payload: Some(p), .. } => stack.push(p),
            _ => {}
        }
    }
    false
}

fn check_non_binop_height(e: &Expr, limit: usize) -> Result<(), String> {
    let mut stack: Vec<(&Expr, usize)> = vec![(e, 0)];
    while let Some((cur, d)) = stack.pop() {
        if d > limit {
            return Err(format!(
                "line {}:{}: expression nesting depth exceeds maximum limit ({})",
                cur.span.line, cur.span.col, limit
            ));
        }
        match &cur.kind {
            ExprKind::BinOp(_, l, r) => {
                stack.push((r, d + 1));
                stack.push((l, d));
            }
            ExprKind::Cast(x, _)
            | ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => stack.push((x, d + 1)),
            ExprKind::Index(l, r) => {
                stack.push((r, d + 1));
                stack.push((l, d + 1));
            }
            ExprKind::Call { args, .. } => {
                for a in args {
                    stack.push((a, d + 1));
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push((receiver, d + 1));
                for a in args {
                    stack.push((a, d + 1));
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    stack.push((x, d + 1));
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push((v, d + 1));
                }
            }
            ExprKind::EnumVariant { payload: Some(p), .. } => stack.push((p, d + 1)),
            _ => {}
        }
    }
    Ok(())
}
