use super::*;

enum OpenType {
    List { lt: usize, count: usize },
    Array,
    Tuple,
    Inputs,
    Output,
}

impl Parser {
    fn scan_type_head(&self, mut i: usize) -> usize {
        i += 1;
        for sep in [TokenKind::ColonColon, TokenKind::At] {
            if self.kind_at(i) == Some(&sep)
                && matches!(self.kind_at(i + 1), Some(TokenKind::Ident(_)))
            {
                i += 2;
            }
        }
        i
    }

    fn scan_array_tail(&self, mut i: usize) -> Option<usize> {
        if self.kind_at(i) != Some(&TokenKind::Semi)
            || !matches!(
                self.kind_at(i + 1),
                Some(TokenKind::Int(_) | TokenKind::Ident(_))
            )
        {
            return None;
        }
        i += 2;
        while self.kind_at(i) == Some(&TokenKind::ColonColon) {
            i += 2;
        }
        (self.kind_at(i) == Some(&TokenKind::RBracket)).then_some(i + 1)
    }

    fn scan_type_list(&self, lt: usize, open: &mut Vec<OpenType>) -> Option<(usize, usize, bool)> {
        let mut keyword = false;
        let mut i = lt + 1;
        open.push(OpenType::List { lt, count: 1 });
        loop {
            if matches!(open.last(), Some(OpenType::Inputs))
                && (matches!(self.kind_at(i), Some(TokenKind::Own | TokenKind::View))
                    || matches!(self.kind_at(i), Some(TokenKind::Ident(n)) if n == "inout" && !matches!(self.kind_at(i + 1), Some(TokenKind::Comma | TokenKind::RParen))))
            {
                i += 1;
            }
            match self.kind_at(i)? {
                TokenKind::Fn if self.kind_at(i + 1) == Some(&TokenKind::LParen) => {
                    keyword = true;
                    i += 2;
                    if self.kind_at(i) == Some(&TokenKind::RParen) {
                        if self.kind_at(i + 1) != Some(&TokenKind::Arrow) {
                            return None;
                        }
                        open.push(OpenType::Output);
                        i += 2;
                    } else {
                        open.push(OpenType::Inputs);
                    }
                    continue;
                }
                TokenKind::LBracket => {
                    open.push(OpenType::Array);
                    i += 1;
                    continue;
                }
                TokenKind::I64 | TokenKind::Bool => {
                    keyword = true;
                    i += 1;
                }
                TokenKind::LParen if self.kind_at(i + 1) == Some(&TokenKind::RParen) => i += 2,
                TokenKind::LParen => {
                    open.push(OpenType::Tuple);
                    i += 1;
                    continue;
                }
                TokenKind::Ident(_) => {
                    i = self.scan_type_head(i);
                    if self.kind_at(i) == Some(&TokenKind::Lt) {
                        open.push(OpenType::List { lt: i, count: 1 });
                        i += 1;
                        continue;
                    }
                }
                _ => return None,
            }
            loop {
                if matches!(open.last(), Some(OpenType::Output)) {
                    open.pop();
                    if self.kind_at(i) == Some(&TokenKind::Eff) {
                        if self.kind_at(i + 1) != Some(&TokenKind::LBrace) {
                            return None;
                        }
                        i += 2;
                        while matches!(
                            self.kind_at(i),
                            Some(TokenKind::Ident(_) | TokenKind::Dot | TokenKind::Comma)
                        ) {
                            i += 1;
                        }
                        if self.kind_at(i) != Some(&TokenKind::RBrace) {
                            return None;
                        }
                        i += 1;
                    }
                    continue;
                }
                if matches!(open.last(), Some(OpenType::Tuple | OpenType::Inputs)) {
                    if self.kind_at(i) == Some(&TokenKind::Comma) {
                        i += 1;
                        if self.kind_at(i) != Some(&TokenKind::RParen) {
                            break;
                        }
                    }
                    if self.kind_at(i) != Some(&TokenKind::RParen) {
                        return None;
                    }
                    i += 1;
                    if matches!(open.pop(), Some(OpenType::Inputs)) {
                        if self.kind_at(i) != Some(&TokenKind::Arrow) {
                            return None;
                        }
                        i += 1;
                        open.push(OpenType::Output);
                        break;
                    }
                    continue;
                }
                let Some(OpenType::List { count, .. }) = open.last_mut() else {
                    i = self.scan_array_tail(i)?;
                    open.pop();
                    continue;
                };
                let closes = match self.kind_at(i)? {
                    TokenKind::Comma => {
                        *count += 1;
                        i += 1;
                        break;
                    }
                    TokenKind::Gt => 1,
                    TokenKind::Shr => 2,
                    _ => return None,
                };
                i += 1;
                for left in (0..closes).rev() {
                    while matches!(open.last(), Some(OpenType::Output)) {
                        open.pop();
                    }
                    let Some(OpenType::List { count, .. }) =
                        open.pop_if(|o| matches!(o, OpenType::List { .. }))
                    else {
                        return None;
                    };
                    if open.is_empty() {
                        return (left == 0).then_some((i, count, keyword));
                    }
                }
            }
        }
    }

    pub(super) fn generic_args_end(&mut self, lt: usize) -> Option<(usize, usize, bool)> {
        let position = |t: &Token| (t.span.line, t.span.col);
        if self.not_type_lists.contains(&position(&self.tokens[lt])) {
            return None;
        }
        let mut open = Vec::new();
        let found = self.scan_type_list(lt, &mut open);
        if found.is_none() {
            for unclosed in open {
                if let OpenType::List { lt, .. } = unclosed {
                    self.not_type_lists.insert(position(&self.tokens[lt]));
                }
            }
        }
        found
    }

    pub(super) fn generic_args_ahead(&mut self, path: &[String]) -> bool {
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
                    || self.generic_fns.contains(last)
                    || (self.opaque_names && starts_with_ascii_upper(last));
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

    pub(super) fn peek_proof_collection(&self) -> bool {
        (self.peek_contextual("Seq") || self.peek_contextual("Map"))
            && self.peek_next().is_some_and(|t| t.kind == TokenKind::Lt)
    }

    pub(super) fn parse_proof_type(&mut self, ctx: &str) -> Result<Type, String> {
        if self.peek_proof_collection() {
            let (name, span) = self.expect_ident()?;
            let args = self.parse_type_args()?;
            let arity = if name == "Seq" { 1 } else { 2 };
            if args.len() != arity {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: {name} expects {arity} type argument(s)",
                    span.line, span.col
                ));
            }
            Ok(Type::Generic { name, args })
        } else {
            self.parse_unrefined_type(ctx)
        }
    }

    pub(super) fn parse_unrefined_type(&mut self, ctx: &str) -> Result<Type, String> {
        let span = self.peek().span;
        let (ty, alias_ref) = self.parse_type_with_refinement()?;
        if self.peek().kind == TokenKind::LBrace && self.range_separator()?.is_some() {
            let at = self.peek().span;
            return Err(format!(
                "line {}:{}: range refinement cannot be used in {}",
                at.line, at.col, ctx
            ));
        }
        if alias_ref.is_some() {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: refined type alias cannot be used in {}; attach refinements on parameters, `let` bindings, or return types",
                span.line, span.col, ctx
            ));
        }
        Ok(ty)
    }

    pub(super) fn parse_type_args(&mut self) -> Result<Vec<Type>, String> {
        self.expect(TokenKind::Lt)?;
        let mut args = vec![self.parse_unrefined_type("generic type argument")?];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            args.push(self.parse_unrefined_type("generic type argument")?);
        }
        self.expect_type_gt()?;
        Ok(args)
    }

    pub(super) fn parse_type_params(&mut self) -> Result<Vec<String>, String> {
        let (params, bounds) = self.parse_type_params_with_bounds()?;
        if let Some((tp, bs)) = bounds.first() {
            let sp = bs.first().map_or(self.peek().span, Bound::span);
            self.record_failure(sp);
            return Err(format!(
                "line {}:{}: interface bounds on type parameter '{}' are only supported on `fn` and `impl` declarations",
                sp.line, sp.col, tp
            ));
        }
        Ok(params)
    }

    pub(super) fn parse_type_params_with_bounds(&mut self) -> Result<BoundedTypeParams, String> {
        let mut params: Vec<String> = Vec::new();
        let mut bounds = Vec::new();
        if self.peek().kind != TokenKind::Lt {
            return Ok((params, bounds));
        }
        self.advance();
        loop {
            let (name, span) = self.expect_ident()?;
            reject_reserved_ident(&name, span)?;
            if name == "u8" || name == "Slice" || Type::from_contextual_numeric(&name).is_some() {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: type parameter '{}' shadows a builtin type",
                    span.line, span.col, name
                ));
            }
            if params.contains(&name) {
                self.record_failure(span);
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
                    let saved = self.type_params.len();
                    self.type_params.extend(params.iter().cloned());
                    let bound = self.parse_bound();
                    self.type_params.truncate(saved);
                    param_bounds.push(bound?);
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

    pub(super) fn parse_effect_clause(&mut self, effects: &mut Vec<String>) -> Result<(), String> {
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
                    "line {}:{}: expected '>', found {}",
                    t.span.line, t.span.col, t.kind
                ))
            }
        }
    }

    pub(super) fn parse_type_with_refinement(&mut self) -> Result<(Type, Option<Expr>), String> {
        let start_span = self.peek().span;
        self.enter_depth(start_span)?;
        let res = self.parse_type_with_refinement_inner();
        self.leave_depth();
        res
    }

    pub(super) fn check_borrow_syntax(&mut self) -> Result<(), String> {
        if self.peek().kind == TokenKind::Amp {
            return Err(self.syntax_error("use `inout T` (mutable borrow) or `view T` (read-only borrow) instead of `&mut`/`&`"));
        }
        Ok(())
    }

    fn parse_type_with_refinement_inner(&mut self) -> Result<(Type, Option<Expr>), String> {
        self.check_borrow_syntax()?;
        let (ty, alias_ref) = match self.peek().kind.clone() {
            TokenKind::Fn => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let mut inputs = Vec::new();
                while self.peek().kind != TokenKind::RParen {
                    let mode = self.parameter_mode(true);
                    inputs.push((mode, self.parse_unrefined_type("function input")?));
                    if self.peek().kind != TokenKind::Comma {
                        break;
                    }
                    self.advance();
                }
                self.expect(TokenKind::RParen)?;
                self.expect(TokenKind::Arrow)?;
                let result = self.parse_unrefined_type("function result")?;
                let mut effects = Vec::new();
                if self.peek().kind == TokenKind::Eff {
                    self.parse_effect_clause(&mut effects)?;
                }
                (Type::stored_fn(&inputs, result, effects), None)
            }
            TokenKind::I64 => {
                self.advance();
                (Type::I64, None)
            }
            TokenKind::Bool => {
                self.advance();
                (Type::Bool, None)
            }
            TokenKind::LParen => (self.parenthesized_type(false)?, None),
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
                                self.record_failure(len_tok.span);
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
                        self.record_failure(len_tok.span);
                        return Err(format!(
                            "line {}:{}: expected non-negative integer or const identifier for array length",
                            len_tok.span.line, len_tok.span.col
                        ));
                    }
                };
                self.expect(TokenKind::RBracket)?;
                (arr_ty, None)
            }
            TokenKind::Ident(name) => {
                let id_span = self.advance().span;
                reject_reserved_ident(&name, id_span)?;
                if name == "dyn" && matches!(self.peek().kind, TokenKind::Ident(_)) {
                    self.record_failure(id_span);
                    return Err(format!(
                        "line {}:{}: use static generics with `iface` bounds instead of `dyn`",
                        id_span.line, id_span.col
                    ));
                }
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
                    "line {}:{}: expected type, found {}",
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
                return Ok((copy_type(self_ty), None));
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
        if let Some((base, refinement)) = self.aliases.get(&full_name) {
            return Ok((copy_type(base), refinement.as_ref().map(copy_expr)));
        }
        let is_struct = self.struct_names.contains(&full_name);
        let is_enum = self.enum_names.contains(&full_name) || is_builtin_os_result_enum(&full_name);
        if self.peek().kind == TokenKind::Lt
            && (is_struct
                || is_enum
                || self.generic_types.contains(&full_name)
                || self.is_opaque_type(&full_name))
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
        } else if self.opaque_names {
            Type::Struct(full_name)
        } else {
            self.record_failure(id_span);
            return Err(format!(
                "line {}:{}: unknown type '{}'",
                id_span.line, id_span.col, full_name
            ));
        };
        Ok((ty, None))
    }

    pub(super) fn is_opaque_type(&self, name: &str) -> bool {
        self.opaque_names
            && !matches!(name, "u8" | "Slice" | "Self")
            && !self.type_params.iter().any(|p| p == name)
            && !self.aliases.contains_key(name)
            && !self.struct_names.contains(name)
            && !self.enum_names.contains(name)
            && !is_builtin_os_result_enum(name)
            && Type::from_contextual_numeric(name).is_none()
    }

    pub(super) fn parse_type_with_opt_refinement(
        &mut self,
        subject: Subject,
    ) -> Result<(Type, Option<Expr>), String> {
        let (ty, mut ref_expr) = self.parse_type_with_refinement()?;
        if self.peek().kind == TokenKind::LBrace {
            let pred = self.parse_refinement_body(&ty, subject)?;
            ref_expr = Some(combine_refinement(ref_expr, pred)?);
        }
        Ok((ty, ref_expr))
    }

    pub(super) fn looks_like_refinement_brace(&self) -> bool {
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
}

pub(super) fn scan_generic_decls(tokens: &[Token]) -> (HashSet<String>, HashSet<String>) {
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

pub(super) fn check_type_size(ty: &Type, name: &str, span: Span) -> Result<(), String> {
    let mut nodes = 0usize;
    let mut stack = vec![(ty, 1usize)];
    while let Some((cur, depth)) = stack.pop() {
        nodes += 1;
        let (what, limit) = if depth > MAX_EXPR_HEIGHT {
            ("nesting depth", MAX_EXPR_HEIGHT)
        } else if nodes > MAX_TYPE_NODES {
            ("expanded size", MAX_TYPE_NODES)
        } else {
            match cur {
                Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => {
                    stack.push((e, depth + 1))
                }
                Type::Generic { args, .. } => stack.extend(args.iter().map(|a| (a, depth + 1))),
                _ => {}
            }
            continue;
        };
        return Err(format!(
            "line {}:{}: {} of type alias '{}' exceeds maximum limit ({})",
            span.line, span.col, what, name, limit
        ));
    }
    Ok(())
}

pub(super) fn has_named_array(ty: &Type) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if matches!(cur, Type::NamedArray(..)) {
            return true;
        }
        stack.extend(type_children(cur));
    }
    false
}

pub(super) fn combine_refinement(prev: Option<Expr>, pred: Expr) -> Result<Expr, String> {
    let Some(prev) = prev else { return Ok(pred) };
    let mut expr = Expr {
        span: pred.span,
        kind: ExprKind::BinOp(BinOp::And, Box::new(prev), Box::new(pred)),
    };
    check_refinement(&mut expr, None, false).map_err(|e| e.message)?;
    Ok(expr)
}

pub(super) fn check_refinement(
    expr: &mut Expr,
    alias_consts: Option<&BTreeMap<String, ExprKind>>,
    allow_unbound: bool,
) -> Result<(), ParseIssue> {
    check_scoped_refinement(
        expr,
        alias_consts,
        allow_unbound,
        ExprHeight::default(),
        &mut Vec::new(),
    )
}

fn check_scoped_refinement(
    expr: &mut Expr,
    alias_consts: Option<&BTreeMap<String, ExprKind>>,
    allow_unbound: bool,
    height: ExprHeight,
    binders: &mut Vec<String>,
) -> Result<(), ParseIssue> {
    let mut stack = vec![(expr, height)];
    while let Some((cur, height)) = stack.pop() {
        if let Some(consts) = alias_consts {
            if cur
                .range_spec()
                .is_some_and(|r| r.subject == Subject::AliasParam)
            {
                let mut path = height;
                path.extend(2, 2, cur.span)
                    .map_err(|e| ParseIssue::new(cur.span, e))?;
                continue;
            }
            if matches!(&cur.kind, ExprKind::Var(name) if binders.contains(name)) {
                continue;
            }
            let name = const_ref_name(&cur.kind).filter(|n| n != "v");
            if let Some(value) = name.and_then(|n| consts.get(n.as_ref())) {
                cur.kind = value.clone();
            }
            match &cur.kind {
                ExprKind::Var(n) if n != "v" && !allow_unbound => {
                    return Err(ParseIssue::new(
                        cur.span,
                        format!(
                            "line {}:{}: cannot fold module const '{}' in type alias refinement",
                            cur.span.line, cur.span.col, n
                        ),
                    ));
                }
                ExprKind::Closure(_)
                | ExprKind::IfExpr { .. }
                | ExprKind::MatchExpr { .. }
                | ExprKind::ArrayRepeatConst(_, _) => {
                    return Err(ParseIssue::new(
                        cur.span,
                        format!(
                            "line {}:{}: cannot bind expression in type alias refinement",
                            cur.span.line, cur.span.col
                        ),
                    ));
                }
                _ => {}
            }
        }
        let child = |nested| -> Result<_, ParseIssue> {
            let mut path = height;
            path.extend(1, nested, cur.span)
                .map_err(|e| ParseIssue::new(cur.span, e))?;
            Ok(path)
        };
        match &mut cur.kind {
            ExprKind::Quantifier {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                binders.push(binder.clone());
                check_scoped_refinement(body, alias_consts, allow_unbound, child(1)?, binders)?;
                binders.pop();
                stack.push((lower, child(1)?));
                stack.push((upper, child(1)?));
            }
            ExprKind::BinOp(_, l, r) => {
                stack.push((l, child(0)?));
                stack.push((r, child(1)?));
            }
            ExprKind::Cast(x, _)
            | ExprKind::UnOp(_, x)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _)
            | ExprKind::EnumVariant {
                payload: Some(x), ..
            } => stack.push((x, child(1)?)),
            ExprKind::Index(l, r) => {
                stack.push((l, child(1)?));
                stack.push((r, child(1)?));
            }
            ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
                for arg in args {
                    stack.push((arg, child(1)?));
                }
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                stack.push((receiver, child(1)?));
                for arg in args {
                    stack.push((arg, child(1)?));
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    stack.push((v, child(1)?));
                }
            }
            _ => {}
        }
    }
    Ok(())
}
