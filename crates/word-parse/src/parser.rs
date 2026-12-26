use crate::copy::{
    copy_expr, copy_type, copy_types, display_type, fold_type, type_children, with_children,
};
use crate::for_loop::ForLoop;
use crate::lexer::{Token, TokenKind};
use crate::origins::{Operand, Tracking};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;

mod closures;
mod issue;
mod ranges;
mod tuples;

pub use issue::ParseIssue;

pub const MAX_PARSE_DEPTH: usize = 48;
const MAX_STMT_DEPTH: usize = 32;
const MAX_EXPR_HEIGHT: usize = 2048;
const MAX_TYPE_NODES: usize = 1 << 20;

#[derive(Clone, Copy, Default)]
struct ExprHeight {
    has_child: bool,
    total: usize,
    nested: usize,
}

impl ExprHeight {
    fn merge(&mut self, other: Self) {
        self.has_child |= other.has_child;
        self.total = self.total.max(other.total);
        self.nested = self.nested.max(other.nested);
    }

    fn extend(&mut self, total: usize, nested: usize, span: Span) -> Result<(), String> {
        self.total += total;
        self.nested += nested;
        if self.total > MAX_EXPR_HEIGHT || self.nested > MAX_PARSE_DEPTH {
            let limit = if self.total > MAX_EXPR_HEIGHT {
                MAX_EXPR_HEIGHT
            } else {
                MAX_PARSE_DEPTH
            };
            return Err(format!(
                "line {}:{}: expression nesting depth exceeds maximum limit ({})",
                span.line, span.col, limit
            ));
        }
        Ok(())
    }

    fn binary(&mut self, left: Self, span: Span) -> Result<(), String> {
        self.nested += 1;
        self.merge(left);
        self.extend(1, 0, span)
    }
}

type BoundedTypeParams = (Vec<String>, Vec<(String, Vec<Bound>)>);

struct FnHead {
    is_pub: bool,
    span: Span,
    name: String,
    type_params: Vec<String>,
    params: Vec<Param>,
    ret_ty: Type,
    ret_refinement: Option<Expr>,
}

struct PendingOp {
    left: Expr,
    origin: Option<Operand>,
    op: BinOp,
    prec: u8,
    height: ExprHeight,
    span: Span,
}

struct PendingConst {
    unit: usize,
    at: usize,
    parsed: Option<ConstDecl>,
}

#[derive(Default)]
struct Rebound {
    aliases: BTreeSet<String>,
    consts: BTreeMap<String, ExprKind>,
}

#[derive(Default)]
struct Declared {
    types: BTreeMap<String, Span>,
    consts: BTreeMap<String, Span>,
}

impl Declared {
    fn add(
        seen: &mut BTreeMap<String, Span>,
        what: &str,
        name: &str,
        span: Span,
    ) -> Result<(), String> {
        match seen.insert(name.to_string(), span) {
            Some(first) => Err(duplicate_declaration(
                what,
                name,
                span,
                &location(first, span.file_id),
            )),
            None => Ok(()),
        }
    }
}

fn location(at: Span, from_file: u32) -> String {
    if at.file_id == from_file {
        format!("at line {}:{}", at.line, at.col)
    } else {
        format!(
            "at line {}:{} of imported source file #{}",
            at.line, at.col, at.file_id
        )
    }
}

fn duplicate_declaration(what: &str, name: &str, span: Span, first: &str) -> String {
    format!(
        "line {}:{}: duplicate declaration of {} '{}': already declared {}",
        span.line, span.col, what, name, first
    )
}

fn same_const(a: &ExprKind, b: &ExprKind) -> bool {
    match (a, b) {
        (ExprKind::Int(a), ExprKind::Int(b)) => a == b,
        (ExprKind::Bool(a), ExprKind::Bool(b)) => a == b,
        (ExprKind::Float(a), ExprKind::Float(b)) => a == b,
        (ExprKind::Cast(a, from), ExprKind::Cast(b, to)) => {
            from == to && same_const(&a.kind, &b.kind)
        }
        _ => false,
    }
}

#[derive(Default)]
struct Declarations {
    consts: Vec<PendingConst>,
    aliases: Vec<(usize, usize)>,
    const_names: BTreeSet<String>,
    rebound: BTreeSet<String>,
}

enum OpenType {
    List { lt: usize, count: usize },
    Array,
    Tuple,
}

pub fn fold_module_consts(
    files: &[&[Token]],
    known: &BTreeMap<String, ExprKind>,
) -> BTreeMap<String, ExprKind> {
    let mut units: Vec<Parser> = files
        .iter()
        .filter_map(|file| {
            let mut tokens = file.to_vec();
            let span = tokens.last()?.span;
            if tokens.last()?.kind != TokenKind::Eof {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span,
                });
            }
            Some(Parser::new_with_file(tokens, span.file_id))
        })
        .collect();
    let mut declarations = Declarations::default();
    for (unit, parser) in units.iter_mut().enumerate() {
        parser.scan_declarations(unit, &mut declarations);
    }
    let Some(shared) = units.first_mut() else {
        return BTreeMap::new();
    };
    shared.bind_module_consts(known.clone());
    shared.shadow_bound_consts(&declarations.const_names);
    let const_names = std::mem::take(&mut declarations.const_names);
    fold_declarations(&mut units, declarations);
    let mut folded = std::mem::take(&mut units[0].local_const_exprs);
    folded.retain(|name, _| const_names.contains(name));
    folded
}

fn swap_declarations(units: &mut [Parser], unit: usize) {
    if let Some((first, rest)) = units.split_first_mut() {
        if let Some(other) = unit.checked_sub(1).and_then(|i| rest.get_mut(i)) {
            std::mem::swap(&mut first.aliases, &mut other.aliases);
            std::mem::swap(&mut first.local_const_exprs, &mut other.local_const_exprs);
        }
    }
}

fn fold_declarations(units: &mut [Parser], mut pending: Declarations) -> Option<ParseIssue> {
    if pending.consts.is_empty() && pending.aliases.is_empty() {
        return None;
    }
    let originals: Vec<_> = units
        .iter()
        .map(|p| {
            (
                p.tokens.clone(),
                p.pos,
                p.desugar_counter,
                p.allow_struct_lit,
            )
        })
        .collect();
    let mut binding_error;
    loop {
        let before = pending.consts.len() + pending.aliases.len();
        pending.consts.retain_mut(|decl| {
            let unit = decl.unit;
            swap_declarations(units, unit);
            let folded = units[unit].try_fold_const(decl, &originals[unit].0);
            swap_declarations(units, unit);
            !folded
        });
        binding_error = None;
        pending.aliases.retain(|&(unit, at)| {
            swap_declarations(units, unit);
            let resolved = units[unit].try_resolve_alias(at, &originals[unit].0);
            swap_declarations(units, unit);
            resolved.unwrap_or_else(|e| {
                binding_error = Some(e);
                true
            })
        });
        if pending.consts.len() + pending.aliases.len() == before {
            break;
        }
    }
    for (parser, (_, pos, counter, allow)) in units.iter_mut().zip(originals) {
        parser.pos = pos;
        parser.desugar_counter = counter;
        parser.allow_struct_lit = allow;
    }
    binding_error
}

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    tracking: Option<Box<Tracking>>,
    aliases: HashMap<String, (Type, Option<Expr>)>,
    struct_names: HashSet<String>,
    enum_names: HashSet<String>,
    variant_names: HashMap<String, HashSet<String>>,
    generic_types: HashSet<String>,
    generic_fns: HashSet<String>,
    type_params: Vec<String>,
    local_consts: BTreeMap<String, i64>,
    local_const_exprs: BTreeMap<String, ExprKind>,
    module_const_names: BTreeSet<String>,
    desugar_counter: usize,
    tuples: BTreeMap<usize, Span>,
    allow_struct_lit: bool,
    allow_implies: bool,
    in_postcondition: bool,
    move_bound: bool,
    self_ty: Option<Type>,
    depth: usize,
    stmt_depth: usize,
    expr_height: ExprHeight,
    not_type_lists: HashSet<(usize, usize)>,
    opaque_names: bool,
}

impl Parser {
    pub fn from_snapshot(source: &word_ast::SourceSnapshot) -> Result<Self, String> {
        let (tokens, ranges) = crate::lexer::tokenize_with_ranges(source.text(), source.file_id())?;
        let mut parser = Self::new_with_file(tokens, source.file_id());
        parser.track_ranges(ranges);
        parser.tracking.as_mut().unwrap().source = Some(source.text().clone());
        Ok(parser)
    }

    pub fn track_ranges(&mut self, ranges: Vec<word_ast::ByteRange>) {
        assert_eq!(self.pos, 0);
        assert_eq!(self.tokens.len(), ranges.len());
        assert!(self
            .tokens
            .iter()
            .zip(&ranges)
            .all(|(token, range)| token.span.file_id == range.file_id));
        self.tracking = Some(Box::new(Tracking::new(ranges)));
    }

    pub fn origins(&self) -> Option<&word_ast::OriginTable> {
        self.tracking.as_ref().map(|t| &t.table)
    }

    pub fn into_origins(self) -> Option<word_ast::OriginTable> {
        self.tracking.map(|t| t.table)
    }

    fn start_node(&mut self) {
        if let Some(t) = &mut self.tracking {
            t.enter(self.pos);
        }
    }

    fn finish_node(&mut self) {
        if let Some(t) = &mut self.tracking {
            t.finish(self.pos);
        }
    }

    #[allow(dead_code)]
    pub fn new(tokens: Vec<Token>) -> Self {
        Self::new_with_file(tokens, 0)
    }

    pub fn new_with_file(tokens: Vec<Token>, file_id: u32) -> Self {
        Self::with_known_types_and_file(
            tokens,
            HashMap::new(),
            HashSet::new(),
            HashSet::new(),
            file_id,
        )
    }

    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    pub fn bind_known_types(
        &mut self,
        aliases: HashMap<String, (Type, Option<Expr>)>,
        struct_names: HashSet<String>,
        enum_names: HashSet<String>,
    ) {
        self.aliases = aliases;
        self.struct_names = struct_names;
        self.enum_names = enum_names;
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
            tracking: None,
            aliases,
            struct_names,
            enum_names,
            variant_names: HashMap::new(),
            generic_types,
            generic_fns,
            type_params: Vec::new(),
            local_consts: BTreeMap::new(),
            local_const_exprs: BTreeMap::new(),
            module_const_names: BTreeSet::new(),
            desugar_counter: 0,
            tuples: BTreeMap::new(),
            allow_struct_lit: true,
            allow_implies: true,
            in_postcondition: false,
            move_bound: false,
            self_ty: None,
            depth: 0,
            stmt_depth: 0,
            expr_height: ExprHeight::default(),
            not_type_lists: HashSet::new(),
            opaque_names: false,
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
                "line {}:{}: expected {}, found {}",
                t.span.line, t.span.col, expected, t.kind
            ))
        }
    }

    fn expect_member_ident(&mut self) -> Result<(String, Span), String> {
        if self.peek().kind == TokenKind::New {
            return Ok(("new".to_string(), self.advance().span));
        }
        self.expect_ident()
    }

    fn expect_ident(&mut self) -> Result<(String, Span), String> {
        let t = self.advance();
        match t.kind {
            TokenKind::Ident(s) => Ok((s, t.span)),
            _ => {
                self.record_failure(t.span);
                Err(format!(
                    "line {}:{}: expected identifier, found {}",
                    t.span.line, t.span.col, t.kind
                ))
            }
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
        if let Some(t) = &mut self.tracking {
            t.split(self.pos);
        }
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
            match self.kind_at(i)? {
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
                if matches!(open.last(), Some(OpenType::Tuple)) {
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
                    open.pop();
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

    fn generic_args_end(&mut self, lt: usize) -> Option<(usize, usize, bool)> {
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

    fn generic_args_ahead(&mut self, path: &[String]) -> bool {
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

    fn enter_depth(&mut self, span: Span) -> Result<(), String> {
        if self.depth >= MAX_PARSE_DEPTH {
            self.record_failure(span);
            return Err(format!(
                "line {}:{}: nesting depth exceeds maximum limit ({})",
                span.line, span.col, MAX_PARSE_DEPTH
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn check_chain(&mut self, links: usize, what: &str, span: Span) -> Result<(), String> {
        if self.depth + links <= MAX_PARSE_DEPTH {
            return Ok(());
        }
        self.record_failure(span);
        Err(format!(
            "line {}:{}: {} depth exceeds maximum limit ({})",
            span.line, span.col, what, MAX_PARSE_DEPTH
        ))
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn enter_stmt_depth(&mut self, span: Span) -> Result<(), String> {
        if self.stmt_depth >= MAX_STMT_DEPTH || self.depth >= MAX_PARSE_DEPTH {
            self.record_failure(span);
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
            let sp = bs.first().map_or(self.peek().span, Bound::span);
            self.record_failure(sp);
            return Err(format!(
                "line {}:{}: interface bounds on type parameter '{}' are only supported on `fn` and `impl` declarations",
                sp.line, sp.col, tp
            ));
        }
        Ok(params)
    }

    fn parse_type_params_with_bounds(&mut self) -> Result<BoundedTypeParams, String> {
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
                    "line {}:{}: expected '>', found {}",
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

    fn parse_postcondition(&mut self) -> Result<Expr, String> {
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

    pub fn bound_alias(&self, name: &str) -> Option<&(Type, Option<Expr>)> {
        self.aliases.get(name)
    }

    pub fn bind_module_const_names(&mut self, names: impl IntoIterator<Item = String>) {
        self.module_const_names.extend(names);
    }

    pub fn bind_module_consts<I: IntoIterator<Item = (String, ExprKind)>>(&mut self, consts: I) {
        for (name, value) in consts {
            self.record_length_const(&name, &value);
            self.local_const_exprs.insert(name, value);
        }
    }

    pub fn bound_const(&self, name: &str) -> Option<&ExprKind> {
        self.local_const_exprs.get(name)
    }

    fn record_length_const(&mut self, name: &str, value: &ExprKind) {
        if let Some(n) = length_const(value) {
            self.local_consts.insert(name.to_string(), n);
        }
    }

    fn shadow_bound_consts(&mut self, declared: &BTreeSet<String>) -> BTreeMap<String, ExprKind> {
        let mut shadowed = BTreeMap::new();
        for name in declared {
            self.local_consts.remove(name);
            if let Some(value) = self.local_const_exprs.remove(name) {
                shadowed.insert(name.clone(), value);
            }
        }
        shadowed
    }

    fn scan_declarations(&mut self, unit: usize, found: &mut Declarations) {
        let mut declared = HashSet::new();
        let mut variants = None;
        for (at, w) in self.tokens.windows(2).enumerate() {
            if w[0].kind == TokenKind::RBrace {
                variants = None;
            }
            let TokenKind::Ident(name) = &w[1].kind else {
                continue;
            };
            if w[0].kind == TokenKind::Enum {
                variants = Some(self.variant_names.entry(name.clone()).or_default());
            } else if matches!(w[0].kind, TokenKind::LBrace | TokenKind::Comma)
                && self
                    .tokens
                    .get(at + 2)
                    .is_some_and(|t| t.kind == TokenKind::LParen)
            {
                if let Some(names) = &mut variants {
                    names.insert(name.clone());
                }
            }
            if w[0].kind == TokenKind::Const {
                found.consts.push(PendingConst {
                    unit,
                    at,
                    parsed: None,
                });
                found.const_names.insert(name.clone());
                continue;
            }
            if !matches!(
                w[0].kind,
                TokenKind::Struct | TokenKind::Enum | TokenKind::Type
            ) || !declared.insert(name.clone())
            {
                continue;
            }
            if self.aliases.contains_key(name) {
                found.rebound.insert(name.clone());
                continue;
            }
            if self.struct_names.contains(name)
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
                _ => found.aliases.push((unit, at)),
            }
        }
    }

    fn try_fold_const(&mut self, decl: &mut PendingConst, original: &[Token]) -> bool {
        if decl.parsed.is_none() {
            self.pos = decl.at;
            decl.parsed = self.parse_const(false).ok();
            if self.tokens.len() != original.len() {
                self.tokens = original.to_vec();
            }
        }
        let Some(c) = &decl.parsed else { return false };
        let Some(value) = self.eval_const_expr_kind(&c.value, &c.ty) else {
            return false;
        };
        self.local_const_exprs.insert(c.name.clone(), value);
        true
    }

    fn try_resolve_alias(&mut self, at: usize, original: &[Token]) -> Result<bool, ParseIssue> {
        self.pos = at;
        let parsed = self.parse_type_alias(false);
        if self.tokens.len() != original.len() {
            self.tokens = original.to_vec();
        }
        let Ok(mut alias) = parsed else {
            return Ok(true);
        };
        check_type_size(&alias.base, &alias.name, alias.span)
            .map_err(|e| ParseIssue::new(alias.span, e))?;
        if has_named_array(&alias.base) {
            return Ok(true);
        }
        if let Some(pred) = &mut alias.refinement {
            check_refinement(pred, Some(&self.local_const_exprs), false)?;
        }
        self.aliases
            .insert(alias.name, (alias.base, alias.refinement));
        Ok(false)
    }

    fn predeclare_types(&mut self) -> (Rebound, Option<ParseIssue>) {
        let mut declarations = Declarations::default();
        self.scan_declarations(0, &mut declarations);
        let rebound = Rebound {
            aliases: std::mem::take(&mut declarations.rebound),
            consts: self.shadow_bound_consts(&declarations.const_names),
        };
        self.bind_module_const_names(std::mem::take(&mut declarations.const_names));
        for refinement in self.aliases.values_mut().filter_map(|(_, r)| r.as_mut()) {
            if let Err(e) = check_refinement(refinement, Some(&self.local_const_exprs), false) {
                return (rebound, Some(e));
            }
        }
        let error = fold_declarations(std::slice::from_mut(self), declarations);
        (rebound, error)
    }

    fn settled_type(&self, ty: &Type) -> Type {
        fold_type(ty, |ty, children| {
            let settled = with_children(ty, children);
            let Type::NamedArray(elem, name) = settled else {
                return settled;
            };
            let len = self.local_const_exprs.get(&name).and_then(length_const);
            match len.and_then(|n| usize::try_from(n).ok()) {
                Some(len) => Type::Array(elem, len),
                None => Type::NamedArray(elem, name),
            }
        })
    }

    fn check_alias_identity(&self, alias: &TypeAlias) -> Result<(), String> {
        let Some((base, refinement)) = self.aliases.get(&alias.name) else {
            return Ok(());
        };
        let known = refinement.as_ref().map(|r| r.span);
        if known == alias.refinement.as_ref().map(|r| r.span)
            && self.settled_type(base) == self.settled_type(&alias.base)
        {
            return Ok(());
        }
        Err(self.rebound_alias(&alias.name, alias.span))
    }

    fn rebound_alias(&self, name: &str, span: Span) -> String {
        let known = self
            .aliases
            .get(name)
            .and_then(|(_, refinement)| refinement.as_ref());
        let first = known.map_or("in an imported source file".to_string(), |r| {
            location(r.span, span.file_id)
        });
        duplicate_declaration("type", name, span, &first)
    }

    fn declare_nominal(
        &mut self,
        declared: &mut Declared,
        rebound: &Rebound,
        name: &str,
        span: Span,
    ) -> Result<(), String> {
        if rebound.aliases.contains(name) {
            self.record_failure(span);
            return Err(self.rebound_alias(name, span));
        }
        Declared::add(&mut declared.types, "type", name, span)
            .inspect_err(|_| self.record_failure(span))
    }

    fn eval_const_expr_kind(&self, expr: &Expr, target_ty: &Type) -> Option<ExprKind> {
        let raw = self.eval_const_raw(expr)?.value;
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
                    kind: folded_float(f64::from_bits(bits), ty)?,
                    span: expr.span,
                }),
                ty.clone(),
            ),
            (_, other) => other,
        })
    }

    fn eval_const_raw(&self, expr: &Expr) -> Option<Folded> {
        enum Task<'a> {
            Visit(&'a Expr),
            Unary(UnOp),
            Cast(&'a Type),
            Binary(BinOp),
        }
        let mut tasks = vec![Task::Visit(expr)];
        let mut values: Vec<Folded> = Vec::new();
        while let Some(task) = tasks.pop() {
            let value = match task {
                Task::Visit(e) => match &e.kind {
                    ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Float(_) => Folded {
                        value: e.kind.clone(),
                        float: None,
                    },
                    ExprKind::Var(_) | ExprKind::EnumVariant { payload: None, .. } => {
                        match self
                            .local_const_exprs
                            .get(const_ref_name(&e.kind)?.as_ref())?
                        {
                            ExprKind::Cast(inner, ty) => Folded {
                                value: inner.kind.clone(),
                                float: ty.is_float().then(|| ty.clone()),
                            },
                            other => Folded {
                                value: other.clone(),
                                float: None,
                            },
                        }
                    }
                    ExprKind::UnOp(op, inner) => {
                        tasks.push(Task::Unary(*op));
                        tasks.push(Task::Visit(inner));
                        continue;
                    }
                    ExprKind::Cast(inner, ty) => {
                        tasks.push(Task::Cast(ty));
                        tasks.push(Task::Visit(inner));
                        continue;
                    }
                    ExprKind::BinOp(op, l, r) => {
                        tasks.push(Task::Binary(*op));
                        tasks.push(Task::Visit(r));
                        tasks.push(Task::Visit(l));
                        continue;
                    }
                    _ => return None,
                },
                Task::Unary(op) => {
                    let Folded { value, float } = values.pop()?;
                    let value = match (op, value) {
                        (UnOp::Neg, ExprKind::Int(n)) => ExprKind::Int(n.checked_neg()?),
                        (UnOp::Neg, ExprKind::Float(bits)) => {
                            ExprKind::Float((-f64::from_bits(bits)).to_bits())
                        }
                        (UnOp::Not, ExprKind::Bool(b)) => ExprKind::Bool(!b),
                        _ => return None,
                    };
                    Folded { value, float }
                }
                Task::Cast(ty) => {
                    let value = match values.pop()?.value {
                        ExprKind::Int(v) if ty.is_integer() => {
                            let (lo, hi) = ty.int_bounds()?;
                            (lo..=hi)
                                .contains(&i128::from(v))
                                .then_some(ExprKind::Int(v))?
                        }
                        ExprKind::Int(v) if *ty == Type::F32 => {
                            folded_float(f64::from(v as f32), ty)?
                        }
                        ExprKind::Int(v) if ty.is_float() => folded_float(v as f64, ty)?,
                        ExprKind::Float(bits) if ty.is_float() => {
                            folded_float(f64::from_bits(bits), ty)?
                        }
                        ExprKind::Float(bits) if ty.is_integer() => {
                            let (lo, hi) = ty.int_bounds()?;
                            let n = (f64::from_bits(bits) as i128).clamp(lo, hi);
                            ExprKind::Int(i64::try_from(n).ok()?)
                        }
                        _ => return None,
                    };
                    Folded {
                        value,
                        float: ty.is_float().then(|| ty.clone()),
                    }
                }
                Task::Binary(op) => {
                    let right = values.pop()?;
                    eval_const_binary(op, values.pop()?, right)?
                }
            };
            values.push(value);
        }
        values.pop()
    }

    pub fn parse_program(&mut self) -> Result<Program, String> {
        let mut program = self.parse_program_raw()?;
        let has_const_defaults = !program.consts.is_empty()
            && program
                .structs
                .iter()
                .any(|s| s.defaults.iter().any(Option::is_some));
        if self.tokens.iter().any(|t| t.kind == TokenKind::Question) {
            word_surface::resolve_names_and_defaults(&mut program)?;
        } else if word_surface::program_has_control_exprs(&program)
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

    fn reject_reserved_tokens(&mut self) -> Result<(), String> {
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

            if self.peek_contextual("lemma") {
                let span = self.advance().span;
                let mut lemma = self.parse_fn(is_pub)?;
                lemma.span = span;
                lemma.is_lemma = true;
                functions.push(lemma);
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
                TokenKind::Fn => functions.push(self.parse_fn(is_pub)?),
                _ => {
                    let t = self.peek();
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

    fn parse_const(&mut self, is_pub: bool) -> Result<ConstDecl, String> {
        let tok = self.expect(TokenKind::Const)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_unrefined_type("`const` declaration")?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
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
        while self.peek().kind != TokenKind::RBrace {
            let (fname, fspan) = self.expect_ident()?;
            reject_reserved_ident(&fname, fspan)?;
            self.expect(TokenKind::Colon)?;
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
        let mut models = Vec::new();
        let mut invariants = Vec::new();
        loop {
            if self.peek().kind == TokenKind::Inv {
                let inv = self.advance();
                if !is_opaque {
                    self.record_failure(inv.span);
                    return Err(format!(
                        "line {}:{}: `inv` requires an `opaque struct`, '{}' is not opaque",
                        inv.span.line, inv.span.col, name
                    ));
                }
                invariants.push(self.parse_expr_no_struct()?);
            } else if matches!(&self.peek().kind, TokenKind::Ident(s) if s == "model") {
                let mtok = self.advance();
                if !is_opaque {
                    self.record_failure(mtok.span);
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
            field_ranges,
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

    fn parse_type_alias(&mut self, is_pub: bool) -> Result<TypeAlias, String> {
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

    fn is_opaque_type(&self, name: &str) -> bool {
        self.opaque_names
            && !matches!(name, "u8" | "Slice" | "Self")
            && !self.type_params.iter().any(|p| p == name)
            && !self.aliases.contains_key(name)
            && !self.struct_names.contains(name)
            && !self.enum_names.contains(name)
            && !is_builtin_os_result_enum(name)
            && Type::from_contextual_numeric(name).is_none()
    }

    fn parse_type_with_opt_refinement(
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

    fn parse_fn(&mut self, is_pub: bool) -> Result<FnDecl, String> {
        let fn_tok = self.expect(TokenKind::Fn)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let (type_params, type_bounds) = self.parse_type_params_with_bounds()?;
        self.type_params = type_params.clone();
        let params = self.parse_params()?;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(true)?;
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

    fn parse_params(&mut self) -> Result<Vec<Param>, String> {
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            self.start_node();
            let p_span = self.peek().span;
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
                self.parse_type_with_opt_refinement(Subject::Param(()))?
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
            let (ty, mut refinement) = self.parse_type_with_refinement()?;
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
        let FnHead {
            is_pub,
            span,
            name,
            type_params,
            params,
            ret_ty,
            ret_refinement,
        } = head;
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

        let body = self.parse_block()?;
        self.move_bound = outer_move;
        self.type_params.clear();
        Ok(FnDecl {
            is_lemma: false,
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
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(false)?;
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
            self.type_params = combined_tps.clone();
            let params = self.parse_params()?;
            let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(true)?;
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
        let body = self.with_move_binding(self_name == "move", Self::parse_block)?;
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
        let params = self.parse_params()?;
        let (ret_ownership, ret_ty, ret_refinement) = self.parse_return_type(allow_body)?;
        if ret_ownership != Ownership::Copy {
            self.record_failure(span);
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
                    "line {}:{}: expected ';' after declaration in extern block, found {}",
                    t.span.line, t.span.col, t.kind
                ));
            }
            self.pos = after_effects;
            let mut f = self.parse_fn_tail(FnHead {
                is_pub,
                span,
                name,
                type_params: Vec::new(),
                params,
                ret_ty,
                ret_refinement,
            })?;
            f.is_extern_c = true;
            functions.push(f);
            return Ok(());
        }
        self.advance();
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

    fn with_move_binding<T>(
        &mut self,
        bound: bool,
        parse: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        let previous = self.move_bound;
        self.move_bound |= bound;
        let result = parse(self);
        self.move_bound = previous;
        result
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        let lbrace = self.expect(TokenKind::LBrace)?;
        let body_start = self.pos;
        self.enter_stmt_depth(lbrace.span)?;
        let outer_move = self.move_bound;
        let res = (|| {
            let mut stmts = Vec::new();
            while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                let parsed = self.parse_stmts()?;
                self.move_bound |= parsed.iter().any(|s| {
                    matches!(&s.kind, StmtKind::GhostLet { name, .. } | StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } if name == "move")
                });
                stmts.extend(parsed);
                while self.peek().kind == TokenKind::Semi {
                    self.advance();
                }
            }
            let flat_eof = self.peek().kind == TokenKind::Eof
                && !self.tokens[body_start..self.pos]
                    .iter()
                    .any(|token| token.kind == TokenKind::LBrace);
            self.expect_close(TokenKind::RBrace, flat_eof)?;
            Ok(stmts)
        })();
        self.move_bound = outer_move;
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
                    args: copy_types(type_args),
                }
            } else if self.generic_types.contains(last)
                || tuple_arity(name).is_some()
                || name.is_empty()
            {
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

    fn parse_match_pattern(&mut self) -> Result<Option<Expr>, String> {
        if self.peek().kind == TokenKind::Dot {
            let start_span = self.advance().span;
            let (variant, _) = self.expect_ident()?;
            return Ok(Some(Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: String::new(),
                    variant,
                    payload: None,
                    type_args: Vec::new(),
                },
                span: start_span,
            }));
        }
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "_" {
                self.advance();
                return Ok(None);
            }
            let generic_path = matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Lt))
                && self
                    .generic_args_end(self.pos + 1)
                    .is_some_and(|(end, ..)| self.kind_at(end) == Some(&TokenKind::ColonColon));
            if generic_path
                || matches!(
                    self.peek_next().map(|t| &t.kind),
                    Some(TokenKind::ColonColon)
                )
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
                    self.record_failure(start_span);
                    return Err(format!(
                        "line {}:{}: expected one variant name after generic arguments in pattern",
                        start_span.line, start_span.col
                    ));
                }
                let variant = segments.pop().unwrap();
                let enum_name = segments.join("::");
                return Ok(Some(Expr {
                    kind: ExprKind::EnumVariant {
                        enum_name,
                        variant,
                        payload: None,
                        type_args,
                    },
                    span: start_span,
                }));
            }
        }
        let saved_implies = self.allow_implies;
        self.allow_implies = false;
        let expr_res = self.parse_expr_no_struct();
        self.allow_implies = saved_implies;
        let expr = expr_res?;
        Ok(Some(expr))
    }

    fn parse_match_expr_arms(&mut self) -> Result<(Expr, Vec<MatchArm>, Option<Type>), String> {
        let keyword = self.expect(TokenKind::Match)?;
        let scrutinee = self.parse_value_subject(keyword)?;
        self.expect(TokenKind::LBrace)?;
        let mut arms = Vec::new();
        let mut first_ty = None;
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let pattern = self.match_pattern()?;
            self.expect(TokenKind::FatArrow)?;
            let body = self.with_move_binding(pattern.binds_move(), |parser| {
                parser.parse_value_arm(&mut first_ty)
            })?;
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
            arms.push(pattern.arm(body));
        }
        self.expect(TokenKind::RBrace)?;
        Ok((scrutinee, arms, first_ty))
    }

    fn parse_value_arm(&mut self, first_ty: &mut Option<Type>) -> Result<Vec<Stmt>, String> {
        let mut block = if self.peek().kind == TokenKind::LBrace {
            self.parse_block()?
        } else {
            let e = self.parse_expr_allow_struct()?;
            vec![Stmt {
                span: e.span,
                kind: StmtKind::Expr(e),
            }]
        };
        promote_tail_value_stmt(&mut block);
        if let Some(Stmt {
            kind: StmtKind::Expr(e),
            span,
        }) = block.last_mut()
        {
            *span = e.span;
            first_ty.get_or_insert_with(|| self.infer_expr_type(e));
        }
        Ok(block)
    }

    fn parse_stmts(&mut self) -> Result<Vec<Stmt>, String> {
        let span = self.peek().span;
        let parse: fn(&mut Self, Span) -> Result<Vec<Stmt>, String> = match self.peek().kind {
            TokenKind::Ident(ref name)
                if name == "ghost"
                    && self.peek_next().is_some_and(|t| t.kind == TokenKind::Let) =>
            {
                Self::parse_ghost
            }
            TokenKind::Let => Self::parse_let,
            TokenKind::If => Self::parse_if_stmt,
            TokenKind::Match => Self::parse_match_stmt,
            TokenKind::While => Self::parse_while,
            TokenKind::For => Self::parse_for,
            TokenKind::Break | TokenKind::Continue => Self::parse_loop_exit,
            TokenKind::Ret if !self.in_postcondition => Self::parse_return,
            TokenKind::Transition => Self::parse_transition,
            TokenKind::Consume => Self::parse_consume,
            TokenKind::Ident(_) => Self::parse_place_stmt,
            _ => Self::parse_expr_stmt,
        };
        self.start_node();
        let mut stmts = parse(self, span)?;
        if self.has_control_postfix()
            && matches!(
                stmts.as_slice(),
                [Stmt {
                    kind: StmtKind::If { .. } | StmtKind::Match { .. },
                    ..
                }]
            )
        {
            promote_tail_value_stmt(&mut stmts);
            if let StmtKind::Expr(value) = &mut stmts[0].kind {
                let expr = std::mem::replace(
                    value,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
                *value = self.parse_control_tail(expr)?;
            }
        }
        if let Some(t) = &mut self.tracking {
            t.finish_statement(self.pos, span);
        }
        Ok(stmts)
    }

    fn parse_ghost(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        self.expect(TokenKind::Let)?;
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_unrefined_type("ghost binding")?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        Ok(vec![Stmt {
            kind: StmtKind::GhostLet { name, ty, value },
            span,
        }])
    }

    fn parse_let(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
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
        if self.peek().kind == TokenKind::LParen {
            return self.unpack_let(span, ownership);
        }
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let (explicit_ty, refinement) = if self.peek().kind == TokenKind::Colon {
            self.advance();
            let (t, r) = self.parse_type_with_opt_refinement(Subject::Binding(()))?;
            (Some(t), r)
        } else {
            (None, None)
        };
        self.expect(TokenKind::Eq)?;

        let value = if self.peek().kind == TokenKind::Match {
            let start = self.peek().span;
            let (scrutinee, arms, first_ty) = self.parse_match_expr_arms()?;
            if !self.has_control_postfix() {
                let ty = explicit_ty.unwrap_or_else(|| first_ty.unwrap_or(Type::Infer));
                let ownership = if ty.is_linear() && ownership == Ownership::Copy {
                    Ownership::Own
                } else {
                    ownership
                };
                return Ok(vec![Stmt {
                    kind: StmtKind::LetMatch {
                        name,
                        ownership,
                        ty,
                        refinement,
                        scrutinee,
                        arms,
                    },
                    span,
                }]);
            }
            self.parse_control_tail(Expr {
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
                span: start,
            })?
        } else {
            self.parse_expr()?
        };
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

    fn parse_if_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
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

    fn parse_match_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let scrutinee = self.parse_expr_no_struct()?;
        self.expect(TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            let pattern = self.match_pattern()?;
            self.expect(TokenKind::FatArrow)?;
            let outer_move = self.move_bound;
            self.move_bound |= pattern.binds_move();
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
            self.move_bound = outer_move;
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
            arms.push(pattern.arm(body));
        }
        self.expect(TokenKind::RBrace)?;
        Ok(vec![Stmt {
            kind: StmtKind::Match { scrutinee, arms },
            span,
        }])
    }

    fn parse_while(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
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
                    let dec = self.advance().span;
                    if decreases.is_some() {
                        self.record_failure(dec);
                        return Err(format!(
                            "line {}:{}: E_DUPLICATE_DEC: duplicate `dec` clause on `while` loop",
                            dec.line, dec.col
                        ));
                    }
                    decreases = Some(self.parse_expr_no_struct()?);
                }
                _ => break,
            }
        }
        let body = self.parse_block()?;
        Ok(vec![Stmt {
            kind: StmtKind::While {
                test_prefix: Vec::new(),
                cond,
                invariants,
                decreases,
                body,
            },
            span,
        }])
    }

    fn parse_for(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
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
                    "line {}:{}: expected '..' or '..=' in for loop range, found {}",
                    t.span.line, t.span.col, t.kind
                ));
            }
        };
        let hi = self.parse_expr_no_struct()?;
        let mut invariants = Vec::new();
        while self.peek().kind == TokenKind::Inv {
            self.advance();
            invariants.push(self.parse_expr_no_struct()?);
        }

        let id = self.desugar_counter;
        self.desugar_counter += 1;
        let body = self.with_move_binding(var_name == "move", Self::parse_block)?;
        Ok(crate::for_loop::lower(
            ForLoop {
                var: var_name,
                var_span,
                lo,
                hi,
                inclusive,
                invariants,
                body,
                id,
                enclosing: self.stmt_depth + 2,
                span,
            },
            self.tracking.as_deref_mut(),
        ))
    }

    fn parse_loop_exit(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let kind = if self.advance().kind == TokenKind::Break {
            StmtKind::Break
        } else {
            StmtKind::Continue
        };
        Ok(vec![Stmt { kind, span }])
    }

    fn parse_return(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let val = if self.peek().kind == TokenKind::Match {
            let start = self.peek().span;
            let (scrutinee, mut arms, _) = self.parse_match_expr_arms()?;
            if !self.has_control_postfix() {
                for arm in &mut arms {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(e),
                        span,
                    }) = arm.body.pop_if(|s| matches!(s.kind, StmtKind::Expr(_)))
                    {
                        arm.body.push(Stmt {
                            kind: StmtKind::Return(e),
                            span,
                        });
                    }
                }
                return Ok(vec![Stmt {
                    kind: StmtKind::Match { scrutinee, arms },
                    span,
                }]);
            }
            self.parse_control_tail(Expr {
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
                span: start,
            })?
        } else if self.peek().kind == TokenKind::RBrace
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

    fn parse_transition(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let (var, _) = self.expect_ident()?;
        self.expect(TokenKind::Arrow)?;
        let (new_state, _) = self.expect_ident()?;
        Ok(vec![Stmt {
            kind: StmtKind::Transition { var, new_state },
            span,
        }])
    }

    fn parse_consume(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let (var, _) = self.expect_ident()?;
        Ok(vec![Stmt {
            kind: StmtKind::Consume { var },
            span,
        }])
    }

    fn assignment_fields(&mut self, prefix: usize) -> Result<Option<Vec<String>>, String> {
        let saved = self.pos;
        let mut fields = Vec::new();
        while self.peek().kind == TokenKind::Dot {
            let at = self.advance().span;
            self.check_chain(prefix + fields.len() + 1, "postfix expression", at)?;
            fields.push(self.field_name()?.0);
        }
        if self.peek().kind == TokenKind::Eq {
            self.advance();
            Ok(Some(fields))
        } else {
            self.pos = saved;
            Ok(None)
        }
    }

    fn parse_place_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let TokenKind::Ident(name) = self.peek().kind.clone() else {
            return self.parse_expr_stmt(span);
        };
        reject_reserved_ident(&name, span)?;
        match self.peek_next().map(|t| &t.kind) {
            Some(TokenKind::Eq | TokenKind::Dot) => {
                let saved = self.pos;
                self.advance();
                if let Some(fields) = self.assignment_fields(0)? {
                    let value = self.parse_expr()?;
                    let kind = if fields.is_empty() {
                        StmtKind::Assign { name, value }
                    } else {
                        StmtKind::FieldAssign {
                            target: name,
                            fields,
                            value,
                        }
                    };
                    return Ok(vec![Stmt { kind, span }]);
                }
                self.pos = saved;
            }
            Some(TokenKind::LBracket) => return self.parse_index_stmt(name, span),
            _ => {}
        }
        self.parse_expr_stmt(span)
    }

    fn parse_expr_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let e = self.parse_expr()?;
        Ok(vec![Stmt {
            kind: StmtKind::Expr(e),
            span,
        }])
    }

    #[inline(never)]
    fn parse_index_stmt(&mut self, name: String, span: Span) -> Result<Vec<Stmt>, String> {
        let origin = self.operand();
        self.advance();
        let siblings = std::mem::take(&mut self.expr_height);
        let bracket = self.advance().span;
        let index = self.parse_expr_allow_struct()?;
        self.expect(TokenKind::RBracket)?;
        let kind = if let Some(fields) = self.assignment_fields(1)? {
            let value = self.parse_expr()?;
            StmtKind::IndexAssign {
                fields,
                array: name,
                index,
                value,
            }
        } else {
            if matches!(name.as_str(), "iface" | "impl" | "drop" | "extern") {
                self.record_failure(span);
                return Err(expected_expression(span, TokenKind::Ident(name)));
            }
            self.expr_height.has_child = true;
            self.expr_height.extend(1, 1, bracket)?;
            let base = Expr {
                kind: ExprKind::Var(name),
                span,
            };
            let place = Expr {
                kind: ExprKind::Index(Box::new(base), Box::new(index)),
                span: bracket,
            };
            let place = self.parse_postfix_tail(place, 1)?;
            let left = self.parse_cast_tail(place)?;
            let left = self.parse_binop_tail(left, origin)?;
            StmtKind::Expr(self.parse_implies_tail(left)?)
        };
        self.expr_height.merge(siblings);
        Ok(vec![Stmt { kind, span }])
    }

    pub fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_expr_with_eof(false)
    }

    pub fn parse_complete_expr(&mut self) -> Result<Expr, String> {
        self.reject_reserved_tokens()?;
        self.parse_expr_with_eof(true)
    }

    fn parse_expr_with_eof(&mut self, require_eof: bool) -> Result<Expr, String> {
        let root = self.tracking.as_deref().and_then(Tracking::root);
        let siblings = std::mem::take(&mut self.expr_height);
        self.start_node();
        let result = self.parse_expr_inner().and_then(|expr| {
            if require_eof {
                self.expect(TokenKind::Eof)?;
            }
            Ok(expr)
        });
        if result.is_err() {
            self.expr_height = siblings;
        } else {
            self.expr_height.merge(siblings);
            self.finish_node();
        }
        if let (Some(t), Some(start)) = (&mut self.tracking, root) {
            t.complete(start, result.is_ok());
        }
        result
    }

    fn parse_expr_inner(&mut self) -> Result<Expr, String> {
        let left = self.parse_binop()?;
        self.parse_implies_tail(left)
    }

    fn parse_implies_tail(&mut self, mut left: Expr) -> Result<Expr, String> {
        if self.allow_implies {
            if self.peek().kind == TokenKind::FatArrow {
                let span = self.advance().span;
                self.enter_depth(span)?;
                let mut height = std::mem::take(&mut self.expr_height);
                let right = self.parse_expr_inner();
                self.leave_depth();
                let right = right?;
                height.extend(1, 1, span)?;
                self.expr_height.binary(height, span)?;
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
                let height = std::mem::take(&mut self.expr_height);
                let right = self.parse_binop()?;
                self.expr_height.binary(height, span)?;
                left = Expr {
                    kind: ExprKind::BinOp(BinOp::Eq, Box::new(left), Box::new(right)),
                    span,
                };
            }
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

    fn parse_binop(&mut self) -> Result<Expr, String> {
        let origin = self.operand();
        let left = self.parse_cast()?;
        self.parse_binop_tail(left, origin)
    }

    fn operand(&self) -> Option<Operand> {
        self.tracking.as_ref()?.operand(self.pos)
    }

    fn parse_binop_tail(
        &mut self,
        mut right: Expr,
        mut origin: Option<Operand>,
    ) -> Result<Expr, String> {
        if self.peek_binop().is_some() {
            if let (Some(t), Some(mark)) = (&mut self.tracking, origin) {
                t.group(mark, self.pos);
            }
        }
        let mut pending: Vec<PendingOp> = Vec::new();
        loop {
            let next = self.peek_binop();
            let floor = next.map_or(0, |(_, prec)| prec);
            while let Some(PendingOp {
                left,
                origin: start,
                op,
                height,
                span,
                ..
            }) = pending.pop_if(|p| p.prec >= floor)
            {
                self.expr_height.binary(height, span)?;
                origin = start;
                if next.is_some() || !pending.is_empty() {
                    if let (Some(t), Some(mark)) = (&mut self.tracking, origin) {
                        t.group(mark, self.pos);
                    }
                }
                right = Expr {
                    kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
                    span,
                };
            }
            let Some((op, prec)) = next else {
                return Ok(right);
            };
            let span = self.advance().span;
            let height = std::mem::take(&mut self.expr_height);
            pending.push(PendingOp {
                left: right,
                origin,
                op,
                prec,
                height,
                span,
            });
            origin = self.operand();
            self.start_node();
            right = self.parse_cast()?;
            self.finish_node();
        }
    }

    fn parse_cast(&mut self) -> Result<Expr, String> {
        let expr = self.parse_unary()?;
        self.parse_cast_tail(expr)
    }

    fn parse_cast_tail(&mut self, mut expr: Expr) -> Result<Expr, String> {
        let mut count = 0usize;
        while self.peek_contextual("as")
            && matches!(
                self.peek_next().map(|t| &t.kind),
                Some(TokenKind::Ident(_) | TokenKind::I64 | TokenKind::Bool)
            )
        {
            let span = self.advance().span;
            count += 1;
            self.check_chain(count, "cast chain", span)?;
            if matches!(&self.peek().kind, TokenKind::Ident(name) if self.is_opaque_type(name)) {
                let (first, first_span) = self.expect_ident()?;
                reject_reserved_ident(&first, first_span)?;
                let target = self.finish_qualified_ident(first)?;
                self.expr_height.extend(1, 1, span)?;
                expr = Expr {
                    kind: ExprKind::Cast(Box::new(expr), Type::Struct(target)),
                    span,
                };
                continue;
            }
            let (ty, refinement) = self.parse_type_with_refinement()?;
            if refinement.is_some() || !(ty.is_numeric() || matches!(ty, Type::TypeParam(_))) {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: cast target must be an unrefined numeric type, found '{}'",
                    span.line,
                    span.col,
                    display_type(&ty)
                ));
            }
            self.expr_height.extend(1, 1, span)?;
            expr = Expr {
                kind: ExprKind::Cast(Box::new(expr), ty),
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        let mut ops = Vec::new();
        let min = self.parse_unary_ops(&mut ops)?;
        let added = ops.len();
        let expr = match min {
            Some(span) => {
                self.expr_height.has_child = true;
                Expr {
                    kind: ExprKind::Int(i64::MIN),
                    span,
                }
            }
            None => {
                self.depth += added;
                let res = self.parse_postfix();
                self.depth -= added;
                res?
            }
        };
        self.expr_height.extend(added, added, expr.span)?;
        Ok(apply_unary(ops, expr))
    }

    fn parse_unary_ops(&mut self, ops: &mut Vec<(UnOp, Span)>) -> Result<Option<Span>, String> {
        loop {
            let op = match self.peek().kind {
                TokenKind::Minus => UnOp::Neg,
                TokenKind::Bang => UnOp::Not,
                _ => return Ok(None),
            };
            let span = self.advance().span;
            if op == UnOp::Neg && self.peek().kind == TokenKind::IntMinMag {
                self.advance();
                return Ok(Some(span));
            }
            self.check_chain(ops.len() + 1, "unary operator nesting", span)?;
            ops.push((op, span));
        }
    }

    fn has_control_postfix(&self) -> bool {
        self.peek().kind == TokenKind::Question
            || (self.peek().kind == TokenKind::Dot
                && matches!(self.kind_at(self.pos + 1), Some(TokenKind::Int(_))))
    }

    fn parse_control_tail(&mut self, expr: Expr) -> Result<Expr, String> {
        let value = self.parse_postfix_tail(expr, 0)?;
        let value = self.parse_cast_tail(value)?;
        let left = self.parse_binop_tail(value, None)?;
        self.parse_implies_tail(left)
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let expr = self.parse_primary()?;
        self.parse_postfix_tail(expr, 0)
    }

    fn parse_postfix_tail(&mut self, mut expr: Expr, mut count: usize) -> Result<Expr, String> {
        loop {
            if self.peek().kind == TokenKind::LBracket {
                let span = self.advance().span;
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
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
                self.check_chain(count, "postfix expression", span)?;
                let numeric = matches!(self.peek().kind, TokenKind::Int(_));
                let (field, _) = self.field_name()?;
                if numeric && matches!(self.peek().kind, TokenKind::LParen | TokenKind::ColonColon)
                {
                    self.record_failure(span);
                    return Err(format!(
                        "line {}:{}: tuple index is not a method name",
                        span.line, span.col
                    ));
                }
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
                self.start_node();
                let span = self.advance().span;
                self.finish_node();
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
                expr = Expr {
                    kind: ExprKind::Try(Box::new(expr)),
                    span,
                };
            } else {
                break;
            }
            self.expr_height.extend(1, 1, expr.span)?;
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
        let siblings = std::mem::take(&mut self.expr_height);
        let res = self.parse_primary_inner();
        self.leave_depth();
        let expr = res?;
        if self.expr_height.has_child {
            self.expr_height.extend(1, 1, start_span)?;
        }
        self.expr_height.has_child = true;
        self.expr_height.merge(siblings);
        Ok(expr)
    }

    fn parse_primary_inner(&mut self) -> Result<Expr, String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::LParen => self.parse_paren(tok.span),
            TokenKind::LBracket => self.parse_array_lit(tok.span),
            TokenKind::Dot => self.parse_contextual_variant(tok.span),
            TokenKind::If => self.parse_if_expr(tok),
            TokenKind::Match => self.parse_match_expr(tok.span),
            TokenKind::New => self.parse_new_resource(tok.span),
            TokenKind::Pipe | TokenKind::OrOr => self.parse_closure(tok.span, false, tok.kind),
            TokenKind::Ident(name) if name == "move" && self.closure_ahead() => {
                let open = self.advance();
                self.parse_closure(tok.span, true, open.kind)
            }
            TokenKind::Ident(name)
                if matches!(name.as_str(), "forall" | "exists")
                    && matches!(self.peek().kind, TokenKind::Ident(_)) =>
            {
                self.parse_quantifier(name == "forall", tok.span)
            }
            TokenKind::Ident(name) => self.parse_path(name, tok.span),
            TokenKind::Ret if self.in_postcondition => Ok(Expr {
                kind: ExprKind::Var("ret".to_string()),
                span: tok.span,
            }),
            _ => {
                let span = tok.span;
                literal(tok).inspect_err(|_| self.record_failure(span))
            }
        }
    }

    fn parse_quantifier(&mut self, forall: bool, span: Span) -> Result<Expr, String> {
        let (binder, site) = self.expect_ident()?;
        reject_reserved_ident(&binder, site)?;
        self.expect(TokenKind::In)?;
        let lower = Box::new(self.parse_expr_no_struct()?);
        let inclusive = self.peek().kind == TokenKind::DotDotEq;
        self.expect(if inclusive {
            TokenKind::DotDotEq
        } else {
            TokenKind::DotDot
        })?;
        let saved = std::mem::replace(&mut self.allow_implies, false);
        let upper = self.parse_expr_no_struct();
        self.allow_implies = saved;
        let upper = Box::new(upper?);
        self.expect(TokenKind::FatArrow)?;
        let body = Box::new(self.with_move_binding(binder == "move", Self::parse_expr)?);
        Ok(Expr {
            kind: ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            },
            span,
        })
    }

    fn parse_paren(&mut self, span: Span) -> Result<Expr, String> {
        if self.peek().kind == TokenKind::RParen {
            self.advance();
            return Ok(Expr {
                kind: ExprKind::Unit,
                span,
            });
        }
        let start = self.pos;
        let inner = self.parse_expr_allow_struct()?;
        if self.peek().kind == TokenKind::Comma {
            return self.tuple_tail(inner, span);
        }
        self.expect_close(TokenKind::RParen, self.pos == start + 1)?;
        Ok(inner)
    }

    fn parse_array_lit(&mut self, span: Span) -> Result<Expr, String> {
        if self.peek().kind == TokenKind::RBracket {
            self.advance();
            return Ok(Expr {
                kind: ExprKind::ArrayLit(Vec::new()),
                span,
            });
        }
        let start = self.pos;
        let first = self.parse_expr_allow_struct()?;
        if self.peek().kind == TokenKind::Semi {
            self.advance();
            let len_tok = self.advance();
            let kind = match len_tok.kind {
                TokenKind::Int(v) if v >= 0 => ExprKind::ArrayRepeat(Box::new(first), v as usize),
                TokenKind::Ident(const_name) => {
                    let full_name = self.finish_qualified_ident(const_name)?;
                    if let Some(&v) = self.local_consts.get(&full_name) {
                        if v < 0 {
                            self.record_failure(len_tok.span);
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
                    self.record_failure(len_tok.span);
                    return Err(format!(
                        "line {}:{}: expected non-negative integer or const identifier in array repeat literal",
                        len_tok.span.line, len_tok.span.col
                    ));
                }
            };
            self.expect(TokenKind::RBracket)?;
            return Ok(Expr { kind, span });
        }
        let mut elems = vec![first];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            if self.peek().kind == TokenKind::RBracket {
                break;
            }
            elems.push(self.parse_expr_allow_struct()?);
        }
        self.expect_close(TokenKind::RBracket, self.pos == start + 1)?;
        Ok(Expr {
            kind: ExprKind::ArrayLit(elems),
            span,
        })
    }

    fn parse_new_resource(&mut self, span: Span) -> Result<Expr, String> {
        let (first, _) = self.expect_ident()?;
        let name = self.finish_qualified_ident(first)?;
        self.expect(TokenKind::At)?;
        let (state, _) = self.expect_ident()?;
        Ok(Expr {
            kind: ExprKind::NewResource { name, state },
            span,
        })
    }

    fn parse_path_head(&mut self, name: String) -> Result<(Vec<String>, Vec<Type>, usize), String> {
        let mut segments = vec![if name == "Self" {
            if let Some(ref self_ty) = self.self_ty {
                match self_ty {
                    Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => n.clone(),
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
        Ok((segments, type_args, generic_at))
    }

    fn parse_path(&mut self, name: String, span: Span) -> Result<Expr, String> {
        reject_reserved_ident(&name, span)?;
        let (mut segments, type_args, generic_at) = self.parse_path_head(name)?;
        if !type_args.is_empty() {
            return self.finish_generic_path(segments, type_args, generic_at, span);
        }
        if segments.len() > 1 {
            return self.parse_qualified_path(segments, span);
        }
        let name = segments.remove(0);
        if self.allow_struct_lit
            && (self.struct_names.contains(&name) || self.opaque_names)
            && self.peek().kind == TokenKind::LBrace
        {
            return self.parse_struct_lit(name, Vec::new(), span);
        }
        if self.peek().kind == TokenKind::Dot
            && !matches!(self.kind_at(self.pos + 1), Some(TokenKind::Int(_)))
            && (is_builtin_ns(&name) || self.intrinsic_call_ahead(&name))
        {
            return self.parse_intrinsic_path(name, span);
        }
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: name,
                    args,
                    type_args: Vec::new(),
                },
                span,
            });
        }
        if matches!(name.as_str(), "iface" | "impl" | "drop" | "extern") {
            self.record_failure(span);
            return Err(expected_expression(span, TokenKind::Ident(name)));
        }
        Ok(Expr {
            kind: ExprKind::Var(name),
            span,
        })
    }

    fn parse_qualified_path(
        &mut self,
        mut segments: Vec<String>,
        span: Span,
    ) -> Result<Expr, String> {
        let full_path = segments.join("::");
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            if !args.is_empty() {
                let variant_seg = segments.last().unwrap();
                let type_seg = &segments[segments.len() - 2];
                let enum_path = segments[..segments.len() - 1].join("::");
                let is_known_enum = self.enum_names.contains(&enum_path);
                let looks_like_enum = starts_with_ascii_upper(type_seg)
                    && starts_with_ascii_upper(variant_seg)
                    && !self.struct_names.contains(&enum_path);
                let declared = self
                    .variant_names
                    .get(&enum_path)
                    .is_some_and(|names| names.contains(variant_seg));
                if declared
                    || looks_like_enum
                    || (is_known_enum && (args.len() == 1 || starts_with_ascii_upper(variant_seg)))
                {
                    let variant = segments.pop().unwrap();
                    let enum_name = segments.join("::");
                    let payload = self.payload_expr(args, span)?;
                    return Ok(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name,
                            variant,
                            payload: Some(Box::new(payload)),
                            type_args: Vec::new(),
                        },
                        span,
                    });
                }
            }
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: full_path,
                    args,
                    type_args: Vec::new(),
                },
                span,
            });
        }
        if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
            return self.parse_struct_lit(full_path, Vec::new(), span);
        }
        let variant = segments.pop().unwrap();
        let enum_name = segments.join("::");
        Ok(Expr {
            kind: ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                type_args: Vec::new(),
            },
            span,
        })
    }

    fn parse_intrinsic_path(&mut self, name: String, span: Span) -> Result<Expr, String> {
        let mut type_args = Vec::new();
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
                self.record_failure(sep.span);
                return Err(format!(
                    "line {}:{}: unexpected `::` after '{}' (type arguments are only accepted on `mem.*` intrinsics)",
                    sep.span.line, sep.span.col, full
                ));
            }
            type_args = self.parse_type_args()?;
            if self.peek().kind != TokenKind::LParen {
                self.record_failure(sep.span);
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
                span,
            });
        }
        Ok(Expr {
            kind: ExprKind::Var(full),
            span,
        })
    }

    #[inline(never)]
    fn parse_contextual_variant(&mut self, span: Span) -> Result<Expr, String> {
        let (variant, _) = self.expect_ident()?;
        let payload = if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            Some(Box::new(self.payload_expr(args, span)?))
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

    fn parse_value_subject(&mut self, keyword: Token) -> Result<Expr, String> {
        let binary_only = self.peek().kind != TokenKind::Minus && self.peek_binop().is_some();
        if binary_only
            || matches!(
                self.peek().kind,
                TokenKind::Semi
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::FatArrow
                    | TokenKind::Iff
                    | TokenKind::Eof
            )
        {
            self.record_failure(keyword.span);
            return Err(expected_expression(keyword.span, keyword.kind));
        }
        self.parse_expr_no_struct()
    }

    #[inline(never)]
    fn parse_if_expr(&mut self, keyword: Token) -> Result<Expr, String> {
        let span = keyword.span;
        let cond = self.parse_value_subject(keyword)?;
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
        let (scrutinee, arms, _) = self.parse_match_expr_arms()?;
        Ok(Expr {
            kind: ExprKind::MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span,
        })
    }

    fn intrinsic_call_ahead(&self, name: &str) -> bool {
        (matches!(name, "thread" | "atomic" | "sync" | "rt")
            || (name == "fmt"
                && matches!(self.kind_at(self.pos + 1),Some(TokenKind::Ident(s)) if s == "float_byte")))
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
                self.record_failure(span);
                return Err(error("expected one variant name after generic arguments"));
            }
            let last_seg = segments.last().unwrap().clone();
            let declared = self
                .variant_names
                .get(&segments[..generic_at].join("::"))
                .is_some_and(|names| names.contains(&last_seg));
            if !declared
                && !starts_with_ascii_upper(&last_seg)
                && self.peek().kind == TokenKind::LParen
            {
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
                let args = self.parse_call_args()?;
                Some(Box::new(self.payload_expr(args, span)?))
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
        self.record_failure(span);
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

fn apply_unary(ops: Vec<(UnOp, Span)>, expr: Expr) -> Expr {
    ops.into_iter().rev().fold(expr, |x, (op, span)| Expr {
        kind: ExprKind::UnOp(op, Box::new(x)),
        span,
    })
}

fn expected_expression(span: Span, found: TokenKind) -> String {
    format!(
        "line {}:{}: expected expression, found {found}",
        span.line, span.col
    )
}

fn literal(tok: Token) -> Result<Expr, String> {
    match tok.kind {
        TokenKind::Int(n) => Ok(Expr {
            kind: ExprKind::Int(n),
            span: tok.span,
        }),
        TokenKind::IntMinMag => Err(format!(
            "line {}:{}: integer literal 9223372036854775808 exceeds i64::MAX (only valid with unary '-')",
            tok.span.line, tok.span.col
        )),
        TokenKind::WideMagnitude(n) => Err(format!(
            "line {}:{}: integer literal '{}' exceeds i64 range",
            tok.span.line, tok.span.col, n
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
        other => Err(expected_expression(tok.span, other)),
    }
}

fn block_always_diverges(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty() => {
                if block_always_diverges(then_body) && block_always_diverges(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| block_always_diverges(&a.body)) =>
            {
                return true;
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
                let c = std::mem::replace(
                    cond,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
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
                && arms
                    .iter()
                    .all(|a| block_produces_value_or_diverges(&a.body))
                && arms.iter().any(|a| has_val(&a.body))
            {
                let s = std::mem::replace(
                    scrutinee,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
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

fn length_const(value: &ExprKind) -> Option<i64> {
    match value {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Cast(inner, _) => length_const(&inner.kind),
        _ => None,
    }
}

fn check_type_size(ty: &Type, name: &str, span: Span) -> Result<(), String> {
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

fn has_named_array(ty: &Type) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if matches!(cur, Type::NamedArray(..)) {
            return true;
        }
        stack.extend(type_children(cur));
    }
    false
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

fn reject_reserved_ident(name: &str, span: Span) -> Result<(), String> {
    let rule = if name.starts_with("__") {
        "starts with `__`, which is reserved for compiler-generated names"
    } else if name.contains("__word_tuple") || name.contains("__word_unpack") {
        "uses a reserved tuple identifier"
    } else if ["__i_", "__m_", "__a_", "__g_"]
        .iter()
        .any(|marker| name.contains(marker))
    {
        "uses reserved compiler mangling marker (`__i_`/`__m_`/`__a_`/`__g_`)"
    } else {
        return Ok(());
    };
    Err(format!(
        "line {}:{}: E_RESERVED_IDENT: identifier '{}' {}",
        span.line, span.col, name, rule
    ))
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

fn folded_float(v: f64, ty: &Type) -> Option<ExprKind> {
    let value = if *ty == Type::F32 {
        (v as f32) as f64
    } else {
        v
    };
    value.is_finite().then(|| ExprKind::Float(value.to_bits()))
}

struct Folded {
    value: ExprKind,
    float: Option<Type>,
}

fn eval_float_binary(op: BinOp, a: f64, b: f64, ty: &Type) -> Option<ExprKind> {
    let arith = |wide: fn(f64, f64) -> f64, narrow: fn(f32, f32) -> f32| {
        let value = if *ty == Type::F32 {
            f64::from(narrow(a as f32, b as f32))
        } else {
            wide(a, b)
        };
        folded_float(value, ty)
    };
    match op {
        BinOp::Add => arith(|a, b| a + b, |a, b| a + b),
        BinOp::Sub => arith(|a, b| a - b, |a, b| a - b),
        BinOp::Mul => arith(|a, b| a * b, |a, b| a * b),
        BinOp::Div if b != 0.0 => arith(|a, b| a / b, |a, b| a / b),
        BinOp::Eq => Some(ExprKind::Bool(a == b)),
        BinOp::Ne => Some(ExprKind::Bool(a != b)),
        BinOp::Lt => Some(ExprKind::Bool(a < b)),
        BinOp::Le => Some(ExprKind::Bool(a <= b)),
        BinOp::Gt => Some(ExprKind::Bool(a > b)),
        BinOp::Ge => Some(ExprKind::Bool(a >= b)),
        _ => None,
    }
}

fn eval_const_binary(op: BinOp, l: Folded, r: Folded) -> Option<Folded> {
    let ty = match (l.float, r.float) {
        (Some(a), Some(b)) => Some(if a == b { a } else { Type::F64 }),
        (a, b) => a.or(b),
    };
    if let (ExprKind::Float(a), ExprKind::Float(b)) = (&l.value, &r.value) {
        let common = ty.clone().unwrap_or(Type::F64);
        let operand = |bits: u64| match folded_float(f64::from_bits(bits), &common)? {
            ExprKind::Float(bits) => Some(f64::from_bits(bits)),
            _ => None,
        };
        let value = eval_float_binary(op, operand(*a)?, operand(*b)?, &common)?;
        return Some(Folded { value, float: ty });
    }
    let value = eval_exact_binary(op, l.value, r.value)?;
    Some(Folded { value, float: None })
}

fn eval_exact_binary(op: BinOp, l: ExprKind, r: ExprKind) -> Option<ExprKind> {
    match (l, r) {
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
        _ => None,
    }
}

fn combine_refinement(prev: Option<Expr>, pred: Expr) -> Result<Expr, String> {
    let Some(prev) = prev else { return Ok(pred) };
    let mut expr = Expr {
        span: pred.span,
        kind: ExprKind::BinOp(BinOp::And, Box::new(prev), Box::new(pred)),
    };
    check_refinement(&mut expr, None, false).map_err(|e| e.message)?;
    Ok(expr)
}

fn const_ref_name(kind: &ExprKind) -> Option<Cow<'_, str>> {
    match kind {
        ExprKind::Var(name) => Some(Cow::Borrowed(name)),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(Cow::Owned(format!("{enum_name}::{variant}"))),
        _ => None,
    }
}

fn check_refinement(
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
