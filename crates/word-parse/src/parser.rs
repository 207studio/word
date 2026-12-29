use crate::copy::{
    copy_expr, copy_type, copy_types, display_type, fold_type, type_children, with_children,
};
use crate::for_loop::ForLoop;
use crate::lexer::{Token, TokenKind};
use crate::origins::{Operand, Tracking};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use word_ast::ast::*;

mod bindings;
mod closures;
mod formatting;
mod functions;
mod issue;
mod items;
mod operators;
mod primary;
mod ranges;
mod statements;
mod tuples;
mod types;

pub use bindings::fold_module_consts;
use bindings::{const_ref_name, length_const};
pub use issue::ParseIssue;
use primary::{expected_expression, starts_with_ascii_upper};
use statements::promote_tail_value_stmt;
use types::{
    check_refinement, check_type_size, combine_refinement, has_named_array, scan_generic_decls,
};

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
        (ExprKind::SpecInt(a), ExprKind::SpecInt(b)) => a == b,
        (ExprKind::Bool(a), ExprKind::Bool(b)) => a == b,
        (ExprKind::Float(a), ExprKind::Float(b)) => a == b,
        (ExprKind::Cast(a, from), ExprKind::Cast(b, to)) => {
            from == to && same_const(&a.kind, &b.kind)
        }
        _ => false,
    }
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
    generated_conflicts: Option<HashSet<String>>,
    expanded_pattern_tokens: usize,
    tuples: BTreeMap<usize, Span>,
    allow_struct_lit: bool,
    allow_implies: bool,
    in_postcondition: bool,
    in_predicate: bool,
    integer_return: Option<Type>,
    move_bound: bool,
    local_scopes: Vec<HashSet<String>>,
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
            generated_conflicts: None,
            expanded_pattern_tokens: 0,
            tuples: BTreeMap::new(),
            allow_struct_lit: true,
            allow_implies: true,
            in_postcondition: false,
            in_predicate: false,
            integer_return: None,
            move_bound: false,
            local_scopes: Vec::new(),
            self_ty: None,
            depth: 0,
            stmt_depth: 0,
            expr_height: ExprHeight::default(),
            not_type_lists: HashSet::new(),
            opaque_names: false,
        }
    }

    fn bind_local(&mut self, name: &str) {
        if let Some(scope) = self.local_scopes.last_mut() {
            scope.insert(name.to_owned());
        }
    }

    fn has_local(&self, name: &str) -> bool {
        self.local_scopes.iter().any(|scope| scope.contains(name))
    }

    fn with_local_bindings<T, I>(
        &mut self,
        names: I,
        f: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String>
    where
        I: IntoIterator<Item = String>,
    {
        let scope: HashSet<String> = names.into_iter().collect();
        let outer_move = self.move_bound;
        self.move_bound |= scope.contains("move");
        self.local_scopes.push(scope);
        let res = f(self);
        self.local_scopes.pop();
        self.move_bound = outer_move;
        res
    }

    fn internal_name(&mut self, role: &str) -> String {
        let name = format!("__{role}_{}", self.desugar_counter);
        self.desugar_counter += 1;
        name
    }

    fn fresh_local(&mut self, role: &str) -> String {
        let conflicts = self.generated_conflicts.get_or_insert_with(|| {
            self.tokens
                .iter()
                .filter_map(|token| match &token.kind {
                    TokenKind::Ident(name) if name.starts_with("word_local_") => Some(name.clone()),
                    _ => None,
                })
                .collect()
        });
        loop {
            let name = format!("word_local_{role}_{}", self.desugar_counter);
            self.desugar_counter += 1;
            if !conflicts.contains(&name) {
                return name;
            }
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

    fn eat_optional_semi(&mut self) {
        if self.peek().kind == TokenKind::Semi {
            self.advance();
        }
    }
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
