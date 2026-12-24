use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use word_ast::ast::ExprKind;
use word_parse::lexer::{self, Token, TokenKind};
use word_parse::parser::Parser;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Part {
    lead: String,
    code: String,
}

impl Part {
    fn text(&self) -> String {
        format!("{}{}", self.lead, self.code)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Item {
    part: Part,
    home: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Shell {
    open: Part,
    close: Part,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Slot {
    Item(String),
    Shell(String),
}

#[derive(Debug, Default)]
struct Document {
    preamble: String,
    order: Vec<Slot>,
    items: BTreeMap<String, Item>,
    shells: BTreeMap<String, Shell>,
    members: BTreeMap<String, Vec<String>>,
    trailer: String,
}

#[derive(Default)]
struct External {
    types: HashSet<String>,
    consts: Vec<String>,
}

impl External {
    fn imported(tokens: &[Token]) -> Self {
        let mut external = Self::default();
        let mut in_use = false;
        for (index, token) in tokens.iter().enumerate() {
            match &token.kind {
                TokenKind::Use => in_use = true,
                TokenKind::Ident(name) if in_use => {
                    let segment = tokens.get(index + 1).is_some_and(|t| t.kind == TokenKind::ColonColon);
                    if !segment {
                        external.declare(name);
                    }
                    in_use = tokens[..index]
                        .iter()
                        .rev()
                        .take_while(|t| t.kind != TokenKind::Use)
                        .any(|t| t.kind == TokenKind::LBrace)
                        && tokens.get(index + 1).is_some_and(|t| t.kind != TokenKind::RBrace);
                }
                TokenKind::Star if in_use => in_use = false,
                _ => {}
            }
        }
        external
    }

    fn declare(&mut self, name: &str) {
        if !name.starts_with(|c: char| c.is_ascii_uppercase()) {
            return;
        }
        if name.chars().any(|c| c.is_ascii_lowercase()) {
            self.types.insert(name.to_string());
        } else {
            self.consts.push(name.to_string());
        }
    }

    fn mentioned(tokens: &[Token]) -> Self {
        let mut external = Self::imported(tokens);
        for token in tokens {
            if let TokenKind::Ident(name) = &token.kind {
                if name.chars().any(|c| c.is_ascii_lowercase()) {
                    external.declare(name);
                }
            }
        }
        external
    }

    fn parser(&self, tokens: Vec<Token>) -> Parser {
        let mut parser = Parser::with_known_types_and_file(
            tokens,
            HashMap::new(),
            self.types.clone(),
            HashSet::new(),
            0,
        );
        parser.bind_module_consts(self.consts.iter().map(|name| (name.clone(), ExprKind::Int(1))));
        parser
    }
}

struct Source<'a> {
    text: &'a str,
    tokens: Vec<Token>,
    offsets: Vec<usize>,
    depths: Vec<usize>,
    lines: Vec<usize>,
    external: External,
}

impl<'a> Source<'a> {
    fn new(text: &'a str) -> Option<Self> {
        let tokens = lexer::tokenize(text).ok()?;
        let lines: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let offsets = tokens
            .iter()
            .map(|t| {
                if t.kind == TokenKind::Eof {
                    return text.len();
                }
                let start = lines.get(t.span.line - 1).copied().unwrap_or(text.len());
                text[start..]
                    .char_indices()
                    .nth(t.span.col - 1)
                    .map_or(text.len(), |(i, _)| start + i)
            })
            .collect();
        let mut depth = 0usize;
        let depths = tokens
            .iter()
            .map(|t| match t.kind {
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => {
                    depth += 1;
                    depth - 1
                }
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => {
                    depth = depth.saturating_sub(1);
                    depth
                }
                _ => depth,
            })
            .collect();
        let mut source = Self { text, tokens, offsets, depths, lines, external: External::default() };
        if !source.parses(&[]) {
            source.external = External::imported(&source.tokens);
            if !source.parses(&[]) {
                source.external = External::mentioned(&source.tokens);
                if !source.parses(&[]) {
                    return None;
                }
            }
        }
        Some(source)
    }

    fn parses(&self, boundaries: &[usize]) -> bool {
        let mut tokens = Vec::with_capacity(self.tokens.len() + 2 * boundaries.len());
        let mut next = boundaries.iter().peekable();
        for (i, token) in self.tokens.iter().enumerate() {
            if next.next_if_eq(&&i).is_some() {
                for kind in [TokenKind::Import, TokenKind::Str(String::new())] {
                    tokens.push(Token { kind, span: token.span });
                }
            }
            tokens.push(token.clone());
        }
        self.external.parser(tokens).parse_program_raw().is_ok()
    }

    fn boundaries(&self, candidates: &[usize]) -> Vec<usize> {
        if candidates.is_empty() || self.parses(candidates) {
            return candidates.to_vec();
        }
        if candidates.len() == 1 {
            return Vec::new();
        }
        let (left, right) = candidates.split_at(candidates.len() / 2);
        let mut found = self.boundaries(left);
        found.extend(self.boundaries(right));
        found
    }

    fn item_starts(&self) -> Vec<usize> {
        let candidates: Vec<usize> = (0..self.tokens.len())
            .filter(|&i| self.depths[i] == 0 && (i == 0 || self.tokens[i - 1].kind != TokenKind::Pub))
            .filter(|&i| match &self.tokens[i].kind {
                TokenKind::Import
                | TokenKind::Use
                | TokenKind::Pub
                | TokenKind::Const
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Fn
                | TokenKind::Type
                | TokenKind::Resource => true,
                TokenKind::Ident(word) => matches!(word.as_str(), "opaque" | "extern" | "drop" | "iface" | "impl"),
                _ => false,
            })
            .collect();
        self.boundaries(&candidates)
    }

    fn line_of(&self, offset: usize) -> usize {
        self.lines.partition_point(|&start| start <= offset) - 1
    }

    fn line(&self, index: usize) -> &'a str {
        let end = self.lines.get(index + 1).copied().unwrap_or(self.text.len());
        &self.text[self.lines[index]..end]
    }

    fn split_before(&self, token: usize) -> (usize, usize) {
        let offset = self.offsets[token];
        let line = self.line_of(offset);
        let line_start = self.lines[line];
        if !self.text[line_start..offset].trim().is_empty() {
            return (offset, offset);
        }
        let floor = token
            .checked_sub(1)
            .map_or(0, |previous| self.line_of(self.offsets[previous]) + 1);
        let mut first = line;
        while first > floor {
            let above = self.line(first - 1);
            let trimmed = above.trim();
            if above.contains("\"\"\"") || !(trimmed.is_empty() || trimmed.starts_with("//")) {
                break;
            }
            first -= 1;
        }
        (self.lines[first], line_start)
    }

    fn part(&self, start: usize, code: usize, end: usize) -> Part {
        Part {
            lead: self.text[start..code].to_string(),
            code: self.text[code..end].to_string(),
        }
    }

    fn name_after(&self, token: usize) -> String {
        match self.tokens.get(token + 1).map(|t| &t.kind) {
            Some(TokenKind::Ident(name)) => name.clone(),
            _ => String::new(),
        }
    }
}

fn unique<V>(map: &BTreeMap<String, V>, key: String) -> String {
    if !map.contains_key(&key) {
        return key;
    }
    (2..)
        .map(|n| format!("{}#{}", key, n))
        .find(|k| !map.contains_key(k))
        .unwrap_or(key)
}

impl Document {
    fn opaque(text: &str) -> Self {
        let mut doc = Self::default();
        if !text.is_empty() {
            let part = Part { lead: String::new(), code: text.to_string() };
            doc.order.push(Slot::Item("<file>".to_string()));
            doc.items.insert("<file>".to_string(), Item { part, home: None });
        }
        doc
    }

    fn parse(text: &str) -> Option<Self> {
        let source = Source::new(text)?;
        let starts = source.item_starts();
        let mut doc = Self::default();
        let eof = source.tokens.len() - 1;
        if starts.is_empty() {
            doc.preamble = text.to_string();
            return Some(doc);
        }
        let last = eof - 1;
        let multiline = matches!(&source.tokens[last].kind, TokenKind::Str(s) if s.contains('\n'));
        let end_of_code = if multiline {
            text.len()
        } else {
            let line = source.line_of(source.offsets[last]);
            source.lines.get(line + 1).copied().unwrap_or(text.len())
        };
        doc.trailer = text[end_of_code..].to_string();
        let splits: Vec<(usize, usize)> = starts.iter().map(|&t| source.split_before(t)).collect();
        for (index, &token) in starts.iter().enumerate() {
            let (mut begin, code) = splits[index];
            let end_token = starts.get(index + 1).copied().unwrap_or(eof);
            let end = splits.get(index + 1).map_or(end_of_code, |s| s.0);
            if index == 0 {
                let head = &text[..code];
                let cut = head
                    .split_inclusive('\n')
                    .scan(0, |at, line| {
                        *at += line.len();
                        Some((*at, line.trim().is_empty()))
                    })
                    .filter_map(|(at, blank)| blank.then_some(at))
                    .last()
                    .unwrap_or(0);
                doc.preamble = text[..cut].to_string();
                begin = cut;
            }
            doc.add(&source, token, end_token, (begin, code, end));
        }
        Some(doc)
    }

    fn push_item(&mut self, key: String, part: Part, home: Option<&str>) {
        let key = unique(&self.items, key);
        match home {
            Some(shell) => self.members.entry(shell.to_string()).or_default().push(key.clone()),
            None => self.order.push(Slot::Item(key.clone())),
        }
        let home = home.map(str::to_string);
        self.items.insert(key, Item { part, home });
    }

    fn add(&mut self, source: &Source, token: usize, end_token: usize, span: (usize, usize, usize)) {
        let (begin, code, end) = span;
        let mut at = token;
        while source.tokens[at].kind == TokenKind::Pub
            || matches!(&source.tokens[at].kind, TokenKind::Ident(w) if w == "opaque")
        {
            at += 1;
        }
        let part = source.part(begin, code, end);
        let normalized = || {
            let code = part.code.trim().trim_end_matches(';');
            code.split_whitespace().collect::<Vec<_>>().join(" ")
        };
        let key = match &source.tokens[at].kind {
            TokenKind::Import | TokenKind::Use => format!("header:{}", normalized()),
            TokenKind::Const => format!("const:{}", source.name_after(at)),
            TokenKind::Struct => format!("struct:{}", source.name_after(at)),
            TokenKind::Enum => format!("enum:{}", source.name_after(at)),
            TokenKind::Fn => format!("fn:{}", source.name_after(at)),
            TokenKind::Type => format!("type:{}", source.name_after(at)),
            TokenKind::Resource => format!("resource:{}", source.name_after(at)),
            TokenKind::Ident(word) if word == "extern" => {
                if source.tokens[at + 2].kind == TokenKind::LBrace {
                    return self.add_shell(source, at, end_token, span, None);
                }
                let definition = source.tokens[end_token - 1].kind == TokenKind::RBrace;
                let kind = if definition { "fn" } else { "extern" };
                format!("{}:{}", kind, source.name_after(at + 2))
            }
            TokenKind::Ident(word) if word == "impl" => {
                let brace = (at..end_token)
                    .find(|&i| source.depths[i] == 0 && source.tokens[i].kind == TokenKind::LBrace)
                    .unwrap_or(at);
                let header = source.text[source.offsets[at]..source.offsets[brace]]
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ");
                return self.add_shell(source, at, end_token, span, Some(header));
            }
            TokenKind::Ident(word) => format!("{}:{}", word, source.name_after(at)),
            _ => format!("other:{}", normalized()),
        };
        self.push_item(key, part, None);
    }

    fn add_shell(
        &mut self,
        source: &Source,
        at: usize,
        end_token: usize,
        span: (usize, usize, usize),
        header: Option<String>,
    ) {
        let (begin, code, end) = span;
        let name = header.as_deref().unwrap_or("extern");
        let shell = (0..)
            .map(|n| format!("shell:{}#{}", name, n))
            .find(|k| !self.shells.contains_key(k))
            .unwrap_or_default();
        let close = (at..end_token)
            .rev()
            .find(|&i| source.depths[i] == 0 && source.tokens[i].kind == TokenKind::RBrace)
            .unwrap_or(end_token - 1);
        let starts: Vec<usize> = (at..close)
            .filter(|&i| source.depths[i] == 1)
            .filter(|&i| match source.tokens[i].kind {
                TokenKind::Pub => true,
                TokenKind::Fn => source.tokens[i - 1].kind != TokenKind::Pub,
                _ => false,
            })
            .collect();
        let splits: Vec<(usize, usize)> = starts
            .iter()
            .chain([&close])
            .map(|&t| source.split_before(t))
            .collect();
        let open_end = splits[0].0;
        let (close_begin, close_code) = splits[starts.len()];
        self.shells.insert(
            shell.clone(),
            Shell {
                open: source.part(begin, code, open_end),
                close: source.part(close_begin, close_code, end),
            },
        );
        self.order.push(Slot::Shell(shell.clone()));
        self.members.entry(shell.clone()).or_default();
        for (index, &token) in starts.iter().enumerate() {
            let fn_token = if source.tokens[token].kind == TokenKind::Pub { token + 1 } else { token };
            let method = source.name_after(fn_token);
            let key = match &header {
                Some(header) => format!("{}::{}", header, method),
                None => format!("extern:{}", method),
            };
            let (begin, code) = splits[index];
            self.push_item(key, source.part(begin, code, splits[index + 1].0), Some(&shell));
        }
    }
}

fn comment_norm(text: &str) -> String {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

fn code_norm(text: &str) -> String {
    text.trim().to_string()
}

fn merge_text(base: &str, a: &str, b: &str, norm: fn(&str) -> String) -> Option<String> {
    let (nb, na, nbb) = (norm(base), norm(a), norm(b));
    let pick = if na == nbb {
        if a != base { a } else { b }
    } else if na == nb {
        b
    } else if nbb == nb {
        a
    } else {
        return None;
    };
    Some(pick.to_string())
}

fn same_part(x: &Part, y: &Part) -> bool {
    comment_norm(&x.lead) == comment_norm(&y.lead) && code_norm(&x.code) == code_norm(&y.code)
}

fn merge_part(base: &Part, a: &Part, b: &Part) -> (Part, bool) {
    let lead = merge_text(&base.lead, &a.lead, &b.lead, comment_norm);
    let code = merge_text(&base.code, &a.code, &b.code, code_norm);
    let clean = lead.is_some() && code.is_some();
    let part = Part {
        lead: lead.unwrap_or_else(|| a.lead.clone()),
        code: code.unwrap_or_else(|| a.code.clone()),
    };
    (part, clean)
}

fn merge_presence<T: Clone>(
    base: Option<&T>,
    a: Option<&T>,
    b: Option<&T>,
    same: impl Fn(&T, &T) -> bool,
    both: impl Fn(Option<&T>, &T, &T) -> (T, bool),
) -> (Option<T>, bool) {
    match (base, a, b) {
        (_, Some(a), Some(b)) => {
            let (merged, clean) = both(base, a, b);
            (Some(merged), clean)
        }
        (None, Some(x), None) | (None, None, Some(x)) => (Some(x.clone()), true),
        (Some(base), Some(x), None) | (Some(base), None, Some(x)) => {
            if same(base, x) {
                (None, true)
            } else {
                (Some(x.clone()), false)
            }
        }
        (_, None, None) => (None, true),
    }
}

fn keys<'a, V>(docs: [&'a BTreeMap<String, V>; 3]) -> BTreeSet<&'a String> {
    docs.into_iter().flat_map(BTreeMap::keys).collect()
}

fn label(key: &str) -> String {
    key.strip_prefix("fn:").unwrap_or(key).to_string()
}

struct Writer {
    out: String,
    separate: bool,
}

impl Writer {
    fn push(&mut self, text: &str) {
        if text.is_empty() {
            return;
        }
        let mut text = text;
        if self.separate {
            text = strip_blank_lines(text);
            self.out.push('\n');
            self.separate = false;
        }
        let glued = |c: char| !c.is_whitespace();
        if self.out.chars().last().is_some_and(glued) && text.chars().next().is_some_and(glued) {
            self.out.push('\n');
        }
        self.out.push_str(text);
    }

    fn end_line(&mut self) {
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
    }

    fn insert_block(&mut self, text: &str) {
        self.separate = false;
        self.out.truncate(self.out.trim_end().len());
        if !self.out.is_empty() {
            self.out.push_str("\n\n");
        }
        self.out.push_str(strip_blank_lines(text));
        self.end_line();
        self.separate = true;
    }
}

fn strip_blank_lines(mut text: &str) -> &str {
    while let Some((line, rest)) = text.split_once('\n') {
        if !line.trim().is_empty() {
            break;
        }
        text = rest;
    }
    text
}

fn is_header(slot: &Slot) -> bool {
    matches!(slot, Slot::Item(k) if k.starts_with("header:"))
}

pub struct WordSourceMergeResult {
    pub merged: String,
    pub conflicts: Vec<String>,
}

pub fn three_way_merge_word_source(base_src: &str, a_src: &str, b_src: &str) -> WordSourceMergeResult {
    let parsed = (Document::parse(base_src), Document::parse(a_src), Document::parse(b_src));
    let (base, a, b) = match parsed {
        (Some(base), Some(a), Some(b)) => (base, a, b),
        _ => (Document::opaque(base_src), Document::opaque(a_src), Document::opaque(b_src)),
    };
    let mut conflicts = Vec::new();

    let mut items: BTreeMap<&str, Item> = BTreeMap::new();
    for key in keys([&base.items, &a.items, &b.items]) {
        let (merged, clean) = merge_presence(
            base.items.get(key),
            a.items.get(key),
            b.items.get(key),
            |x, y| same_part(&x.part, &y.part),
            |base, a, b| {
                let empty = Part::default();
                let (part, clean) = match base {
                    Some(base) => merge_part(&base.part, &a.part, &b.part),
                    None if code_norm(&a.part.code) == code_norm(&b.part.code) => {
                        merge_part(&Part { lead: empty.lead, code: a.part.code.clone() }, &a.part, &b.part)
                    }
                    None => (a.part.clone(), false),
                };
                let moved_by_a = base.map(|i| &i.home) != Some(&a.home);
                let home = if moved_by_a { a.home.clone() } else { b.home.clone() };
                (Item { part, home }, clean)
            },
        );
        if !clean {
            conflicts.push(label(key));
        }
        if let Some(item) = merged {
            items.insert(key, item);
        }
    }

    let mut shells: BTreeMap<&str, Shell> = BTreeMap::new();
    for key in keys([&base.shells, &a.shells, &b.shells]) {
        let (merged, clean) = merge_presence(
            base.shells.get(key),
            a.shells.get(key),
            b.shells.get(key),
            |x, y| same_part(&x.open, &y.open) && same_part(&x.close, &y.close),
            |base, a, b| {
                let fallback = Shell {
                    open: Part { lead: String::new(), code: a.open.code.clone() },
                    close: Part { lead: String::new(), code: a.close.code.clone() },
                };
                let base = base.unwrap_or(&fallback);
                let (open, open_clean) = merge_part(&base.open, &a.open, &b.open);
                let (close, close_clean) = merge_part(&base.close, &a.close, &b.close);
                (Shell { open, close }, open_clean && close_clean)
            },
        );
        if !clean {
            conflicts.push(label(key));
        }
        if let Some(shell) = merged {
            shells.insert(key, shell);
        }
    }
    for home in items.values().filter_map(|i| i.home.as_deref()) {
        let found = [&a, &b, &base]
            .iter()
            .find_map(|d| d.shells.get_key_value(home));
        if let Some((key, shell)) = found {
            shells.entry(key).or_insert_with(|| shell.clone());
        }
    }

    let mut merge_outer = |base: &str, a: &str, b: &str, name: &str| {
        merge_text(base, a, b, comment_norm).unwrap_or_else(|| {
            conflicts.push(name.to_string());
            a.to_string()
        })
    };
    let preamble = merge_outer(&base.preamble, &a.preamble, &b.preamble, "<preamble>");
    let trailer = merge_outer(&base.trailer, &a.trailer, &b.trailer, "<trailer>");

    let survives = |slot: &Slot| match slot {
        Slot::Item(k) => items.get(k.as_str()).is_some_and(|i| i.home.is_none()),
        Slot::Shell(k) => shells.contains_key(k.as_str()),
    };
    let mut order: Vec<(Slot, bool)> = base
        .order
        .iter()
        .filter(|s| survives(s))
        .map(|s| (s.clone(), false))
        .collect();
    let after_headers =
        |order: &[(Slot, bool)]| order.iter().rposition(|(s, _)| is_header(s)).map_or(0, |i| i + 1);
    let mut declaration_cursor = None;
    for slot in a.order.iter().chain(&b.order) {
        if !survives(slot) || order.iter().any(|(s, _)| s == slot) {
            continue;
        }
        let appended = match slot {
            Slot::Shell(_) => true,
            Slot::Item(k) => k.starts_with("fn:") || k == "<file>",
        };
        if is_header(slot) {
            let at = after_headers(&order);
            order.insert(at, (slot.clone(), true));
            declaration_cursor = declaration_cursor.map(|c| c + usize::from(c >= at));
        } else if appended {
            order.push((slot.clone(), true));
        } else {
            let at = declaration_cursor.unwrap_or_else(|| after_headers(&order));
            order.insert(at, (slot.clone(), true));
            declaration_cursor = Some(at + 1);
        }
    }

    let mut writer = Writer { out: preamble, separate: false };
    for (slot, fresh) in &order {
        match slot {
            Slot::Item(k) => {
                let part = &items[k.as_str()].part;
                if !fresh {
                    writer.push(&part.text());
                } else if is_header(slot) {
                    writer.push(strip_blank_lines(&part.text()));
                    writer.end_line();
                } else {
                    writer.insert_block(&part.text());
                }
            }
            Slot::Shell(k) => {
                let shell = &shells[k.as_str()];
                let mut body: Vec<&String> = Vec::new();
                let mut fresh_members = BTreeSet::new();
                for (index, doc) in [&base, &a, &b].into_iter().enumerate() {
                    for member in doc.members.get(k).into_iter().flatten() {
                        let here = items
                            .get(member.as_str())
                            .is_some_and(|i| i.home.as_deref() == Some(k.as_str()));
                        if here && !body.contains(&member) {
                            body.push(member);
                            if index > 0 && !fresh {
                                fresh_members.insert(member);
                            }
                        }
                    }
                }
                if *fresh {
                    writer.insert_block(&shell.open.text());
                    writer.separate = false;
                } else {
                    writer.push(&shell.open.text());
                }
                for member in body {
                    let text = items[member.as_str()].part.text();
                    if *fresh || fresh_members.contains(member) {
                        writer.end_line();
                        writer.push(&text);
                        writer.end_line();
                    } else {
                        writer.push(&text);
                    }
                }
                writer.push(&shell.close.text());
                if *fresh {
                    writer.end_line();
                    writer.separate = true;
                }
            }
        }
    }
    writer.separate = false;
    writer.push(&trailer);
    WordSourceMergeResult { merged: writer.out, conflicts }
}

pub fn declarations(src: &str) -> BTreeMap<String, String> {
    Document::parse(src)
        .unwrap_or_else(|| Document::opaque(src))
        .items
        .into_iter()
        .map(|(key, item)| (key, code_norm(&item.part.code)))
        .collect()
}

#[cfg(test)]
mod tests;
