use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use word_parse::lexer::{Token, TokenKind};
use word_parse::parser::Parser;

use crate::scan::Scan;

const COMMENT: &str = "comment:";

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
    header: String,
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
    order: Vec<Slot>,
    items: BTreeMap<String, Item>,
    shells: BTreeMap<String, Shell>,
    members: BTreeMap<String, Vec<String>>,
    trailer: String,
}

struct Source<'a> {
    text: &'a str,
    tokens: Vec<Token>,
    spans: Vec<Range<usize>>,
    depths: Vec<usize>,
    lines: Vec<usize>,
}

impl<'a> Source<'a> {
    fn new(text: &'a str) -> Option<Self> {
        let Scan { tokens, spans, .. } = Scan::new(text).ok()?;
        let lines: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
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
        let source = Self {
            text,
            tokens,
            spans,
            depths,
            lines,
        };
        source.parses(&[]).then_some(source)
    }

    fn parses(&self, boundaries: &[usize]) -> bool {
        let mut tokens = Vec::with_capacity(self.tokens.len() + 2 * boundaries.len());
        let mut next = boundaries.iter().peekable();
        for (i, token) in self.tokens.iter().enumerate() {
            if next.next_if_eq(&&i).is_some() {
                for kind in [TokenKind::Import, TokenKind::Str(String::new())] {
                    tokens.push(Token {
                        kind,
                        span: token.span,
                    });
                }
            }
            tokens.push(token.clone());
        }
        Parser::new(tokens).parse_program_syntax().is_ok()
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

    fn proof_modifier(&self, at: usize) -> bool {
        matches!(&self.tokens[at].kind, TokenKind::Ident(name) if matches!(name.as_str(), "ghost" | "lemma"))
            && self
                .tokens
                .get(at + 1)
                .is_some_and(|t| t.kind == TokenKind::Fn)
    }

    fn item_starts(&self) -> Vec<usize> {
        let candidates: Vec<usize> = (0..self.tokens.len())
            .filter(|&i| {
                self.depths[i] == 0
                    && (i == 0
                        || (self.tokens[i - 1].kind != TokenKind::Pub
                            && !self.proof_modifier(i - 1)))
            })
            .filter(|&i| match &self.tokens[i].kind {
                TokenKind::Import
                | TokenKind::Use
                | TokenKind::Pub
                | TokenKind::Const
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Type
                | TokenKind::Resource => true,
                TokenKind::Fn => matches!(
                    self.tokens.get(i + 1).map(|t| &t.kind),
                    Some(TokenKind::Ident(_))
                ),
                TokenKind::Ident(word) => {
                    self.proof_modifier(i)
                        || matches!(
                            word.as_str(),
                            "opaque" | "extern" | "drop" | "iface" | "impl"
                        )
                }
                _ => false,
            })
            .collect();
        self.boundaries(&candidates)
    }

    fn line_of(&self, offset: usize) -> usize {
        self.lines.partition_point(|&start| start <= offset) - 1
    }

    fn after_line_of(&self, token: usize) -> usize {
        let line = self.line_of(self.spans[token].end.saturating_sub(1));
        self.lines.get(line + 1).copied().unwrap_or(self.text.len())
    }

    fn split_before(&self, token: usize) -> (usize, usize) {
        let offset = self.spans[token].start;
        let line_start = self.lines[self.line_of(offset)];
        let first = token
            .checked_sub(1)
            .map_or(0, |previous| self.after_line_of(previous));
        if first > line_start {
            (offset, offset)
        } else {
            (first, line_start)
        }
    }

    fn comments(&self, start: usize, end: usize, declaration_follows: bool) -> (Vec<Part>, usize) {
        let mut units = Vec::new();
        let (mut begin, mut at) = (start, start);
        let mut inside = false;
        for line in self.text[start..end].split_inclusive('\n') {
            let blank = line.trim().is_empty();
            if blank && inside {
                units.push(self.part(begin, at, at));
                begin = at;
            }
            inside = !blank;
            at += line.len();
        }
        if inside && !declaration_follows {
            units.push(self.part(begin, at, at));
            begin = at;
        }
        (units, begin)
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

fn word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn tight(tokens: &[Token], text: &str, spans: &[Range<usize>]) -> String {
    let mut out = String::new();
    for (token, span) in tokens.iter().zip(spans) {
        let joined = matches!(
            token.kind,
            TokenKind::Lt | TokenKind::Gt | TokenKind::Comma | TokenKind::ColonColon
        );
        if !joined && out.ends_with(|c| word_char(c) || matches!(c, '>' | ',')) {
            out.push(' ');
        }
        out.push_str(&text[span.clone()]);
    }
    out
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
            let part = Part {
                lead: String::new(),
                code: text.to_string(),
            };
            doc.order.push(Slot::Item("<file>".to_string()));
            doc.items
                .insert("<file>".to_string(), Item { part, home: None });
        }
        doc
    }

    fn parse(text: &str) -> Option<Self> {
        let source = Source::new(text)?;
        let starts = source.item_starts();
        let mut doc = Self::default();
        let eof = source.tokens.len() - 1;
        let end_of_code = eof
            .checked_sub(1)
            .map_or(0, |last| source.after_line_of(last));
        let splits: Vec<(usize, usize)> = starts.iter().map(|&t| source.split_before(t)).collect();
        for (index, &token) in starts.iter().enumerate() {
            let (begin, code) = splits[index];
            let end_token = starts.get(index + 1).copied().unwrap_or(eof);
            let end = splits.get(index + 1).map_or(end_of_code, |s| s.0);
            let begin = doc.push_comments(&source, (begin, code), true, None);
            doc.add(&source, token, end_token, (begin, code, end));
        }
        let trailer = if starts.is_empty() { 0 } else { end_of_code };
        let rest = doc.push_comments(&source, (trailer, text.len()), false, None);
        doc.trailer = text[rest..].to_string();
        Some(doc)
    }

    fn push_comments(
        &mut self,
        source: &Source,
        region: (usize, usize),
        declaration_follows: bool,
        home: Option<&str>,
    ) -> usize {
        let (units, rest) = source.comments(region.0, region.1, declaration_follows);
        for part in units {
            self.push_item(
                format!("{}{}", COMMENT, comment_norm(&part.lead)),
                part,
                home,
            );
        }
        rest
    }

    fn push_item(&mut self, key: String, part: Part, home: Option<&str>) {
        let key = unique(&self.items, key);
        match home {
            Some(shell) => self
                .members
                .entry(shell.to_string())
                .or_default()
                .push(key.clone()),
            None => self.order.push(Slot::Item(key.clone())),
        }
        let home = home.map(str::to_string);
        self.items.insert(key, Item { part, home });
    }

    fn add(
        &mut self,
        source: &Source,
        token: usize,
        end_token: usize,
        span: (usize, usize, usize),
    ) {
        let (begin, code, end) = span;
        let mut at = token;
        while source.tokens[at].kind == TokenKind::Pub
            || source.proof_modifier(at)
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
                let header = tight(
                    &source.tokens[at..brace],
                    source.text,
                    &source.spans[at..brace],
                );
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
        let shell = unique(&self.shells, format!("shell:{}", name));
        let close = (at..end_token)
            .rev()
            .find(|&i| source.depths[i] == 0 && source.tokens[i].kind == TokenKind::RBrace)
            .unwrap_or(end_token - 1);
        let starts: Vec<usize> = (at..close)
            .filter(|&i| source.depths[i] == 1)
            .filter(|&i| match source.tokens[i].kind {
                TokenKind::Pub => true,
                TokenKind::Fn => {
                    matches!(
                        source.tokens.get(i + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) && source.tokens[i - 1].kind != TokenKind::Pub
                        && !source.proof_modifier(i - 1)
                }
                _ if source.proof_modifier(i) => source.tokens[i - 1].kind != TokenKind::Pub,
                _ => false,
            })
            .collect();
        let splits: Vec<(usize, usize)> = starts
            .iter()
            .chain([&close])
            .map(|&t| source.split_before(t))
            .collect();
        let (close_begin, close_code) = splits[starts.len()];
        self.order.push(Slot::Shell(shell.clone()));
        self.members.entry(shell.clone()).or_default();
        for (index, &token) in starts.iter().enumerate() {
            let mut fn_token = if source.tokens[token].kind == TokenKind::Pub {
                token + 1
            } else {
                token
            };
            if source.proof_modifier(fn_token) {
                fn_token += 1;
            }
            let method = source.name_after(fn_token);
            let key = match &header {
                Some(header) => format!("{}::{}", header, method),
                None => format!("extern:{}", method),
            };
            let begin = self.push_comments(source, splits[index], true, Some(&shell));
            self.push_item(
                key,
                source.part(begin, splits[index].1, splits[index + 1].0),
                Some(&shell),
            );
        }
        let rest = self.push_comments(source, (close_begin, close_code), false, Some(&shell));
        self.shells.insert(
            shell,
            Shell {
                header: name.to_string(),
                open: source.part(begin, code, splits[0].0),
                close: source.part(rest, close_code, end),
            },
        );
    }

    fn renamed(self, names: &BTreeMap<String, String>) -> Self {
        let rename = |key: String| names.get(&key).cloned().unwrap_or(key);
        Self {
            order: self
                .order
                .into_iter()
                .map(|slot| match slot {
                    Slot::Item(key) => Slot::Item(rename(key)),
                    Slot::Shell(key) => Slot::Shell(rename(key)),
                })
                .collect(),
            items: self
                .items
                .into_iter()
                .map(|(key, item)| {
                    (
                        rename(key),
                        Item {
                            home: item.home.map(rename),
                            ..item
                        },
                    )
                })
                .collect(),
            shells: self
                .shells
                .into_iter()
                .map(|(key, shell)| (rename(key), shell))
                .collect(),
            members: self
                .members
                .into_iter()
                .map(|(key, members)| (rename(key), members.into_iter().map(rename).collect()))
                .collect(),
            trailer: self.trailer,
        }
    }

    fn shell_units(&self) -> Vec<ShellUnit> {
        let shells = self.order.iter().filter_map(|slot| match slot {
            Slot::Shell(key) => Some(key),
            Slot::Item(_) => None,
        });
        shells
            .map(|key| ShellUnit {
                key: key.clone(),
                header: self.shells[key].header.clone(),
                members: self.members[key]
                    .iter()
                    .filter(|k| !is_comment(k))
                    .cloned()
                    .collect(),
            })
            .collect()
    }

    fn comment_units(&self) -> Vec<CommentUnit> {
        let outer: Vec<&String> = self.order.iter().map(Slot::key).collect();
        let bodies = self
            .members
            .iter()
            .map(|(shell, keys)| (Some(shell), keys.iter().collect()));
        let mut units = Vec::new();
        for (home, keys) in bodies.chain([(None, outer)]) {
            let mut after: Option<&String> = None;
            let mut first = units.len();
            for key in keys {
                if is_comment(key) {
                    units.push(CommentUnit {
                        key: key.clone(),
                        text: comment_norm(&self.items[key].part.lead),
                        home: home.cloned(),
                        after: after.cloned(),
                        before: None,
                    });
                } else {
                    units[first..]
                        .iter_mut()
                        .for_each(|unit| unit.before = Some(key.clone()));
                    first = units.len();
                    after = Some(key);
                }
            }
        }
        units
    }
}

impl Slot {
    fn key(&self) -> &String {
        match self {
            Slot::Item(key) | Slot::Shell(key) => key,
        }
    }
}

trait Unit {
    fn key(&self) -> &str;
    fn identity(&self) -> String;
    fn likeness(&self, other: &Self, in_base: bool) -> Option<usize>;
}

struct ShellUnit {
    key: String,
    header: String,
    members: BTreeSet<String>,
}

impl Unit for ShellUnit {
    fn key(&self) -> &str {
        &self.key
    }

    fn identity(&self) -> String {
        let names: Vec<&str> = self
            .members
            .iter()
            .filter_map(|m| m.rsplit(':').next())
            .collect();
        format!("shell:{} {{{}}}", self.header, names.join(", "))
    }

    fn likeness(&self, other: &Self, _in_base: bool) -> Option<usize> {
        let shared = self.members.intersection(&other.members).count();
        let same_kind = self.header.split(' ').any(|word| word == "for")
            || (self.members.is_empty() && other.members.is_empty());
        (self.header == other.header && (shared > 0 || same_kind)).then_some(shared)
    }
}

struct CommentUnit {
    key: String,
    text: String,
    home: Option<String>,
    after: Option<String>,
    before: Option<String>,
}

impl Unit for CommentUnit {
    fn key(&self) -> &str {
        &self.key
    }

    fn identity(&self) -> String {
        format!("{}{}", COMMENT, self.text)
    }

    fn likeness(&self, other: &Self, in_base: bool) -> Option<usize> {
        let same_home = self.home == other.home;
        let anchors = usize::from(same_home && self.before == other.before) * 2
            + usize::from(same_home && self.after == other.after);
        if self.text == other.text {
            (in_base || anchors > 0).then_some(4 + anchors)
        } else {
            (in_base && anchors > 0).then_some(anchors)
        }
    }
}

fn pairs(
    left: usize,
    right: usize,
    likeness: impl Fn(usize, usize) -> Option<usize>,
) -> Vec<Option<usize>> {
    let mut candidates = Vec::new();
    for l in 0..left {
        candidates.extend((0..right).filter_map(|r| Some((Reverse(likeness(l, r)?), l, r))));
    }
    candidates.sort_unstable();
    let mut taken = vec![false; left];
    let mut found = vec![None; right];
    for (_, l, r) in candidates {
        if !taken[l] && found[r].is_none() {
            taken[l] = true;
            found[r] = Some(l);
        }
    }
    found
}

fn aligned<U: Unit>(docs: [Document; 3], units: fn(&Document) -> Vec<U>) -> [Document; 3] {
    let mut known: Vec<(String, U)> = Vec::new();
    let mut used = BTreeMap::new();
    let mut base = None;
    docs.map(|doc| {
        let own = units(&doc);
        let in_base = *base.get_or_insert(own.len());
        let matched = pairs(known.len(), own.len(), |l, r| {
            known[l].1.likeness(&own[r], l < in_base)
        });
        let mut names = BTreeMap::new();
        for (unit, matched) in own.into_iter().zip(matched) {
            let name = match matched {
                Some(l) => known[l].0.clone(),
                None => unique(&used, unit.identity()),
            };
            names.insert(unit.key().to_string(), name.clone());
            if used.insert(name.clone(), ()).is_none() {
                known.push((name, unit));
            }
        }
        doc.renamed(&names)
    })
}

fn is_comment(key: &str) -> bool {
    key.starts_with(COMMENT)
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
        if a != base {
            a
        } else {
            b
        }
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

fn keys<V>(docs: [&BTreeMap<String, V>; 3]) -> BTreeSet<&String> {
    docs.into_iter().flat_map(BTreeMap::keys).collect()
}

fn label(key: &str) -> String {
    match key.strip_prefix(COMMENT) {
        Some(text) => format!("comment `{}`", text.lines().next().unwrap_or_default()),
        None => key.strip_prefix("fn:").unwrap_or(key).to_string(),
    }
}

fn position<K: PartialEq>(order: &[(K, bool)], slot: &K) -> Option<usize> {
    order.iter().position(|(s, _)| s == slot)
}

fn leading_comments<K>(order: &[(K, bool)], key: fn(&K) -> &String) -> usize {
    order.iter().take_while(|(s, _)| is_comment(key(s))).count()
}

fn place_comments<K: Clone + PartialEq>(
    order: &mut Vec<(K, bool)>,
    side: &[K],
    key: fn(&K) -> &String,
    survives: impl Fn(&K) -> bool,
) {
    for (at, slot) in side.iter().enumerate().rev() {
        if !is_comment(key(slot)) || !survives(slot) || position(order, slot).is_some() {
            continue;
        }
        let next = side.get(at + 1).and_then(|s| position(order, s));
        let previous = at.checked_sub(1).and_then(|p| position(order, &side[p]));
        let leading = side[..at].iter().all(|s| is_comment(key(s)));
        let index = match (next, previous) {
            (Some(n), _) if !leading || order[n].1 || is_comment(key(&order[n].0)) => n,
            _ if leading => leading_comments(order, key),
            (_, Some(p)) => p + 1,
            _ => order.len(),
        };
        order.insert(index, (slot.clone(), true));
    }
}

fn in_place<K: PartialEq>(sides: [&[K]; 2], previous: Option<&K>, slot: &K) -> bool {
    sides
        .iter()
        .find_map(|side| Some((side, side.iter().position(|s| s == slot)?)))
        .is_some_and(|(side, at)| at.checked_sub(1).map(|p| &side[p]) == previous)
}

#[derive(Default)]
struct Writer {
    out: String,
    separate: bool,
    detached: bool,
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
        let last_line = self.out.rsplit('\n').next().unwrap_or_default();
        let touching = last_line.ends_with(word_char) && text.starts_with(word_char);
        let trailing_comment = last_line.contains("//")
            && Scan::new(last_line).is_ok_and(|scan| !scan.comments.is_empty());
        if touching || trailing_comment {
            self.out.push('\n');
        }
        self.out.push_str(text);
    }

    fn unit(&mut self, key: &str, text: &str) {
        if self.detached
            && !self.separate
            && !text.is_empty()
            && strip_blank_lines(text).len() == text.len()
        {
            self.end_line();
            self.out.push('\n');
        }
        self.push(text);
        self.detached = is_comment(key);
    }

    fn end_line(&mut self) {
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
    }

    fn insert_block(&mut self, key: &str, text: &str) {
        self.separate = false;
        self.out.truncate(self.out.trim_end().len());
        if !self.out.is_empty() {
            self.out.push_str("\n\n");
        }
        self.out.push_str(strip_blank_lines(text));
        self.end_line();
        self.separate = true;
        self.detached = is_comment(key);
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

pub fn three_way_merge_word_source(
    base_src: &str,
    a_src: &str,
    b_src: &str,
) -> WordSourceMergeResult {
    if a_src == b_src {
        return WordSourceMergeResult {
            merged: a_src.to_owned(),
            conflicts: Vec::new(),
        };
    }
    let parsed = (
        Document::parse(base_src),
        Document::parse(a_src),
        Document::parse(b_src),
    );
    let docs = match parsed {
        (Some(base), Some(a), Some(b)) => [base, a, b],
        _ => [
            Document::opaque(base_src),
            Document::opaque(a_src),
            Document::opaque(b_src),
        ],
    };
    let [base, a, b] = aligned(
        aligned(docs, Document::shell_units),
        Document::comment_units,
    );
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
                    None if code_norm(&a.part.code) == code_norm(&b.part.code) => merge_part(
                        &Part {
                            lead: empty.lead,
                            code: a.part.code.clone(),
                        },
                        &a.part,
                        &b.part,
                    ),
                    None => (a.part.clone(), false),
                };
                let moved_by_a = base.map(|i| &i.home) != Some(&a.home);
                let home = if moved_by_a {
                    a.home.clone()
                } else {
                    b.home.clone()
                };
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
                    header: a.header.clone(),
                    open: Part {
                        lead: String::new(),
                        code: a.open.code.clone(),
                    },
                    close: Part {
                        lead: String::new(),
                        code: a.close.code.clone(),
                    },
                };
                let base = base.unwrap_or(&fallback);
                let (open, open_clean) = merge_part(&base.open, &a.open, &b.open);
                let (close, close_clean) = merge_part(&base.close, &a.close, &b.close);
                (
                    Shell {
                        header: a.header.clone(),
                        open,
                        close,
                    },
                    open_clean && close_clean,
                )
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

    let trailer =
        merge_text(&base.trailer, &a.trailer, &b.trailer, comment_norm).unwrap_or_default();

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
    let after_headers = |order: &[(Slot, bool)]| {
        order
            .iter()
            .rposition(|(s, _)| is_header(s))
            .map_or_else(|| leading_comments(order, Slot::key), |i| i + 1)
    };
    let mut declaration_cursor = None;
    for slot in a.order.iter().chain(&b.order) {
        if is_comment(slot.key()) || !survives(slot) || position(&order, slot).is_some() {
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

    for side in [&a.order, &b.order] {
        place_comments(&mut order, side, Slot::key, survives);
    }

    let mut writer = Writer::default();
    let mut previous = None;
    for (slot, fresh) in &order {
        let moved = *fresh && !in_place([&a.order, &b.order], previous, slot);
        previous = Some(slot);
        match slot {
            Slot::Item(k) => {
                let text = items[k.as_str()].part.text();
                if !moved {
                    writer.unit(k, &text);
                } else if is_header(slot) {
                    writer.unit(k, strip_blank_lines(&text));
                    writer.end_line();
                } else {
                    writer.insert_block(k, &text);
                }
            }
            Slot::Shell(k) => {
                let shell = &shells[k.as_str()];
                if moved {
                    writer.insert_block(k, &shell.open.text());
                    writer.separate = false;
                } else {
                    writer.unit(k, &shell.open.text());
                }
                let sides = [&a, &b].map(|d| d.members.get(k).map_or(&[][..], Vec::as_slice));
                let mut last = None;
                for (member, fresh) in &body(k, &base, sides, &items) {
                    let moved = *fresh && !in_place(sides, last, member);
                    last = Some(member);
                    if moved {
                        writer.end_line();
                    }
                    writer.unit(member, &items[member.as_str()].part.text());
                    if moved {
                        writer.end_line();
                    }
                }
                writer.push(&shell.close.text());
                writer.detached = false;
                if moved {
                    writer.end_line();
                    writer.separate = true;
                }
            }
        }
    }
    writer.separate = false;
    writer.push(&trailer);
    let starts_blank = |text: &str| strip_blank_lines(text).len() < text.len();
    let merged = if [base_src, a_src, b_src].into_iter().any(starts_blank) {
        writer.out
    } else {
        strip_blank_lines(&writer.out).to_string()
    };
    WordSourceMergeResult { merged, conflicts }
}

fn body(
    shell: &str,
    base: &Document,
    sides: [&[String]; 2],
    items: &BTreeMap<&str, Item>,
) -> Vec<(String, bool)> {
    let here = |key: &String| {
        items
            .get(key.as_str())
            .is_some_and(|i| i.home.as_deref() == Some(shell))
    };
    let known = base
        .members
        .get(shell)
        .into_iter()
        .flatten()
        .filter(|k| here(k));
    let mut order: Vec<(String, bool)> = known.map(|k| (k.clone(), false)).collect();
    for member in sides.into_iter().flatten().filter(|k| !is_comment(k)) {
        if here(member) && position(&order, member).is_none() {
            order.push((member.clone(), true));
        }
    }
    for side in sides {
        place_comments(&mut order, side, |k| k, here);
    }
    order
}

pub fn declarations(src: &str) -> BTreeMap<String, String> {
    Document::parse(src)
        .unwrap_or_else(|| Document::opaque(src))
        .items
        .into_iter()
        .filter(|(key, _)| !is_comment(key))
        .map(|(key, item)| (key, code_norm(&item.part.code)))
        .collect()
}

#[cfg(test)]
mod tests;
