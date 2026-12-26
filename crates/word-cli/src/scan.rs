use std::ops::Range;

use word_parse::lexer::{self, Token, TokenKind};

pub struct Scan {
    pub tokens: Vec<Token>,
    pub spans: Vec<Range<usize>>,
    pub comments: Vec<Range<usize>>,
}

pub enum Piece<'a> {
    Token(&'a TokenKind, Range<usize>),
    Comment(Range<usize>),
}

impl Piece<'_> {
    pub fn span(&self) -> Range<usize> {
        match self {
            Piece::Token(_, span) | Piece::Comment(span) => span.clone(),
        }
    }
}

fn is_blank(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r')
}

fn escape_len(rest: &str) -> usize {
    1 + rest[1..].chars().next().map_or(0, char::len_utf8)
}

fn literal_len(rest: &str) -> Option<usize> {
    let multiline = rest.starts_with("\"\"\"");
    let quote = match rest.as_bytes().first()? {
        b'"' if multiline => "\"\"\"",
        b'"' => "\"",
        b'\'' => "'",
        _ => return None,
    };
    let mut at = quote.len();
    while !rest[at..].starts_with(quote) {
        let here = &rest[at..];
        at += match here.chars().next()? {
            '\\' if !multiline => escape_len(here),
            '\\' if here[1..].starts_with(['n', 'r', 't', '0', '\\', '"']) => 2,
            c => c.len_utf8(),
        };
    }
    Some(at + quote.len())
}

fn starts(text: &str, tokens: &[Token]) -> Vec<usize> {
    let mut chars = text.char_indices();
    let (mut line, mut col) = (1, 1);
    let mut at = 0;
    tokens
        .iter()
        .map(|token| {
            while (line, col) != (token.span.line, token.span.col) {
                let Some((offset, c)) = chars.next() else {
                    return text.len();
                };
                at = offset + c.len_utf8();
                (line, col) = if c == '\n' {
                    (line + 1, 1)
                } else {
                    (line, col + 1)
                };
            }
            if token.kind == TokenKind::Eof {
                text.len()
            } else {
                at
            }
        })
        .collect()
}

impl Scan {
    pub fn new(text: &str) -> Result<Self, String> {
        let tokens = lexer::tokenize(text)?;
        let starts = starts(text, &tokens);
        let mut spans: Vec<Range<usize>> = Vec::with_capacity(tokens.len());
        let mut comments = Vec::new();
        let mut gap = 0;
        for (index, &start) in starts.iter().enumerate() {
            let mut from = gap;
            while let Some(at) = text[from..start].find("//") {
                let begin = from + at;
                let end = text[begin..].find('\n').map_or(text.len(), |n| begin + n);
                comments.push(begin..begin + text[begin..end].trim_end_matches(is_blank).len());
                from = end;
            }
            let limit = starts.get(index + 1).copied().unwrap_or(text.len());
            let body = &text[start..limit];
            let len = literal_len(&text[start..]).unwrap_or_else(|| {
                let space = body.find(char::is_whitespace).unwrap_or(body.len());
                body[..space].find("//").unwrap_or(space)
            });
            gap = start + len;
            spans.push(start..gap);
        }
        Ok(Self {
            tokens,
            spans,
            comments,
        })
    }

    pub fn pieces(&self) -> Vec<Piece<'_>> {
        let mut pieces: Vec<Piece> = self
            .tokens
            .iter()
            .zip(&self.spans)
            .filter(|(token, _)| token.kind != TokenKind::Eof)
            .map(|(token, span)| Piece::Token(&token.kind, span.clone()))
            .chain(self.comments.iter().cloned().map(Piece::Comment))
            .collect();
        pieces.sort_by_key(|piece| piece.span().start);
        pieces
    }
}
