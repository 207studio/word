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

impl Scan {
    pub fn new(text: &str) -> Result<Self, String> {
        let (tokens, ranges) = lexer::tokenize_with_ranges(text, 0)?;
        let mut spans: Vec<Range<usize>> = Vec::with_capacity(tokens.len());
        let mut comments = Vec::new();
        let mut gap = 0;
        for range in ranges {
            let start = range.start;
            let mut from = gap;
            while let Some(at) = text[from..start].find("//") {
                let begin = from + at;
                let end = text[begin..].find('\n').map_or(text.len(), |n| begin + n);
                comments.push(begin..begin + text[begin..end].trim_end_matches(is_blank).len());
                from = end;
            }
            gap = range.end;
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
