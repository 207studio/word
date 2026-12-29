use super::{Parser, TokenKind, Tracking};
use word_ast::{Applicability, ByteRange, EditCandidate, SourceSnapshot, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseIssue {
    pub message: String,
    pub span: Span,
    pub range: Option<ByteRange>,
    pub edits: Vec<EditCandidate>,
}

impl ParseIssue {
    pub const MATCH_HINT: &'static str =
        "add the missing variant arms or an unguarded wildcard `_ => { ... }` arm";

    pub(super) fn new(span: Span, message: String) -> Self {
        Self {
            message,
            span,
            range: None,
            edits: Vec::new(),
        }
    }
}

impl Parser {
    pub(super) fn syntax_error(&mut self, message: &str) -> String {
        let span = self.peek().span;
        self.record_failure(span);
        format!("line {}:{}: {message}", span.line, span.col)
    }

    pub(super) fn record_issue(&mut self, issue: ParseIssue) -> String {
        self.record_failure(issue.span);
        issue.message
    }

    pub(super) fn record_failure(&mut self, span: Span) {
        if let Some(t) = &mut self.tracking {
            t.failure_span = Some(span);
        }
    }

    pub(super) fn expect_close(
        &mut self,
        expected: TokenKind,
        unambiguous: bool,
    ) -> Result<(), String> {
        let closing = match expected {
            TokenKind::RParen => ')',
            TokenKind::RBracket => ']',
            TokenKind::RBrace => '}',
            _ => unreachable!(),
        };
        self.expect(expected).map(|_| ()).inspect_err(|_| {
            if let Some(t) = &mut self.tracking {
                t.closing = unambiguous.then_some(closing);
            }
        })
    }

    pub fn issue(
        &self,
        message: String,
        snapshot: &SourceSnapshot,
        file: &str,
        source_sha256: &str,
    ) -> ParseIssue {
        let tracking = self.tracking.as_deref();
        let span = tracking
            .and_then(|t| t.failure_span)
            .unwrap_or(self.peek().span);
        let mut issue = ParseIssue::new(span, message);
        let Some(t) = tracking.filter(|t| self.matches_source(t, snapshot)) else {
            return issue;
        };
        let Some(pos) = self.tokens.iter().position(|token| token.span == span) else {
            return issue;
        };
        issue.range = Some(t.ranges[pos]);
        if let Some(closing) = t.closing.filter(|&c| self.unique_close(pos, c)) {
            let at = t.ranges[pos - 1].end;
            let range = ByteRange {
                file_id: span.file_id,
                start: at,
                end: at,
            };
            if let Some(edit) = EditCandidate::new(
                snapshot,
                file,
                source_sha256,
                range,
                closing,
                Applicability::Certain,
            ) {
                issue.edits.push(edit);
            }
        }
        issue
    }

    fn matches_source(&self, t: &Tracking, snapshot: &SourceSnapshot) -> bool {
        if snapshot.file_id() != self.peek().span.file_id {
            return false;
        }
        if let Some(source) = &t.source {
            return source == snapshot.text();
        }
        let Ok((tokens, ranges)) =
            crate::lexer::tokenize_with_ranges(snapshot.text(), snapshot.file_id())
        else {
            return false;
        };
        let mut parsed = self.tokens.iter().zip(&t.ranges);
        for (raw, range) in tokens.into_iter().zip(ranges) {
            let Some((token, part)) = parsed.next() else {
                return false;
            };
            if token.span != raw.span || part.start != range.start {
                return false;
            }
            if token.kind == raw.kind && part.end == range.end {
                continue;
            }
            let rest = match raw.kind {
                TokenKind::Shr => TokenKind::Gt,
                TokenKind::Ge => TokenKind::Eq,
                _ => return false,
            };
            let Some((next, tail)) = parsed.next() else {
                return false;
            };
            if token.kind != TokenKind::Gt
                || part.end != range.start + 1
                || next.kind != rest
                || next.span
                    != (Span {
                        col: raw.span.col + 1,
                        ..raw.span
                    })
                || tail.start != part.end
                || tail.end != range.end
            {
                return false;
            }
        }
        parsed.next().is_none()
    }

    fn unique_close(&self, pos: usize, closing: char) -> bool {
        if pos == 0 || pos != self.pos {
            return false;
        }
        match (closing, &self.peek().kind) {
            ('}', TokenKind::Eof) => {}
            (')' | ']', TokenKind::RBrace | TokenKind::Eof) => {}
            _ => return false,
        }
        let mut stack = Vec::new();
        for (i, token) in self.tokens.iter().enumerate() {
            if i == pos && stack.pop() != Some(closing) {
                return false;
            }
            match token.kind {
                TokenKind::LBrace => stack.push('}'),
                TokenKind::LParen => stack.push(')'),
                TokenKind::LBracket => stack.push(']'),
                TokenKind::RBrace if stack.pop() != Some('}') => return false,
                TokenKind::RParen if stack.pop() != Some(')') => return false,
                TokenKind::RBracket if stack.pop() != Some(']') => return false,
                _ => {}
            }
        }
        stack.is_empty()
    }
}
