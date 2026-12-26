use crate::{ByteRange, SourceSnapshot};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applicability {
    Certain,
    Suggested,
}

impl Applicability {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Certain => "certain",
            Self::Suggested => "suggested",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EditCandidate {
    pub group: usize,
    pub file: String,
    pub source_sha256: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
    pub replacement: String,
    pub applicability: Applicability,
}

impl EditCandidate {
    pub fn new(
        snapshot: &SourceSnapshot,
        file: &str,
        source_sha256: &str,
        range: ByteRange,
        replacement: impl Into<String>,
        applicability: Applicability,
    ) -> Option<Self> {
        if file.is_empty()
            || file == "-"
            || file.contains("://")
            || file.starts_with("/dev/")
            || file.starts_with("/proc/")
            || (file.starts_with('<') && file.ends_with('>'))
            || source_sha256.len() != 64
            || !source_sha256.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return None;
        }
        snapshot.slice(range)?;
        let start = snapshot.span(range.start)?;
        let end = snapshot.span(range.end)?;
        Some(Self {
            group: 0,
            file: file.into(),
            source_sha256: source_sha256.into(),
            start_byte: range.start,
            end_byte: range.end,
            start_line: start.line,
            start_col: start.col,
            end_line: end.line,
            end_col: end.col,
            replacement: replacement.into(),
            applicability,
        })
    }
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\0'..='\u{1f}' => write!(out, "\\u{:04x}", ch as u32).unwrap(),
            _ => out.push(ch),
        }
    }
    out
}

pub fn edits_json(edits: &[EditCandidate]) -> String {
    let mut out = String::from("[");
    for (i, edit) in edits.iter().enumerate() {
        if i != 0 {
            out.push(',');
        }
        write!(
            out,
            concat!(
                r#"{{"group":{},"file":"{}","source_sha256":"{}","#,
                r#""start_byte":{},"end_byte":{},"start_line":{},"start_col":{},"#,
                r#""end_line":{},"end_col":{},"replacement":"{}","applicability":"{}"}}"#,
            ),
            edit.group,
            json_escape(&edit.file),
            json_escape(&edit.source_sha256),
            edit.start_byte,
            edit.end_byte,
            edit.start_line,
            edit.start_col,
            edit.end_line,
            edit.end_col,
            json_escape(&edit.replacement),
            edit.applicability.as_str(),
        )
        .unwrap();
    }
    out.push(']');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_keeps_groups_and_escapes_every_control() {
        let snapshot = SourceSnapshot::new(0, "\u{feff}\t한e\u{301}🦀\r\nx");
        let hash = "ab".repeat(32);
        let mut edit = EditCandidate::new(
            &snapshot,
            "한\".word",
            &hash,
            ByteRange {
                file_id: 0,
                start: 10,
                end: snapshot.text().len(),
            },
            "",
            Applicability::Suggested,
        )
        .unwrap();
        assert_eq!((edit.start_line, edit.start_col), (1, 6));
        assert_eq!((edit.end_line, edit.end_col), (2, 2));
        edit.group = 3;
        let json = edits_json(&[edit]);
        assert_eq!(
            json,
            format!(
                r#"[{{"group":3,"file":"한\".word","source_sha256":"{hash}","start_byte":10,"end_byte":17,"start_line":1,"start_col":6,"end_line":2,"end_col":2,"replacement":"","applicability":"suggested"}}]"#
            )
        );
        assert_eq!(edits_json(&[]), "[]");
        assert_eq!(
            json_escape("\0\u{8}\t\n\u{c}\r\u{1f}\\\"🦀"),
            r#"\u0000\b\t\n\f\r\u001f\\\"🦀"#
        );
        assert!((0u8..32).all(|b| !json_escape(&(b as char).to_string()).contains(b as char)));
    }

    #[test]
    fn candidate_needs_a_mapped_range_and_digest() {
        let snapshot = SourceSnapshot::new(0, "한");
        let hash = "0".repeat(64);
        let make = |file, digest, file_id, start, end| {
            EditCandidate::new(
                &snapshot,
                file,
                digest,
                ByteRange {
                    file_id,
                    start,
                    end,
                },
                ")",
                Applicability::Certain,
            )
        };
        for (file_id, start, end) in [(1, 0, 0), (0, 1, 3), (0, 0, 1), (0, 3, 0), (0, 0, 4)] {
            assert!(make("f.word", &hash, file_id, start, end).is_none());
        }
        for file in ["", "-", "<generated>"] {
            assert!(make(file, &hash, 0, 0, 0).is_none());
        }
        assert!(make("f.word", "", 0, 0, 0).is_none());
        assert!(make("f.word", &"x".repeat(64), 0, 0, 0).is_none());
    }
}
