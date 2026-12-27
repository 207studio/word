use word_ast::{
    Applicability, ByteRange, EditCandidate, NodeKey, Origin, OriginTable, SourceMap,
    SourceSnapshot, Span,
};

pub(crate) struct Written<'a> {
    snapshot: &'a SourceSnapshot,
    file: &'a str,
    origins: &'a OriginTable,
    key: &'a NodeKey,
    range: ByteRange,
}

impl<'a> Written<'a> {
    pub(crate) fn at(map: &'a SourceMap, span: Span) -> Option<Self> {
        let (_, file) = map.get(span.file_id)?;
        if file.contains("://") {
            return None;
        }
        let snapshot = map.snapshot(span.file_id)?;
        let origins = map.origins(span.file_id)?;
        let line = *snapshot.line_starts().get(span.line.checked_sub(1)?)?;
        let (column, _) = snapshot
            .text()
            .get(line..)?
            .char_indices()
            .nth(span.col.checked_sub(1)?)?;
        let start = line + column;
        if snapshot.span(start)? != span {
            return None;
        }
        let (key, range) = origins.iter().find_map(|(key, origin)| match origin {
            Origin::Source(range) if range.start == start => Some((key, *range)),
            _ => None,
        })?;
        Some(Self {
            snapshot,
            file,
            origins,
            key,
            range,
        })
    }

    fn candidate(
        &self,
        range: ByteRange,
        replacement: String,
        applicability: Applicability,
    ) -> Option<EditCandidate> {
        EditCandidate::new(
            self.snapshot,
            self.file,
            &word_hash::sha256_hex(self.snapshot.text().as_bytes()),
            range,
            replacement,
            applicability,
        )
    }

    pub(crate) fn literal(&self, value: i128, proposed: i64) -> Option<EditCandidate> {
        if self.snapshot.slice(self.range)? != value.to_string() {
            return None;
        }
        self.candidate(self.range, proposed.to_string(), Applicability::Suggested)
    }

    pub(crate) fn measure(
        &self,
        name: &str,
        cond: &word_ast::Expr,
        step: i64,
    ) -> Option<EditCandidate> {
        let mut child = self.key.clone();
        child.lexical_child_path.push(0);
        let Origin::Source(guard) = self.origins.get(&child)? else {
            return None;
        };
        let text = self.snapshot.text();
        if text.get(self.range.start..guard.start)?.trim_end() != "while" {
            return None;
        }
        let rendered = cond.to_source();
        let plain = rendered.strip_prefix('(')?.strip_suffix(')')?;
        let actual = self.snapshot.slice(*guard)?;
        if !same_non_whitespace(actual, plain) && !same_non_whitespace(actual, &rendered) {
            return None;
        }
        let rest = text.get(guard.end..self.range.end)?;
        let body = rest.trim_start();
        if rest.len() == body.len() {
            return None;
        }
        let update = body
            .strip_prefix('{')?
            .strip_suffix('}')?
            .trim()
            .trim_end_matches(';');
        if !same_non_whitespace(update, &format!("{name} = {name} - {step}")) {
            return None;
        }
        let start = self.range.end - body.len();
        self.candidate(
            ByteRange {
                start,
                end: start,
                ..self.range
            },
            format!("dec {name} "),
            Applicability::Certain,
        )
    }
}

fn same_non_whitespace(source: &str, expected: &str) -> bool {
    let compact = |b: &u8| !b.is_ascii_whitespace();
    source
        .bytes()
        .filter(compact)
        .eq(expected.bytes().filter(compact))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, Verifier};
    use word_parse::parser::Parser;

    const PROOF: &str = "fn f() { let i = 5; while !(i <= 0) { i = i - 1 } }\n";
    const RANGE: &str = "fn f() { let i: i64{0..10} = 10 }\n";

    fn diagnose(src: &str, file: &str, tracked: bool) -> Vec<Diagnostic> {
        let mut map = SourceMap::new();
        let id = map.add_source("", file, src);
        let mut parser = Parser::from_snapshot(map.snapshot(id).unwrap()).unwrap();
        let program = parser.parse_program().unwrap();
        if tracked {
            map.set_origins(id, parser.into_origins().unwrap());
        }
        Verifier::new(&program)
            .with_sourcemap(&map)
            .verify_uncached()
            .diagnostics
    }

    fn single(src: &str) -> Diagnostic {
        let mut diags = diagnose(src, "src/f.word", true);
        assert_eq!(diags.len(), 1, "{diags:?}");
        diags.pop().unwrap()
    }

    fn apply(src: &str, d: &Diagnostic) -> String {
        assert_eq!(d.edits.len(), 1, "{d:?}");
        let e = &d.edits[0];
        assert_eq!(e.group, 0);
        assert_eq!(e.file, d.file);
        assert_eq!(e.source_sha256, word_hash::sha256_hex(src.as_bytes()));
        let mut copy = src.to_string();
        copy.replace_range(e.start_byte..e.end_byte, &e.replacement);
        assert!(diagnose(&copy, "src/f.word", true).is_empty(), "{copy}");
        copy
    }

    #[test]
    fn replayed_measure_keeps_original_rejection_and_proves_the_copy() {
        let d = single(PROOF);
        assert_eq!(d.code, "E_LOOP_NON_TOTAL");
        assert_eq!((d.line, d.col), (1, 21));
        assert_eq!(apply(PROOF, &d), PROOF.replace(" { i =", " dec i { i ="));
        let e = &d.edits[0];
        assert_eq!(e.applicability, Applicability::Certain);
        assert_eq!((e.start_byte, e.end_byte, e.start_col), (36, 36, 37));
        assert_eq!(e.replacement, "dec i ");
        assert!(d.to_json().contains(&word_ast::edits_json(&d.edits)));
        let overshoot = PROOF.replace("- 1", "- 2");
        let d = single(&overshoot);
        assert_eq!(d.code, "E_LOOP_NON_TOTAL");
        assert_eq!(
            apply(&overshoot, &d),
            overshoot.replace(" { i =", " dec i { i =")
        );
    }

    #[test]
    fn renamed_and_multibyte_sources_preserve_scalar_positions_and_bytes() {
        let src = "\u{feff}// 한글 e\u{301} 🪐\r\nfn f() {\r\n\tlet count = 6; while !(count <= 1) { count = count - 2 }\r\n}\r\n";
        let d = single(src);
        assert_eq!(
            apply(src, &d),
            src.replace("{ count =", "dec count { count =")
        );
        let e = &d.edits[0];
        assert_eq!(e.start_byte, src.find("{ count =").unwrap());
        assert_eq!((e.start_line, e.start_col), (3, 37));
        let shadowed = PROOF
            .replace("fn f() {", "fn f(i: i64) { if true {")
            .replace("} }", "} } }");
        let diags = diagnose(&shadowed, "src/f.word", true);
        assert!(diags.iter().any(|d| d.code == "E_LOOP_NON_TOTAL"));
        assert!(diags.iter().all(|d| d.edits.is_empty()));
    }

    #[test]
    fn unreachable_or_unproved_measures_are_withheld() {
        for src in [PROOF.replace("= 5", "= 0"), PROOF.replace("- 1", "- 0")] {
            let diags = diagnose(&src, "src/f.word", true);
            assert!(diags.iter().any(|d| d.code == "E_LOOP_NON_TOTAL"));
            assert!(diags.iter().all(|d| d.edits.is_empty()), "{diags:?}");
        }
    }

    #[test]
    fn literal_interval_repairs_require_manual_review() {
        let d = single(RANGE);
        assert_eq!(d.code, "E_RANGE_WRITE");
        assert_eq!((d.line, d.col), (1, 10));
        assert_eq!(apply(RANGE, &d), RANGE.replace("= 10", "= 9"));
        let e = &d.edits[0];
        assert_eq!(e.applicability, Applicability::Suggested);
        assert_eq!(
            (e.start_byte, e.end_byte, e.start_col, e.end_col),
            (29, 31, 30, 32)
        );
        let src = "fn f() { let i: i64{2..=5} = 3; i = 1 }";
        let d = single(src);
        assert_eq!(apply(src, &d), src.replace("i = 1", "i = 2"));
        let negative = RANGE.replace("= 10", "= -1");
        assert_eq!(
            apply(&negative, &single(&negative)),
            RANGE.replace("= 10", "= 0")
        );
        assert!(single("fn f(n: i64) { let i: i64{0..10} = n }")
            .edits
            .is_empty());
    }

    #[test]
    fn edits_need_a_mapped_written_origin() {
        for src in [PROOF, RANGE] {
            for (file, tracked) in [
                ("", true),
                ("<virtual>", true),
                ("memory://f", true),
                ("f.word", false),
            ] {
                let diags = diagnose(src, file, tracked);
                assert_eq!(diags.len(), 1);
                assert!(diags[0].edits.is_empty());
            }
        }
    }

    #[test]
    fn mismatched_written_text_cannot_authorize_an_edit() {
        for (parsed, stale) in [
            (PROOF, PROOF.replace("- 1", "- 0")),
            (PROOF, PROOF.replace("<= 0", ">= 0")),
            (RANGE, RANGE.replace("= 10", "= 11")),
        ] {
            let mut map = SourceMap::new();
            let id = map.add_source("", "src/f.word", stale);
            let mut parser = Parser::from_snapshot(&SourceSnapshot::new(id, parsed)).unwrap();
            let program = parser.parse_program().unwrap();
            map.set_origins(id, parser.into_origins().unwrap());
            let report = Verifier::new(&program)
                .with_sourcemap(&map)
                .verify_uncached();
            assert_eq!(report.diagnostics.len(), 1);
            assert!(report.diagnostics[0].edits.is_empty());
        }
    }

    #[test]
    fn v3_keeps_legacy_fields_and_escapes_controls() {
        let mut d = single("fn f(x: i64) -> i64 { ret 1 / x }");
        d.message = "msg\r\t\0\u{1f}".into();
        let wire = d.to_json();
        for field in [
            r#""schema": "word.diagnostic.v3""#,
            r#""message": "msg\r\t\u0000\u001f""#,
            r#""msg": "msg\r\t\u0000\u001f""#,
            r#""trust_assumptions": []"#,
            r#""edits": []"#,
        ] {
            assert!(wire.contains(field), "{wire}");
        }
        assert!(!wire.chars().any(char::is_control));
    }
}
