use word_ast::{
    Applicability, ByteRange, EditCandidate, NodeKey, Origin, OriginTable, SourceMap,
    SourceSnapshot, Span,
};

impl crate::UnitCx<'_, '_> {
    pub(crate) fn replay_edit(
        &self,
        f: &word_ast::FnDecl,
        change: impl FnOnce(&mut word_ast::FnDecl),
    ) -> Option<Vec<crate::Diagnostic>> {
        let unit = self
            .program
            .functions
            .iter()
            .position(|decl| std::ptr::eq(decl, f))?;
        let mut program = self.program.clone();
        change(&mut program.functions[unit]);
        let mut verifier = crate::Verifier::new_for_target(&program, &self.target)
            .with_options(&self.options)
            .with_cap_policy(self.cap_policy.clone());
        verifier.prepare();
        let mut trial = crate::UnitCx::new(&verifier.frozen);
        trial.work = self.work.clone();
        trial.written_first = true;
        trial.verify_fn(crate::unit::UnitId::Function(unit));
        (!trial.unmodeled_assumption && trial.work.exhausted().is_none())
            .then_some(trial.diagnostics)
    }
}

pub(crate) struct Written<'a> {
    snapshot: &'a SourceSnapshot,
    file: &'a str,
    origins: &'a OriginTable,
    key: &'a NodeKey,
    range: ByteRange,
}

impl<'a> Written<'a> {
    fn offset(snapshot: &SourceSnapshot, span: Span) -> Option<usize> {
        let line = *snapshot.line_starts().get(span.line.checked_sub(1)?)?;
        let (column, _) = snapshot
            .text()
            .get(line..)?
            .char_indices()
            .nth(span.col.checked_sub(1)?)?;
        let start = line + column;
        (snapshot.span(start)? == span).then_some(start)
    }

    pub(crate) fn at(map: &'a SourceMap, span: Span) -> Option<Self> {
        let (_, file) = map.get(span.file_id)?;
        if file.contains("://") {
            return None;
        }
        let snapshot = map.snapshot(span.file_id)?;
        let origins = map.origins(span.file_id)?;
        let start = Self::offset(snapshot, span)?;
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

    fn insert(&self, start: usize, replacement: String) -> Option<EditCandidate> {
        self.candidate(
            ByteRange {
                start,
                end: start,
                ..self.range
            },
            replacement,
            Applicability::Certain,
        )
    }

    fn header(&self, span: Span) -> Option<(usize, &str)> {
        let start = Self::offset(self.snapshot, span)?;
        let prefix = self.snapshot.text().get(start..self.range.start)?;
        let brace = prefix
            .rmatch_indices('{')
            .find(|(at, _)| {
                !prefix[..*at]
                    .rsplit('\n')
                    .next()
                    .is_some_and(|line| line.contains("//"))
            })?
            .0;
        Some((start, &prefix[..brace]))
    }

    fn function_header(&self, f: &word_ast::FnDecl) -> Option<(usize, &str)> {
        let (start, header) = self.header(f.span)?;
        header
            .strip_prefix("fn")?
            .trim_start()
            .strip_prefix(&f.name)?
            .trim_start()
            .starts_with(['(', '<'])
            .then_some((start, header))
    }

    pub(crate) fn effect(
        map: &'a SourceMap,
        f: &word_ast::FnDecl,
        effect: &str,
    ) -> Option<EditCandidate> {
        if f.is_proof()
            || f.mono_origin.is_some()
            || !matches!(
                effect,
                "io" | "mem" | "fs" | "net" | "os" | "sync" | "thread"
            )
        {
            return None;
        }
        let source = Self::at(map, f.body.first()?.span)?;
        let (start, header) = source.function_header(f)?;
        for (at, _) in header.rmatch_indices("eff") {
            let before = &header[..at];
            if before.ends_with(|c: char| c.is_alphanumeric() || c == '_')
                || before.rsplit('\n').next()?.contains("//")
            {
                continue;
            }
            let Some(rest) = header[at + 3..].trim_start().strip_prefix('{') else {
                continue;
            };
            let list = rest.split_once('}')?.0.trim_end();
            let offset = start + header.len() - rest.len();
            if list.is_empty() && f.effects.is_empty() {
                return source.insert(offset, effect.into());
            }
            let items = list.strip_suffix(',').unwrap_or(list).trim_end();
            if items
                .split(',')
                .map(str::trim)
                .eq(f.effects.iter().map(String::as_str))
            {
                return source.insert(offset + items.len(), format!(", {effect}"));
            }
        }
        if !f.effects.is_empty() {
            return None;
        }
        source.before_body(start, header, &format!("eff {{ {effect} }}"))
    }

    fn before_body(&self, start: usize, header: &str, clause: &str) -> Option<EditCandidate> {
        let gap = if header.ends_with(char::is_whitespace) {
            ""
        } else {
            " "
        };
        self.insert(start + header.len(), format!("{gap}{clause} "))
    }

    pub(crate) fn recursive_measure(
        map: &'a SourceMap,
        f: &word_ast::FnDecl,
        name: &str,
    ) -> Option<EditCandidate> {
        let source = Self::at(map, f.body.first()?.span)?;
        let (start, header) = source.function_header(f)?;
        source.before_body(start, header, &format!("dec {name}"))
    }

    pub(crate) fn invariant(
        map: &'a SourceMap,
        stmt: &word_ast::Stmt,
        range_bound: Option<&str>,
        condition: &str,
    ) -> Option<EditCandidate> {
        let word_ast::StmtKind::While { body, cond, .. } = &stmt.kind else {
            return None;
        };
        let source = Self::at(map, body.first()?.span)?;
        let (start, header) = source.header(stmt.span)?;
        if let Some(bound) = range_bound {
            let word_ast::ExprKind::BinOp(word_ast::BinOp::Lt, index, _) = &cond.kind else {
                return None;
            };
            if !same_non_whitespace(header, &format!("for {} in 0..{bound}", index.to_source())) {
                return None;
            }
        } else {
            Self::at(map, stmt.span)?.guard_end(cond)?;
        }
        source.before_body(start, header, &format!("inv {condition}"))
    }

    pub(crate) fn literal(&self, value: i128, proposed: i64) -> Option<EditCandidate> {
        if self.snapshot.slice(self.range)? != value.to_string() {
            return None;
        }
        self.candidate(self.range, proposed.to_string(), Applicability::Suggested)
    }

    fn guard_end(&self, cond: &word_ast::Expr) -> Option<usize> {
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
        let plain = rendered
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(&rendered);
        let actual = self.snapshot.slice(*guard)?;
        if !same_non_whitespace(actual, plain) && !same_non_whitespace(actual, &rendered) {
            return None;
        }
        Some(guard.end)
    }

    pub(crate) fn measure(
        map: &'a SourceMap,
        stmt: &word_ast::Stmt,
        cond: &word_ast::Expr,
        name: &str,
        step: i64,
        increasing: Option<&str>,
    ) -> Option<EditCandidate> {
        let word_ast::StmtKind::While { body, .. } = &stmt.kind else {
            return None;
        };
        let loop_source = Self::at(map, stmt.span)?;
        loop_source.guard_end(cond)?;
        let body_source = Self::at(map, body.first()?.span)?;
        let (start, header) = body_source.header(stmt.span)?;
        let brace = start + header.len();
        let update = loop_source
            .snapshot
            .text()
            .get(brace..loop_source.range.end)?
            .strip_prefix('{')?
            .strip_suffix('}')?
            .trim()
            .trim_end_matches(';');
        let matched = match increasing {
            Some(_) => {
                same_non_whitespace(update, &format!("{name} = {name} + {step}"))
                    || same_non_whitespace(update, &format!("{name} += {step}"))
            }
            None => {
                same_non_whitespace(update, &format!("{name} = {name} - {step}"))
                    || same_non_whitespace(update, &format!("{name} -= {step}"))
            }
        };
        if !matched {
            return None;
        }
        let gap = if header.ends_with(char::is_whitespace) {
            ""
        } else {
            " "
        };
        let expr = match increasing {
            Some(bound) => format!("{bound} - {name}"),
            None => name.to_string(),
        };
        body_source.insert(brace, format!("{gap}dec {expr} "))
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

    #[test]
    fn safe_effect_edits_require_origins_and_replay() {
        for (src, addition) in [
            ("fn f() { io.println(1) }", "eff { io } "),
            (
                "pub fn f() eff { io } { let p = mem.alloc(8); mem.free(p, 8) }",
                ", mem",
            ),
            (
                "fn print() eff { io } { io.println(1) } fn f() { print() }",
                "eff { io } ",
            ),
        ] {
            let diags = diagnose(src, "test.word", true);
            assert!(!diags.is_empty());
            for d in diags {
                assert_eq!(d.code, "E_EFFECT_DENIED");
                apply(src, &d);
                assert_eq!(d.edits[0].applicability, Applicability::Certain);
                assert_eq!(d.edits[0].replacement, addition);
            }
            assert!(diagnose(src, "test.word", false)
                .iter()
                .all(|d| d.edits.is_empty()));
        }
    }

    #[test]
    fn never_suggest_trust_effects() {
        for effect in ["raw_mem", "ffi", "diverge"] {
            let src = format!("fn g() eff {{ {effect} }} {{}} fn f() {{ g() }}");
            let ds = diagnose(&src, "test.word", true);
            assert!(ds.iter().any(|d| d.code == "E_EFFECT_DENIED"), "{ds:?}");
            assert!(ds.iter().all(|d| d.edits.is_empty()));
        }
    }

    #[test]
    fn counted_loop_replays_only_provable_invariants() {
        let body: String = (0..8)
            .map(|k| format!("let d{k} = 0; while d{k} < i dec i - d{k} {{ d{k} += 1; }} "))
            .collect();
        let src = format!("fn count(n: i64) -> i64 req n >= 0 req n <= 100 ens ret == n {{ let i = 0; while i < n dec n - i {{ {body} i = i + 1; }} ret i; }}");
        for (code, example) in [
            ("E_POSTCOND_FAIL", src.clone()),
            (
                "E_INT_OVERFLOW",
                src.replace("ens ret == n", "")
                    .replace("i = i + 1", "let x = 0 - i; i = i + 1"),
            ),
            (
                "E_BOUNDS_UNPROVEN",
                src.replace("ens ret == n", "")
                    .replace("let i = 0", "let a = [0; 100]; let i = 0")
                    .replace("i = i + 1", "let x = a[i]; i = i + 1"),
            ),
        ] {
            let expected = example.replace("dec n - i {", "dec n - i inv 0 <= i && i <= n {");
            let d = single(&example);
            assert_eq!(d.code, code);
            assert_eq!(d.edits[0].applicability, Applicability::Certain);
            assert_eq!(apply(&example, &d), expected);
        }
        let bad = src.replace("ret == n", "ret > n");
        let ds = diagnose(&bad, "test.word", true);
        assert!(!ds.is_empty() && ds.iter().all(|d| d.edits.is_empty()));
    }

    #[test]
    fn recursive_measure_edit() {
        let src = "fn down(n:i64) -> i64 req n >= 0 { if n == 0 { ret 0; } ret down(n - 1); }";
        for good in [
            src.to_owned(),
            src.replace("n:i64) -> i64 req n >= 0", "n:i64{0..=100}) -> i64"),
        ] {
            let errors = diagnose(&good, "test.word", true);
            let d = errors
                .iter()
                .find(|d| d.code == "E_RECURSION_NON_TOTAL")
                .unwrap();
            assert_eq!(apply(&good, d), good.replace("{ if", "dec n { if"));
            assert_eq!(d.edits[0].applicability, Applicability::Certain);
        }
        for bad in [
            src.replace("n - 1", "n"),
            src.replace("n - 1", "n - 2"),
            src.replace("req n >= 0", ""),
            src.replace("ret down", "if n == 1 { ret down(n); } ret down"),
        ] {
            assert!(diagnose(&bad, "test.word", true)
                .iter()
                .all(|d| d.edits.is_empty()));
        }
    }

    #[test]
    fn recursive_measure_does_not_hide_independent_arithmetic_errors() {
        let src = "fn fact(n:i64) -> i64 req n >= 0 { if n == 0 { ret 1; } ret n * fact(n - 1); }";
        let errors = diagnose(src, "test.word", true);
        assert!(
            errors.iter().any(|d| d.code == "E_INT_OVERFLOW"),
            "{errors:?}"
        );
        let edit = errors
            .iter()
            .find(|d| d.code == "E_RECURSION_NON_TOTAL")
            .and_then(|d| d.edits.first())
            .unwrap_or_else(|| panic!("{errors:?}"));
        let mut fixed = src.to_string();
        fixed.replace_range(edit.start_byte..edit.end_byte, &edit.replacement);
        let after = diagnose(&fixed, "test.word", true);
        assert_eq!(after.len(), 1, "{after:?}");
        assert_eq!(after[0].code, "E_INT_OVERFLOW");
    }

    #[test]
    fn wave34_for_prefix_sum() {
        let src = "fn total(view xs:Slice<i64>,n:i64) -> i64 req 0 <= n && n <= 100 && n <= xs.len
            req forall j in 0..n => 0 <= xs[j] && xs[j] <= 7
            ens 0 <= ret && ret <= n * 7 {
                let acc = 0;
                for i in 0..n { acc += xs[i]; }
                ret acc;
            }";
        let errors = diagnose(src, "test.word", true);
        let d = errors
            .iter()
            .find(|d| !d.edits.is_empty())
            .unwrap_or_else(|| panic!("{errors:?}"));
        assert_eq!(d.edits[0].applicability, Applicability::Certain);
        assert_eq!(
            apply(src, d),
            src.replace("0..n {", "0..n inv ((0 <= acc) && (acc <= (i * 7))) {")
        );
    }

    #[test]
    fn precision_prefix_sum_edit() {
        let src = "fn total(view xs:Slice<i64>,n:i64) -> i64 req 0 <= n && n <= 100 && n <= xs.len
            req forall j in 0..n => 0 <= xs[j] && xs[j] <= 7
            ens 0 <= ret && ret <= n * 7 {
                let i = 0; let acc = 0;
                while i < n inv 0 <= i && i <= n dec n - i { acc += xs[i]; i += 1; }
                ret acc;
            }";
        let errors = diagnose(src, "test.word", true);
        let d = errors
            .iter()
            .find(|d| !d.edits.is_empty())
            .unwrap_or_else(|| panic!("{errors:?}"));
        let repaired = apply(src, d);
        assert!(
            repaired.contains("0 <= acc") && repaired.contains("i * 7"),
            "{repaired}"
        );
    }

    #[test]
    fn accumulator_bound_edit() {
        let body: String = (0..8)
            .map(|k| format!("let d{k} = 0; while d{k} < i dec i - d{k} {{ d{k} += 1; }} "))
            .collect();
        let source = format!(
            "fn total(n:i64) -> i64 req 0 <= n && n <= 100 ens ret >= 0 {{
            let i = 0; let acc = 0;
            while i < n inv 0 <= i && i <= n dec n - i {{ {body} acc += 3; i += 1; }}
            ret acc;
        }}"
        );
        let errors = diagnose(&source, "test.word", true);
        let d = errors
            .iter()
            .find(|d| d.code == "E_INT_OVERFLOW")
            .unwrap_or_else(|| panic!("{errors:?}"));
        let repaired = apply(&source, d);
        assert!(
            repaired.contains("0 <= acc") && repaired.contains("i * 3"),
            "{repaired}"
        );
        assert_eq!(d.edits[0].applicability, Applicability::Certain);
        let post = source.replace("dec n - i", "inv acc <= i * 3 dec n - i");
        let d = single(&post);
        assert_eq!(d.code, "E_POSTCOND_FAIL");
        assert!(apply(&post, &d).contains("0 <= acc"));
        let bad = source.replace("ret >= 0", "ret > 0");
        assert!(diagnose(&bad, "test.word", true)
            .iter()
            .all(|d| d.edits.is_empty()));
    }

    #[test]
    fn wave36_constant_range_repairs() {
        let nested: String = (0..8)
            .map(|k| format!("let d{k} = 0; while d{k} < i dec i - d{k} {{ d{k} += 1; }} "))
            .collect();
        for n in [4, 8] {
            for body in [
                format!("for i in 0..{n} {{{nested} total = total + 3;}}"),
                format!(
                    "let i=0; while i < {n} dec {n} - i {{{nested} total = total + 3; i = i + 1;}}"
                ),
            ] {
                let src = format!(
                    "fn sum()->i64 ens ret == {} {{let total=0; {body} ret total;}}",
                    n * 3
                );
                let errors = diagnose(&src, "sum.word", true);
                let d = errors
                    .iter()
                    .find(|d| !d.edits.is_empty())
                    .unwrap_or_else(|| panic!("{src} {errors:?}"));
                let repaired = apply(&src, d);
                assert!(
                    repaired.contains("inv ") && repaired.contains("i * 3"),
                    "{repaired}"
                );
            }
        }
    }

    #[test]
    fn wave36_literal_prefix_sum_repair() {
        let src = "fn total(view xs:Slice<i64>) -> i64 req 4 <= xs.len
            req forall j in 0..4 => 0 <= xs[j] && xs[j] <= 7
            ens 0 <= ret && ret <= 28 {
                let acc = 0;
                for i in 0..4 { acc += xs[i]; }
                ret acc;
            }";
        let errors = diagnose(src, "sum.word", true);
        let d = errors
            .iter()
            .find(|d| !d.edits.is_empty())
            .unwrap_or_else(|| panic!("{errors:?}"));
        assert!(apply(src, d).contains("i * 7"));
    }
}
