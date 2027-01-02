mod copy;
mod for_loop;
pub mod lexer;
mod origins;
pub mod parser;

pub use parser::{fold_module_consts, ParseIssue, Parser, MAX_PARSE_DEPTH};

#[cfg(test)]
mod gate_v12_tests;

#[cfg(test)]
mod tests {
    use crate::fold_module_consts;
    use crate::lexer::{tokenize, TokenKind};
    use crate::parser::Parser;
    use std::collections::{BTreeMap, HashSet};
    use word_ast::*;

    fn parse(src: &str) -> Result<Program, String> {
        let tokens = tokenize(src)?;
        let mut p = Parser::new(tokens);
        p.parse_program()
    }

    #[test]
    fn migration_hints_point_to_word_syntax() {
        for (src, hints) in [
            ("pub trait Read {}", &["iface", "impl"][..]),
            ("mod net;", &["use"]),
            ("async fn f() {}", &["synchronous"]),
            ("fn f(x: dyn Read) {}", &["static generics", "iface"]),
        ] {
            let error = parse(src).unwrap_err();
            assert!(hints.iter().all(|hint| error.contains(hint)), "{error}");
        }
        parse("fn f(dyn:i64) -> i64 { let trait = dyn; ret trait; }").unwrap();
    }

    #[test]
    fn implication_binds_below_or_and_associates_right() {
        let tokens = tokenize("a || b ==> c\n  ==> d || e").unwrap();
        let expr = Parser::new_with_file(tokens, 7)
            .parse_complete_expr()
            .unwrap();
        assert_eq!(expr.to_source(), "((!(a || b)) || ((!c) || (d || e)))");
        let ExprKind::BinOp(BinOp::Or, negated, right) = &expr.kind else {
            panic!()
        };
        assert_eq!(expr.span, Span::with_file(7, 1, 8));
        parse("fn f(x:i64, y:i64) req x > 0 && y > 0 ==> x + y > 0 {}").unwrap();
        parse(
            "fn f(a:bool,b:bool) -> bool { ret match a { true if a ==> b => true, _ => false }; }",
        )
        .unwrap();
        assert_eq!(negated.span, expr.span);
        assert_eq!(right.span, Span::with_file(7, 2, 3));
        assert!(Parser::new(tokenize("a == > b").unwrap())
            .parse_complete_expr()
            .is_err());
    }

    #[test]
    fn ghost_fields_are_erased_from_layout_and_have_typed_defaults() {
        let p = parse(
            "struct Buffer { len: i64, ghost items: Seq<i64>, ghost n: i64, ghost ready: bool }
             model count: i64 = seq_len(items)
             inv count == len
             struct Table { model size: i64 = 0 }
             ghost model entries: Map<i64, bool>
             ghost model version: i64 = 3
             ghost fn copy(xs: Seq<i64>) -> Seq<i64> { ret xs; }
             lemma fn check(t: Map<i64, bool>) { assert(map_len_spec(t) >= 0); }
             fn ordinary() {}",
        )
        .unwrap();
        let buf = &p.structs[0];
        assert_eq!(buf.fields, [("len".into(), Type::I64)]);
        assert_eq!(buf.defaults.len(), 1);
        assert_eq!(buf.field_ranges.len(), 1);
        assert_eq!(buf.collection_kind(), Some(CollectionKind::Vector));
        assert_eq!(buf.invariants[0].to_source(), "(count == len)");
        let models = |s: &StructDecl| {
            s.models
                .iter()
                .map(|m| (m.is_ghost, m.expr.to_source()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            models(buf),
            [
                (true, "seq_empty()".into()),
                (true, "0".into()),
                (true, "false".into()),
                (false, "seq_len(items)".into())
            ]
        );
        let table = &p.structs[1];
        assert!(table.fields.is_empty());
        assert_eq!(table.collection_kind(), Some(CollectionKind::Map));
        assert_eq!(
            models(table),
            [
                (false, "0".into()),
                (true, "map_empty()".into()),
                (true, "3".into())
            ]
        );
        assert!(!p.has_generics());
        let ghost = &p.functions[0];
        assert!(ghost.is_ghost && ghost.is_proof() && !ghost.is_lemma);
        assert_eq!(ghost.ret_ty.display(), "Seq<i64>");
        let lemma = &p.functions[1];
        assert!(lemma.is_lemma && lemma.is_proof() && !lemma.is_ghost);
        assert!(!p.functions[2].is_proof());
        let generic = parse("struct Box<T> { ghost xs: Seq<T> = seq_empty() }").unwrap();
        assert!(generic.has_generics());
        assert!(generic.structs[0].models[0].is_ghost);
    }

    #[test]
    fn key_is_contextual_before_a_computed_model_name() {
        let p = parse(
            "struct Bytes { ghost items: Seq<u8> }
             struct K { bytes: Bytes, field: i64 }
             model key units: Seq<u8> = bytes.items
             model key: i64 = field
             fn f(key: i64) -> i64 { ret key; }",
        )
        .unwrap();
        let models = &p.structs[1].models;
        assert!(models[0].is_key && !models[0].is_ghost);
        assert_eq!(models[0].name, "units");
        assert_eq!(models[0].expr.to_source(), "bytes.items");
        assert!(!models[1].is_key);
        assert_eq!(models[1].name, "key");
        assert!(parse("struct K {} ghost model key units: Seq<u8>").is_err());
        assert!(parse("struct K { ghost key units: Seq<u8> }").is_err());
    }

    #[test]
    fn model_discovery_requires_a_unique_collection() {
        let p = parse(
            "struct Vec { ghost: i64, model: bool }
             struct State { ghost first: Seq<i64>, ghost second: Seq<i64> }
             struct View { buf: State } model contents: Seq<i64> = buf.first",
        )
        .unwrap();
        assert_eq!(p.structs[0].fields.len(), 2);
        assert_eq!(p.structs[0].collection_kind(), None);
        assert_eq!(p.structs[1].collection_kind(), None);
        assert_eq!(p.structs[2].collection_kind(), Some(CollectionKind::Vector));
        assert!(!p.structs[2].models[0].is_ghost);
    }

    #[test]
    fn ghost_updates_keep_their_place_and_declaration_distinct() {
        let p = parse(
            "struct Buffer { ghost items: Seq<i64> }
             impl Buffer {
                 ghost fn count(self) -> i64 { ret seq_len(self.items); }
                 fn push(inout self, x: i64) {
                     ghost let n: i64 = 0;
                     ghost n = n + 1;
                     ghost self.items = seq_push(self.items, x);
                     assert(n == 1);
                     assert(n == 0);
                 }
             }",
        )
        .unwrap();
        assert!(p.functions[0].is_ghost);
        let body = &p.functions[1].body;
        assert!(matches!(
            &body[0].kind,
            StmtKind::GhostLet {
                update: false,
                ty: Type::I64,
                ..
            }
        ));
        for (s, target, expr) in [
            (&body[1], "n", "(n + 1)"),
            (&body[2], "self.items", "seq_push(self.items, x)"),
        ] {
            let StmtKind::GhostLet {
                update: true,
                name,
                ty: Type::Infer,
                value,
            } = &s.kind
            else {
                panic!()
            };
            assert_eq!(name, target);
            assert_eq!(value.to_source(), expr);
        }
        for src in [
            "fn f() { ghost let n = 0; }",
            "fn f() { ghost n: i64 = 0; }",
            "fn f() { ghost self. = 1; }",
            "fn f() { ghost let self.n: i64 = 1; }",
            "struct S { ghost xs: Seq<i64, i64> }",
            "struct S {} ghost model m: Map<i64>",
            "struct S { ghost value: [i64; 2] }",
            "struct S {} model missing: bool",
            "fn f() -> Map<i64, bool> { ret map_empty(); }",
        ] {
            assert!(parse(src).is_err(), "{src}");
        }
    }

    #[test]
    fn postcondition_match_binds_payloads_in_expression_arms() {
        let p = parse(
            "struct Buffer { len: i64 }
             enum Result { Ok(i64), Err(i64) }
             fn f(buf: Buffer) -> Result
             ens match ret { Result::Ok(n) => n >= 0 && n <= buf.len, Result::Err(_) => true }
             { ret Result::Ok(0); }",
        )
        .unwrap();
        let ExprKind::MatchExpr { scrutinee, arms } = &p.functions[0].ensures[0].kind else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), "ret");
        assert_eq!(arms.len(), 2);
        assert_eq!(arms[0].binding.as_deref(), Some("n"));
        assert!(arms[1].binding.is_none());
        for (arm, expected) in arms.iter().zip(["((n >= 0) && (n <= buf.len))", "true"]) {
            let [Stmt {
                kind: StmtKind::Expr(e),
                ..
            }] = arm.body.as_slice()
            else {
                panic!()
            };
            assert_eq!(e.to_source(), expected);
        }
        assert!(parse("fn f() -> i64 ens match ret { _ => } { ret 0; }").is_err());
    }

    #[test]
    fn collection_ghosts_entry_indices_and_structural_measures_keep_their_syntax() {
        let p = parse(
            "enum Tree { Leaf(i64) }
             fn f(t: Tree, xs: Slice<i64>, i: i64)
             ens old(xs[i]) == xs[i]
             dec t {
                 ghost let s: Seq<i64> = seq_view(xs);
                 ghost let m: Map<i64, bool> = map_put(map_empty(), i, true);
                 assert(perm(xs, s));
             }",
        )
        .unwrap();
        let f = &p.functions[0];
        assert!(matches!(&f.decreases.as_ref().unwrap().kind, ExprKind::Var(name) if name == "t"));
        assert_eq!(f.ensures[0].to_source(), "(old(xs[i]) == xs[i])");
        for (stmt, expected) in f.body.iter().zip(["Seq<i64>", "Map<i64, bool>"]) {
            let StmtKind::GhostLet { ty, .. } = &stmt.kind else {
                panic!()
            };
            assert_eq!(ty.display(), expected);
        }
        assert!(!p.has_generics());
        for source in [
            "fn f(x: Seq<i64>) {}",
            "fn f() { let m: Map<bool, i64> = map_empty(); }",
        ] {
            assert!(parse(source).is_err());
        }
    }

    #[test]
    fn bounded_proofs_roundtrip_with_implication_and_nested_shadowing() {
        let p = parse(
            "pub lemma fn range(n: i64)
            req forall i in 0..n - 1 => i > 0 => (exists i in i..=n => i == n)
            { ghost let saved: i64 = n; assert(saved == n); }",
        )
        .unwrap();
        let f = &p.functions[0];
        assert!(f.is_pub && f.is_lemma);
        assert!(
            matches!(&f.body[0].kind, StmtKind::GhostLet { name, ty: Type::I64, .. } if name == "saved")
        );
        let src = f.requires[0].to_source();
        let roundtrip = Parser::new(tokenize(&src).unwrap())
            .parse_complete_expr()
            .unwrap();
        assert_eq!(roundtrip.to_source(), src);
        assert!(matches!(
            roundtrip.kind,
            ExprKind::Quantifier {
                forall: true,
                inclusive: false,
                ..
            }
        ));
        let p = parse("fn f(x: i64{forall i in 0..v => i < v}) {}").unwrap();
        assert!(matches!(
            p.functions[0].params[0].refinement.as_ref().unwrap().kind,
            ExprKind::Quantifier { .. }
        ));
        for bad in [
            "lemma f() {}",
            "fn f() { ghost let x = 3; }",
            "fn f() req forall i in 0..3 {}",
            "fn f() req exists i in 0 => true {}",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn quantifier_alias_bounds_fold_before_binding_the_body() {
        let p = parse(
            "const N: i64 = 3 type Prefix = i64{forall N in 0..N => N < v} fn f(x: Prefix) {}",
        )
        .unwrap();
        let pred = p.functions[0].params[0].refinement.as_ref().unwrap();
        assert_eq!(pred.to_source(), "(forall N in 0..3 => (N < v))");
        assert!(parse("type T = i64{exists i in 0..v => i == outside}").is_err());
    }

    fn parse_with_file(src: &str, file_id: u32) -> Result<Program, String> {
        let tokens = tokenize(src)?;
        let mut p = Parser::new_with_file(tokens, file_id);
        p.parse_program()
    }

    fn folded(files: &[&str], known: &BTreeMap<String, ExprKind>) -> BTreeMap<String, ExprKind> {
        let tokens: Vec<_> = files.iter().map(|f| tokenize(f).unwrap()).collect();
        let slices: Vec<&[_]> = tokens.iter().map(Vec::as_slice).collect();
        fold_module_consts(&slices, known)
    }

    fn int(value: &ExprKind) -> i64 {
        match value {
            ExprKind::Int(n) => *n,
            ExprKind::Cast(inner, _) => int(&inner.kind),
            other => panic!("not an integer: {other:?}"),
        }
    }

    #[test]
    fn fold_module_consts_crosses_files_in_any_order() {
        let a = "const A: i64 = B + 1 const C: u8 = 3 const SELF: i64 = LOOP
                 const F: f32 = 0.1 type Ignored = i64 { v < MISSING }";
        let b = "const B: Small = D + C as i64 const LOOP: i64 = SELF
                 const G: f64 = F as f64 type Small = Byte";
        let c = "const D: i64 = 4 type Byte = u8 const E: i64 = A + dep::N + N";
        let known: BTreeMap<String, ExprKind> = [
            ("N".into(), ExprKind::Int(100)),
            ("dep::N".into(), ExprKind::Int(1000)),
        ]
        .into();
        let forward = folded(&[a, b, c], &known);
        for other in [folded(&[c, b, a], &known), folded(&[b, a, c], &known)] {
            let text = |m: &BTreeMap<String, ExprKind>| {
                m.iter()
                    .map(|(k, v)| {
                        let e = Expr {
                            kind: v.clone(),
                            span: Span::new(1, 1),
                        };
                        format!("{k}={}", e.to_source())
                    })
                    .collect::<Vec<_>>()
            };
            assert_eq!(text(&forward), text(&other));
        }
        assert_eq!(
            forward.keys().collect::<Vec<_>>(),
            ["A", "B", "C", "D", "E", "F", "G"]
        );
        assert_eq!(int(&forward["A"]), 8);
        assert_eq!(int(&forward["E"]), 1108);
        assert!(matches!(&forward["B"], ExprKind::Cast(_, Type::U8)));
        assert!(matches!(&forward["C"], ExprKind::Cast(_, Type::U8)));
        let ExprKind::Cast(inner, Type::F32) = &forward["F"] else {
            panic!()
        };
        assert!(matches!(inner.kind, ExprKind::Float(bits) if bits == (0.1_f32 as f64).to_bits()));
    }

    #[test]
    fn fold_module_consts_tolerates_malformed_files_and_shadows_known() {
        let known: BTreeMap<String, ExprKind> = [("X".into(), ExprKind::Int(1))].into();
        for broken in [
            "const",
            "const Y",
            "const Y: i64 =",
            "type T = i64 {",
            "const Y: [",
            "} ) const",
        ] {
            let out = folded(&[broken, "const Z: i64 = X + 1"], &known);
            assert_eq!(out.keys().collect::<Vec<_>>(), ["Z"], "{broken}");
        }
        assert!(folded(&["const X: i64 = nope", "const Z: i64 = X"], &known).is_empty());
        assert!(fold_module_consts(&[&[]], &known).is_empty());
        assert_eq!(
            int(&folded(&["const W: i64 = v + 1", "const v: i64 = 2"], &known)["W"]),
            3
        );
    }

    #[test]
    fn bound_module_consts_bind_alias_refinements_at_definition() {
        let src = "type Small = i64 { v < LIMIT }
                   fn f(LIMIT: i64, x: Small) { let LIMIT = 5; let y: Small = x; }";
        assert!(parse(src)
            .unwrap_err()
            .contains("cannot fold module const 'LIMIT'"));
        let consts = folded(
            &["pub const LIMIT: i64 = BASE const BASE: i64 = 10"],
            &BTreeMap::new(),
        );
        let mut p = Parser::new(tokenize(src).unwrap());
        p.bind_module_consts(consts);
        let program = p.parse_program().unwrap();
        let (_, bound) = p.bound_alias("Small").unwrap();
        assert_eq!(bound.as_ref().unwrap().to_source(), "(v < 10)");
        let f = &program.functions[0];
        let StmtKind::Let { refinement, .. } = &f.body[1].kind else {
            panic!()
        };
        for pred in [&f.params[1].refinement, refinement] {
            assert_eq!(pred.as_ref().unwrap().to_source(), "(v < 10)");
        }
        assert_eq!(int(p.bound_const("LIMIT").unwrap()), 10);
        assert!(p.bound_const("x").is_none());
    }

    #[test]
    fn bound_module_consts_never_replace_other_names() {
        for src in [
            "type T = i64 { v < n } fn f(n: i64, x: T) {}",
            "struct S { n: i64 } type T = i64 { v < n }",
            "fn g<n>(x: T) {} type T = i64 { v < n }",
        ] {
            let mut p = Parser::new(tokenize(src).unwrap());
            p.bind_module_consts([("LIMIT".to_string(), ExprKind::Int(10))]);
            assert!(
                p.parse_program()
                    .unwrap_err()
                    .contains("cannot fold module const 'n'"),
                "{src}"
            );
        }
    }

    #[test]
    fn declared_consts_shadow_bound_consts() {
        let bound = || {
            [
                ("N".to_string(), ExprKind::Int(7)),
                ("M".to_string(), ExprKind::Int(2)),
            ]
        };
        let src = "type T = i64 { v < N } fn f(x: T, a: [i64; M], b: [i64; N]) {} const N: i64 = 7";
        let mut p = Parser::new(tokenize(src).unwrap());
        p.bind_module_consts(bound());
        let program = p.parse_program_raw().unwrap();
        let params = &program.functions[0].params;
        assert_eq!(
            params[0].refinement.as_ref().unwrap().to_source(),
            "(v < 7)"
        );
        assert!(matches!(&params[1].ty, Type::Array(_, 2)));
        assert!(matches!(&params[2].ty, Type::NamedArray(_, n) if n == "N"));
        assert_eq!(int(p.bound_const("N").unwrap()), 7);

        let mut p = Parser::new(tokenize("type T = i64 { v < N } const N: i64 = nope").unwrap());
        p.bind_module_consts(bound());
        assert!(p
            .parse_program()
            .unwrap_err()
            .contains("cannot fold module const 'N'"));
        assert!(p.bound_const("N").is_none());
    }

    #[test]
    fn bound_qualified_consts_fold_and_bind() {
        let src = "const X: i64 = a::LIMIT + 1 type T = i64 { v < a::LIMIT && v < X }
                   fn f(x: T) {}";
        let mut p = Parser::new(tokenize(src).unwrap());
        p.bind_module_consts([("a::LIMIT".to_string(), ExprKind::Int(10))]);
        let program = p.parse_program().unwrap();
        let pred = program.functions[0].params[0].refinement.as_ref().unwrap();
        assert_eq!(pred.to_source(), "((v < 10) && (v < 11))");
        assert_eq!(crate::MAX_PARSE_DEPTH, 48);
    }

    #[test]
    fn alias_predicates_bind_before_parameter_and_local_scopes() {
        let src = "fn early(x: Limit) {} type Limit = i64 { v < BOUND }
                   type Narrow = Limit { v > 0 }
                   fn late(BOUND: i64, x: Limit) -> Narrow {
                       let BOUND = 123; let y: Limit = x; ret y
                   }
                   const BOUND: I = BASE + 2 const BASE: I = 8 type I = i64";
        let p = parse(src).unwrap();
        let late = &p.functions[1];
        let StmtKind::Let { refinement, .. } = &late.body[1].kind else {
            panic!()
        };
        for pred in [
            &p.functions[0].params[0].refinement,
            &late.params[1].refinement,
            refinement,
        ] {
            assert_eq!(pred.as_ref().unwrap().to_source(), "(v < 10)");
        }
        assert_eq!(
            late.ret_refinement.as_ref().unwrap().to_source(),
            "((v < 10) && (v > 0))"
        );
    }

    #[test]
    fn alias_bound_preserves_signed_shift_width() {
        let p = parse(
            "const A: i8 = 64; const B: i8 = (A << 1) >> 1;
             type T = i8 { v >= B } fn f(x: T) {}",
        )
        .unwrap();
        let pred = p.functions[0].params[0].refinement.as_ref().unwrap();
        let ExprKind::BinOp(BinOp::Ge, _, bound) = &pred.kind else {
            panic!()
        };
        assert_eq!(int(&bound.kind), -64);
    }

    #[test]
    fn folded_shifts_respect_promotion_and_literal_cache_limits() {
        let out = folded(
            &["const A: u8 = 255; const B: u8 = A >> 8;
               const C: i64 = (A as i64) << 8; const F: u8 = A << 8; const G: u8 = A << 1;
               const D: u64 = 1 << 63;
               const E: i8 = (64 << 1) >> 1;"],
            &BTreeMap::new(),
        );
        assert!(!out.contains_key("B"));
        assert_eq!(int(&out["C"]), 65_280);
        assert!(!out.contains_key("F"));
        assert_eq!(int(&out["G"]), 254);
        assert!(!out.contains_key("D"));
        assert_eq!(int(&out["E"]), 64);
    }

    #[test]
    fn alias_const_casts_fold_or_fail_closed() {
        let p = parse("const N: i64 = 10.9 as i64 type T = i64 { v < N } fn f(N: i64, x: T) {}")
            .unwrap();
        assert_eq!(
            p.functions[0].params[1]
                .refinement
                .as_ref()
                .unwrap()
                .to_source(),
            "(v < 10)"
        );
        for init in ["missing", "1 / 0", "9223372036854775807 + 1", "N"] {
            let src =
                format!("type T = i64 {{ v < N }} fn f(N: i64, x: T) {{}} const N: i64 = {init}");
            assert!(parse(&src)
                .unwrap_err()
                .contains("cannot fold module const 'N'"));
        }
    }

    #[test]
    fn bound_alias_exports_keep_definition_scope() {
        let mut module =
            Parser::new(tokenize("pub type T = i64 { v < N } const N: i64 = 7").unwrap());
        let raw = module.parse_program_raw().unwrap();
        assert_eq!(
            raw.type_aliases[0].refinement.as_ref().unwrap().to_source(),
            "(v < N)"
        );
        let mut importer = Parser::with_known_types(
            tokenize("const N: i64 = 99 fn f(N: i64, x: T) {}").unwrap(),
            [("T".into(), module.bound_alias("T").unwrap().clone())].into(),
            HashSet::new(),
            HashSet::new(),
        );
        let p = importer.parse_program_raw().unwrap();
        assert_eq!(
            p.functions[0].params[1]
                .refinement
                .as_ref()
                .unwrap()
                .to_source(),
            "(v < 7)"
        );
    }

    #[test]
    fn f32_declarations_and_casts_round_before_widening() {
        let src = "const X: f32 = 0.1 const Y: f64 = X as f64
                   const Z: f64 = (0.1 as f32) as f64
                   const B: bool = Y == 0.1
                   type T = f64 { v < Y || v < Z || B } fn f(x: T) {}";
        let p = parse(src).unwrap();
        let pred = p.functions[0].params[0].refinement.as_ref().unwrap();
        let ExprKind::BinOp(BinOp::Or, pair, b) = &pred.kind else {
            panic!()
        };
        assert!(matches!(b.kind, ExprKind::Bool(false)));
        let ExprKind::BinOp(BinOp::Or, a, b) = &pair.kind else {
            panic!()
        };
        for cmp in [a, b] {
            let ExprKind::BinOp(BinOp::Lt, _, limit) = &cmp.kind else {
                panic!()
            };
            let ExprKind::Cast(inner, Type::F64) = &limit.kind else {
                panic!()
            };
            assert!(
                matches!(inner.kind, ExprKind::Float(bits) if bits == (0.1_f32 as f64).to_bits())
            );
        }
    }

    #[test]
    fn long_const_chain_folds_left_to_right() {
        let src = format!(
            "const N: i64 = 3000{} struct S {{ x: [u8; N] }}
                           type T = i64 {{ v < N }} fn f(x: T) {{}}",
            " - 1".repeat(2000)
        );
        let p = parse(&src).unwrap();
        assert_eq!(
            p.structs[0].fields[0].1,
            Type::Array(Box::new(Type::U8), 1000)
        );
        assert_eq!(
            p.functions[0].params[0]
                .refinement
                .as_ref()
                .unwrap()
                .to_source(),
            "(v < 1000)"
        );
    }

    #[test]
    fn expression_height_is_cumulative_but_not_a_node_budget() {
        let chain = format!("x{}", " + x".repeat(2000));
        let wide = format!("fn f(x: i64) {{ ret g({chain}, {chain}) }}");
        Parser::new(tokenize(&wide).unwrap())
            .parse_program_raw()
            .unwrap();
        for expr in [
            format!("(({chain}){}){}", " + x".repeat(30), " + x".repeat(30)),
            format!("({chain}){}", " + x".repeat(48)),
            format!("-g(a[{chain}]){}", " + x".repeat(46)),
            format!("(if b {{ {chain} }} else {{ x }}){}", " + x".repeat(48)),
        ] {
            for src in [
                format!("fn f() {{ ret {expr} }}"),
                format!("fn f() req {expr} {{}} "),
            ] {
                let err = Parser::new(tokenize(&src).unwrap())
                    .parse_program_raw()
                    .unwrap_err();
                assert!(err.contains("expression nesting depth"), "{err}");
            }
        }
    }

    #[test]
    fn test_parser_file_id_propagation() {
        let prog = parse_with_file("pub fn main() -> i64 { ret 0 }", 9).unwrap();
        assert_eq!(prog.functions.len(), 1);
        assert_eq!(prog.functions[0].span.file_id, 9);
        assert_eq!(prog.functions[0].body[0].span.file_id, 9);
    }

    #[test]
    fn test_pub_visibility_all_decls() {
        let src = r#"
            pub const MAX_LEN: i64 = 128;
            const PRIV_LEN: i64 = 16
            pub resource Fd [Open, Closed]
            pub struct Packet { len: i64 }
            struct PrivStruct { a: u8 }
            pub enum Status { Ok = 200, Err = 500 }
            pub type Byte = u8;
            pub fn handle(p: Packet) -> Status {
                ret Status::Ok
            }
            fn helper() -> i64 { ret 1 }
        "#;
        let prog = parse(src).unwrap();
        assert_eq!(prog.consts.len(), 2);
        assert!(prog.consts[0].is_pub);
        assert!(!prog.consts[1].is_pub);
        assert!(prog.resources[0].is_pub);
        assert!(prog.structs[0].is_pub);
        assert!(!prog.structs[1].is_pub);
        assert!(prog.enums[0].is_pub);
        assert!(prog.type_aliases[0].is_pub);
        assert!(prog.functions[0].is_pub);
        assert!(!prog.functions[1].is_pub);

        // `pub use` should be rejected
        assert!(parse("pub use aether::foo;").is_err());
    }

    #[test]
    fn test_use_declarations() {
        let src = r#"
            use aether_core::Request;
            use aether_http::{Header, Response,};
            use aether_net::*;
            use bare_mod::single
            fn main() -> i64 { ret 0 }
        "#;
        let prog = parse(src).unwrap();
        assert_eq!(prog.uses.len(), 4);
        assert_eq!(prog.uses[0].crate_name, "aether_core");
        assert_eq!(prog.uses[0].symbols, vec!["Request"]);
        assert_eq!(prog.uses[1].crate_name, "aether_http");
        assert_eq!(prog.uses[1].symbols, vec!["Header", "Response"]);
        assert_eq!(prog.uses[2].crate_name, "aether_net");
        assert_eq!(prog.uses[2].symbols, vec!["*"]);
        assert_eq!(prog.uses[3].crate_name, "bare_mod");
        assert_eq!(prog.uses[3].symbols, vec!["single"]);

        // Empty selective import should error
        assert!(parse("use foo::{};").is_err());
    }

    #[test]
    fn test_const_and_array_lengths_and_repeat() {
        let src = r#"
            const LOCAL_LEN: i64 = 16;
            const DOUBLE_LEN: i64 = LOCAL_LEN * 2;
            struct Buf {
                fixed: [u8; LOCAL_LEN],
                doubled: [u8; DOUBLE_LEN],
                remote: [u8; REMOTE_CONST],
            }
            fn make() -> i64 {
                let a: [u8; 16] = [0; 16];
                let b: [u8; LOCAL_LEN] = [1; LOCAL_LEN];
                let c: [u8; REMOTE_CONST] = [2; REMOTE_CONST];
                ret 0
            }
        "#;
        let prog = parse(src).unwrap();
        assert_eq!(prog.consts.len(), 2);

        let fields = &prog.structs[0].fields;
        assert_eq!(fields[0].1, Type::Array(Box::new(Type::U8), 16));
        assert_eq!(fields[1].1, Type::Array(Box::new(Type::U8), 32));
        assert_eq!(
            fields[2].1,
            Type::NamedArray(Box::new(Type::U8), "REMOTE_CONST".to_string())
        );

        let body = &prog.functions[0].body;
        match &body[0].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Array(Box::new(Type::U8), 16));
                assert_eq!(value.to_source(), "[0; 16]");
                assert!(matches!(value.kind, ExprKind::ArrayRepeat(_, 16)));
            }
            other => panic!("expected Let, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Array(Box::new(Type::U8), 16));
                assert!(matches!(value.kind, ExprKind::ArrayRepeat(_, 16)));
            }
            other => panic!("expected Let, got {:?}", other),
        }
        match &body[2].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(
                    *ty,
                    Type::NamedArray(Box::new(Type::U8), "REMOTE_CONST".to_string())
                );
                assert_eq!(value.to_source(), "[2; REMOTE_CONST]");
                assert!(matches!(
                    &value.kind,
                    ExprKind::ArrayRepeatConst(_, name) if name == "REMOTE_CONST"
                ));
            }
            other => panic!("expected Let, got {:?}", other),
        }

        // Negative local const array length must be rejected
        assert!(parse("const BAD: i64 = -1; struct X { a: [u8; BAD] }").is_err());
    }

    #[test]
    fn test_u8_and_slice_types() {
        let src = r#"
            fn process(buf: Slice<u8>, nested: Slice<Slice<u8>>, b: u8) -> bool {
                let x: i64 = 1;
                let y: i64 = 2;
                ret x < y && y > 0
            }
        "#;
        let prog = parse(src).unwrap();
        let f = &prog.functions[0];
        assert_eq!(f.params[0].ty, Type::Slice(Box::new(Type::U8)));
        assert_eq!(
            f.params[1].ty,
            Type::Slice(Box::new(Type::Slice(Box::new(Type::U8))))
        );
        assert_eq!(f.params[2].ty, Type::U8);
    }

    #[test]
    fn test_enum_discriminants_and_duplicate_rejection() {
        let src = r#"
            enum E { A = 10, B, C = 403, D }
            enum Auto { X, Y, Z }
            enum Signed { Neg = -2, NegOne, Zero }
        "#;
        let prog = parse(src).unwrap();
        assert_eq!(
            prog.enums[0].variants,
            vec![
                EnumVariantDecl {
                    name: "A".to_string(),
                    discriminant: 10,
                    payload: None
                },
                EnumVariantDecl {
                    name: "B".to_string(),
                    discriminant: 11,
                    payload: None
                },
                EnumVariantDecl {
                    name: "C".to_string(),
                    discriminant: 403,
                    payload: None
                },
                EnumVariantDecl {
                    name: "D".to_string(),
                    discriminant: 404,
                    payload: None
                },
            ]
        );
        assert!(!prog.enums[0].has_payloads());
        assert_eq!(
            prog.enums[1].variants,
            vec![
                EnumVariantDecl {
                    name: "X".to_string(),
                    discriminant: 0,
                    payload: None
                },
                EnumVariantDecl {
                    name: "Y".to_string(),
                    discriminant: 1,
                    payload: None
                },
                EnumVariantDecl {
                    name: "Z".to_string(),
                    discriminant: 2,
                    payload: None
                },
            ]
        );
        assert_eq!(
            prog.enums[2].variants,
            vec![
                EnumVariantDecl {
                    name: "Neg".to_string(),
                    discriminant: -2,
                    payload: None
                },
                EnumVariantDecl {
                    name: "NegOne".to_string(),
                    discriminant: -1,
                    payload: None
                },
                EnumVariantDecl {
                    name: "Zero".to_string(),
                    discriminant: 0,
                    payload: None
                },
            ]
        );

        // Explicit duplicate discriminant rejected
        let err1 = parse("enum Bad1 { A = 5, B = 5 }").unwrap_err();
        assert!(
            err1.contains("duplicate enum discriminant 5"),
            "got: {}",
            err1
        );

        // Implicit collision rejected
        let err2 = parse("enum Bad2 { A = 1, B = 0, C }").unwrap_err();
        assert!(
            err2.contains("duplicate enum discriminant 1"),
            "got: {}",
            err2
        );

        // Duplicate variant name rejected
        assert!(parse("enum Bad3 { A = 0, A = 1 }").is_err());

        // Overflow on implicit increment rejected
        assert!(parse("enum Bad4 { Max = 9223372036854775807, Next }").is_err());
    }

    #[test]
    fn test_struct_field_defaults() {
        let src = r#"
            struct Config {
                port: i64 = 8080,
                host_len: i64,
                tls: bool = false,
            }
        "#;
        let prog = parse(src).unwrap();
        let s = &prog.structs[0];
        assert_eq!(s.fields.len(), 3);
        assert_eq!(s.defaults.len(), 3);
        assert!(matches!(
            s.defaults[0].as_ref().map(|e| &e.kind),
            Some(ExprKind::Int(8080))
        ));
        assert!(s.defaults[1].is_none());
        assert!(matches!(
            s.defaults[2].as_ref().map(|e| &e.kind),
            Some(ExprKind::Bool(false))
        ));
    }

    #[test]
    fn test_nested_field_assign() {
        let src = r#"
            struct Inner { c: i64 }
            struct Outer { b: Inner, x: i64 }
            fn update(a: Outer) -> i64 {
                a.x = 1;
                a.b.c = 42;
                ret a.b.c
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        match &body[0].kind {
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                assert_eq!(target, "a");
                assert_eq!(fields, &vec!["x".to_string()]);
                assert!(matches!(value.kind, ExprKind::Int(1)));
            }
            other => panic!("expected FieldAssign, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                assert_eq!(target, "a");
                assert_eq!(fields, &vec!["b".to_string(), "c".to_string()]);
                assert!(matches!(value.kind, ExprKind::Int(42)));
            }
            other => panic!("expected FieldAssign, got {:?}", other),
        }
    }

    struct Inclusive<'a> {
        prelude: &'a [Stmt],
        invariants: Vec<String>,
        body: &'a [Stmt],
        exit: String,
    }

    fn inclusive_loop(guard: &Stmt) -> Inclusive<'_> {
        let StmtKind::If {
            then_body,
            else_body,
            ..
        } = &guard.kind
        else {
            panic!("expected range guard, got {:?}", guard.kind);
        };
        assert!(else_body.is_empty());
        let (last, prelude) = then_body.split_last().unwrap();
        let StmtKind::While {
            cond,
            invariants,
            body,
            ..
        } = &last.kind
        else {
            panic!(
                "inclusive loop must end the range guard, got {:?}",
                last.kind
            );
        };
        assert!(matches!(cond.kind, ExprKind::Bool(true)));
        let [rest @ .., exit_if, step] = body.as_slice() else {
            panic!("loop body lacks exit test and step: {:?}", body);
        };
        let StmtKind::If {
            cond: exit,
            then_body,
            else_body,
        } = &exit_if.kind
        else {
            panic!("expected last-iteration exit, got {:?}", exit_if.kind);
        };
        assert!(matches!(
            then_body.as_slice(),
            [Stmt {
                kind: StmtKind::Break,
                ..
            }]
        ));
        assert!(else_body.is_empty());
        let StmtKind::Assign { name, value } = &step.kind else {
            panic!("expected counter step, got {:?}", step.kind);
        };
        assert_eq!(value.to_source(), format!("({name} + 1)"));
        Inclusive {
            prelude,
            invariants: invariants.iter().map(Expr::to_source).collect(),
            body: rest,
            exit: exit.to_source(),
        }
    }

    fn statement_count(stmts: &[Stmt]) -> usize {
        stmts
            .iter()
            .map(|s| {
                1 + match &s.kind {
                    StmtKind::If {
                        then_body,
                        else_body,
                        ..
                    } => statement_count(then_body) + statement_count(else_body),
                    StmtKind::While { body, .. } => statement_count(body),
                    StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                        arms.iter().map(|a| statement_count(&a.body)).sum()
                    }
                    _ => 0,
                }
            })
            .sum()
    }

    #[test]
    fn nested_inclusive_loops_stay_linear_in_source_size() {
        for leaf in ["s = s + 1;", "if s > 3 { break; } s = s + 1;"] {
            let size = |depth: usize| {
                let mut src = String::from("fn f() -> i64 { let s = 0; ");
                for d in 0..depth {
                    src.push_str(&format!("for i{d} in 0..=1 {{ "));
                    if leaf.contains("break") {
                        src.push_str("if s > 9 { break; } ");
                    }
                }
                src.push_str(leaf);
                src.push_str(&"}".repeat(depth));
                src.push_str(" ret s }");
                statement_count(&parse(&src).unwrap().functions[0].body)
            };
            let step = size(3) - size(2);
            assert_eq!(
                size(12) - size(11),
                step,
                "per-level cost must be constant for {leaf}"
            );
        }
    }

    #[test]
    fn test_for_exclusive_and_inclusive_desugaring() {
        let src = r#"
            fn sum_loops(n: i64) -> i64 {
                let acc: i64 = 0;
                for i in 0..n inv acc >= 0 {
                    acc = acc + i;
                }
                for j in 0..=n inv acc >= 0 {
                    acc = acc + j;
                }
                ret acc
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        // 1 (let acc) + 3 (first for) + 3 (second for) + 1 (ret) = 8 statements
        assert_eq!(body.len(), 8);

        assert!(matches!(&body[1].kind, StmtKind::Let { name, .. } if name == "__for_lo_0"));
        assert!(matches!(&body[2].kind, StmtKind::Let { name, .. } if name == "__for_hi_0"));
        match &body[3].kind {
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                assert_eq!(cond.to_source(), "(__for_lo_0 < __for_hi_0)");
                assert!(else_body.is_empty());
                assert_eq!(then_body.len(), 2);
                assert!(matches!(&then_body[0].kind, StmtKind::Let { name, .. } if name == "i"));
                match &then_body[1].kind {
                    StmtKind::While {
                        test_prefix,
                        cond,
                        invariants,
                        decreases,
                        body,
                    } => {
                        assert!(test_prefix.is_empty());
                        assert_eq!(cond.to_source(), "(i < __for_hi_0)");
                        assert_eq!(invariants.len(), 3);
                        assert_eq!(invariants[0].to_source(), "(i >= __for_lo_0)");
                        assert_eq!(invariants[1].to_source(), "(i <= __for_hi_0)");
                        assert_eq!(invariants[2].to_source(), "(acc >= 0)");
                        assert_eq!(decreases.as_ref().unwrap().to_source(), "(__for_hi_0 - i)");
                        assert_eq!(body.len(), 2);
                        assert!(
                            matches!(&body[1].kind, StmtKind::Assign { name, value } if name == "i" && value.to_source() == "(i + 1)")
                        );
                    }
                    other => panic!("expected While, got {:?}", other),
                }
            }
            other => panic!("expected If, got {:?}", other),
        }

        assert!(matches!(&body[4].kind, StmtKind::Let { name, .. } if name == "__for_lo_1"));
        assert!(matches!(&body[5].kind, StmtKind::Let { name, .. } if name == "__for_hi_1"));
        let second = inclusive_loop(&body[6]);
        assert!(
            matches!(second.prelude, [Stmt { kind: StmtKind::Let { name, .. }, .. }] if name == "j")
        );
        assert_eq!(
            second.invariants,
            ["(j >= __for_lo_1)", "(j <= __for_hi_1)", "(acc >= 0)"]
        );
        assert_eq!(second.body.len(), 1);
        assert_eq!(second.exit, "(j >= __for_hi_1)");
    }

    #[test]
    fn test_match_expressions_in_let_and_ret() {
        let src = r#"
            enum Code { Ok = 200, NotFound = 404 }
            fn map_code(c: Code) -> i64 {
                let x: i64 { v > 0 } = match c {
                    Code::Ok => 1,
                    _ => {
                        let tmp: i64 = 2;
                        tmp + 1
                    },
                };
                ret match x {
                    1 => 100,
                    _ => {
                        let z: i64 = 5;
                        z + 1
                    }
                };
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        // Single LetMatch stmt + ret Match stmt = 2 statements (NO dummy zero-init Let!)
        assert_eq!(body.len(), 2);
        match &body[0].kind {
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                refinement,
                scrutinee,
                arms,
            } => {
                assert_eq!(name, "x");
                assert_eq!(*ownership, Ownership::Copy);
                assert_eq!(*ty, Type::I64);
                assert_eq!(refinement.as_ref().unwrap().to_source(), "(v > 0)");
                assert_eq!(scrutinee.to_source(), "c");
                assert_eq!(arms.len(), 2);
                assert_eq!(arms[0].body.len(), 1);
                assert!(matches!(
                    &arms[0].body[0].kind,
                    StmtKind::Expr(Expr {
                        kind: ExprKind::Int(1),
                        ..
                    })
                ));
                assert!(arms[1].pattern.is_none());
                assert_eq!(arms[1].body.len(), 2);
                assert!(
                    matches!(&arms[1].body[0].kind, StmtKind::Let { name, .. } if name == "tmp")
                );
                assert!(matches!(
                    &arms[1].body[1].kind,
                    StmtKind::Expr(e) if e.to_source() == "(tmp + 1)"
                ));
            }
            other => panic!("expected LetMatch, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::Match { arms, .. } => {
                assert_eq!(arms.len(), 2);
                assert!(matches!(
                    &arms[0].body[0].kind,
                    StmtKind::Return(Expr {
                        kind: ExprKind::Int(100),
                        ..
                    })
                ));
                assert_eq!(arms[1].body.len(), 2);
                assert!(matches!(&arms[1].body[1].kind, StmtKind::Return(_)));
            }
            other => panic!("expected Match, got {:?}", other),
        }
    }

    #[test]
    fn test_multiline_strings_and_spans() {
        let src = "let a = \"\"\"hello\nworld\"\"\"\nlet b = 1\nlet c = \"\"\"x\ny\"\"\" + 2";
        let tokens = tokenize(src).unwrap();
        // Token 0: Let (1,1), 1: Ident("a"), 2: Eq, 3: Str("hello\nworld") (1,9)
        assert_eq!(tokens[3].kind, TokenKind::Str("hello\nworld".to_string()));
        assert_eq!(tokens[3].span.line, 1);
        assert_eq!(tokens[3].span.col, 9);

        // Token 4: Let on line 3, col 1
        assert_eq!(tokens[4].kind, TokenKind::Let);
        assert_eq!(tokens[4].span.line, 3);
        assert_eq!(tokens[4].span.col, 1);

        // Token 8: Let on line 4, col 1; Token 11: Str("x\ny") on line 4, col 9
        assert_eq!(tokens[11].kind, TokenKind::Str("x\ny".to_string()));
        assert_eq!(tokens[11].span.line, 4);
        assert_eq!(tokens[11].span.col, 9);

        // Token 12: Plus on line 5, col 6 (after `y""" `)
        assert_eq!(tokens[12].kind, TokenKind::Plus);
        assert_eq!(tokens[12].span.line, 5);
        assert_eq!(tokens[12].span.col, 6);

        // Unterminated multiline string errors
        assert!(tokenize("\"\"\"unterminated\nline2").is_err());
    }

    #[test]
    fn test_qualified_calls_and_enum_variants() {
        let src = r#"
            enum Status { Ok, Err }
            fn run(x: i64) -> Status {
                let v: i64 = aether_core::compute(x, 10);
                let _u: i64 = aether_core::sub::helper(v);
                if v > 0 {
                    ret Status::Ok
                }
                ret Status::Err
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        match &body[0].kind {
            StmtKind::Let { value, .. } => match &value.kind {
                ExprKind::Call { callee, args, .. } => {
                    assert_eq!(callee, "aether_core::compute");
                    assert_eq!(args.len(), 2);
                }
                other => panic!("expected Call, got {:?}", other),
            },
            other => panic!("expected Let, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::Let { value, .. } => match &value.kind {
                ExprKind::Call { callee, args, .. } => {
                    assert_eq!(callee, "aether_core::sub::helper");
                    assert_eq!(args.len(), 1);
                }
                other => panic!("expected Call, got {:?}", other),
            },
            other => panic!("expected Let, got {:?}", other),
        }
        match &body[3].kind {
            StmtKind::Return(e) => {
                assert!(matches!(
                    &e.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload, .. }
                        if enum_name == "Status" && variant == "Err" && payload.is_none()
                ));
            }
            other => panic!("expected Return, got {:?}", other),
        }
    }

    #[test]
    fn test_condition_struct_literal_disambiguation_and_refinement_brace() {
        let src = r#"
            struct Limit { n: i64 }
            fn bounded(Limit: i64) -> i64 { ret >= 0 } req Limit >= 0 {
                if Limit > 0 {
                    for i in 0..Limit {
                        break;
                    }
                }
                while Limit > 10 {
                    break;
                }
                let l: Limit = Limit { n: Limit };
                if (Limit { n: 1 }).n == 1 {
                    ret l.n
                }
                ret 0
            }
        "#;
        let prog = parse(src).unwrap();
        let f = &prog.functions[0];
        assert!(f.ret_refinement.is_some());
        assert_eq!(f.requires.len(), 1);
        assert_eq!(f.body.len(), 5);
    }

    #[test]
    fn test_lexer_preserves_existing_tokens() {
        let tokens = tokenize("'A' '\\n' 0xFF 1_000 :: => -> .. ..=").unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Int(b'A' as i64));
        assert_eq!(tokens[1].kind, TokenKind::Int(b'\n' as i64));
        assert_eq!(tokens[2].kind, TokenKind::Int(0xFF));
        assert_eq!(tokens[3].kind, TokenKind::Int(1000));
        assert_eq!(tokens[4].kind, TokenKind::ColonColon);
        assert_eq!(tokens[5].kind, TokenKind::FatArrow);
        assert_eq!(tokens[6].kind, TokenKind::Arrow);
        assert_eq!(tokens[7].kind, TokenKind::DotDot);
        assert_eq!(tokens[8].kind, TokenKind::DotDotEq);
    }

    #[test]
    fn test_let_match_structs_arrays_enums_and_resources() {
        let src = r#"
            enum Color { Red = 1, Blue = 2 }
            struct Pair { a: i64 = 7, b: bool }
            resource Handle [Open, Closed]
            fn f(k: i64) -> Color {
                let p: Pair = match k {
                    0 => Pair { a: 1, b: true },
                    _ => Pair { a: 2, b: false },
                };
                let buf: [u8; 4] = match k {
                    0 => [1; 4],
                    _ => [0; 4],
                };
                let c: Color = match k {
                    0 => Color::Red,
                    1 => { ret Color::Blue; },
                    _ => Color::Blue,
                };
                let h: Handle@Open = match k {
                    0 => new Handle@Open,
                    _ => new Handle@Open,
                };
                consume h;
                ret c
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        assert_eq!(body.len(), 6);

        match &body[0].kind {
            StmtKind::LetMatch { name, ty, arms, .. } => {
                assert_eq!(name, "p");
                assert_eq!(*ty, Type::Struct("Pair".to_string()));
                assert_eq!(arms.len(), 2);
                assert!(matches!(
                    &arms[0].body[0].kind,
                    StmtKind::Expr(Expr { kind: ExprKind::StructLit { name, .. }, .. }) if name == "Pair"
                ));
            }
            other => panic!("expected LetMatch for Pair, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::LetMatch { name, ty, arms, .. } => {
                assert_eq!(name, "buf");
                assert_eq!(*ty, Type::Array(Box::new(Type::U8), 4));
                assert!(matches!(
                    &arms[0].body[0].kind,
                    StmtKind::Expr(Expr {
                        kind: ExprKind::ArrayRepeat(_, 4),
                        ..
                    })
                ));
            }
            other => panic!("expected LetMatch for buf, got {:?}", other),
        }
        match &body[2].kind {
            StmtKind::LetMatch { name, ty, arms, .. } => {
                assert_eq!(name, "c");
                assert_eq!(*ty, Type::Enum("Color".to_string()));
                assert_eq!(arms.len(), 3);
                assert!(matches!(
                    &arms[1].body[0].kind,
                    StmtKind::Return(Expr {
                        kind: ExprKind::EnumVariant { enum_name, variant, payload, .. },
                        ..
                    }) if enum_name == "Color" && variant == "Blue" && payload.is_none()
                ));
            }
            other => panic!("expected LetMatch for c, got {:?}", other),
        }
        match &body[3].kind {
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                arms,
                ..
            } => {
                assert_eq!(name, "h");
                assert_eq!(*ownership, Ownership::Own);
                assert_eq!(
                    *ty,
                    Type::Resource {
                        name: "Handle".to_string(),
                        state: "Open".to_string(),
                    }
                );
                assert_eq!(arms.len(), 2);
            }
            other => panic!("expected LetMatch for linear resource, got {:?}", other),
        }
    }

    #[test]
    fn inclusive_for_keeps_one_body_with_and_without_break() {
        let src = r#"
            fn f(lo: i64, hi: i64, stop: i64) -> i64 {
                let acc: i64 = lo;
                for i in lo..=hi inv acc == i {
                    acc = acc + 1;
                }
                let found: i64 = 0;
                for k in lo..=hi inv found >= 0 {
                    if k == stop {
                        break;
                    }
                    found = found + 1;
                }
                for m in lo..=hi {
                    while found > 0 {
                        break;
                    }
                    found = found + 1;
                }
                ret acc + found
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;

        let plain = inclusive_loop(&body[3]);
        assert_eq!(plain.prelude.len(), 1);
        assert_eq!(
            plain.invariants,
            ["(i >= __for_lo_0)", "(i <= __for_hi_0)", "(acc == i)"]
        );
        assert_eq!(plain.body.len(), 1);
        assert_eq!(plain.exit, "(i >= __for_hi_0)");

        let broken = inclusive_loop(&body[7]);
        assert!(matches!(
            &broken.prelude[0].kind,
            StmtKind::Let { name, ty: Type::Bool, value, .. }
                if name == "__for_broke_1" && matches!(value.kind, ExprKind::Bool(false))
        ));
        assert_eq!(
            broken.invariants,
            [
                "(k >= __for_lo_1)",
                "(k <= __for_hi_1)",
                "(!__for_broke_1)",
                "(found >= 0)"
            ]
        );
        assert_eq!(broken.exit, "(__for_broke_1 || (k >= __for_hi_1))");
        assert_eq!(broken.body.len(), 2);
        let StmtKind::If { then_body, .. } = &broken.body[0].kind else {
            panic!("expected user If");
        };
        assert!(matches!(
            then_body.as_slice(),
            [Stmt { kind: StmtKind::Assign { name, .. }, .. }] if name == "__for_broke_1"
        ));
        let StmtKind::If {
            cond, then_body, ..
        } = &broken.body[1].kind
        else {
            panic!("statements after a break must be guarded");
        };
        assert_eq!(cond.to_source(), "(!__for_broke_1)");
        assert!(matches!(&then_body[0].kind, StmtKind::Assign { name, .. } if name == "found"));

        let inner_only = inclusive_loop(&body[body.len() - 2]);
        assert_eq!(inner_only.exit, "(m >= __for_hi_2)");
        assert_eq!(inner_only.prelude.len(), 1);
    }

    #[test]
    fn test_qualified_struct_literals_and_let_match() {
        use std::collections::HashMap;

        let src = r#"
            fn build(k: i64) -> a::MyStruct {
                let s: a::MyStruct = a::MyStruct { x: 1, y: 2 };
                let t: a::MyStruct = match k {
                    0 => a::MyStruct { x: 10, y: 20 },
                    _ => a::sub::MyStruct { x: 30, y: 40 },
                };
                if a::Status::Ok == k {
                    ret s
                }
                ret t
            }
        "#;
        let tokens = tokenize(src).unwrap();
        let mut struct_names = HashSet::new();
        struct_names.insert("a::MyStruct".to_string());
        let mut p = Parser::with_known_types(tokens, HashMap::new(), struct_names, HashSet::new());
        let prog = p.parse_program().unwrap();
        let body = &prog.functions[0].body;
        assert_eq!(body.len(), 4);

        match &body[0].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Struct("a::MyStruct".to_string()));
                match &value.kind {
                    ExprKind::StructLit { name, fields, .. } => {
                        assert_eq!(name, "a::MyStruct");
                        assert_eq!(fields.len(), 2);
                        assert_eq!(fields[0].0, "x");
                        assert_eq!(fields[1].0, "y");
                    }
                    other => panic!("expected qualified StructLit, got {:?}", other),
                }
            }
            other => panic!("expected Let, got {:?}", other),
        }

        match &body[1].kind {
            StmtKind::LetMatch { ty, arms, .. } => {
                assert_eq!(*ty, Type::Struct("a::MyStruct".to_string()));
                assert!(matches!(
                    &arms[0].body[0].kind,
                    StmtKind::Expr(Expr {
                        kind: ExprKind::StructLit { name, .. },
                        ..
                    }) if name == "a::MyStruct"
                ));
                assert!(matches!(
                    &arms[1].body[0].kind,
                    StmtKind::Expr(Expr {
                        kind: ExprKind::StructLit { name, .. },
                        ..
                    }) if name == "a::sub::MyStruct"
                ));
            }
            other => panic!("expected LetMatch, got {:?}", other),
        }

        // `if a::Status::Ok == k { ... }` must remain EnumVariant, not StructLit
        match &body[2].kind {
            StmtKind::If { cond, .. } => {
                assert_eq!(cond.to_source(), "(a::Status::Ok == k)");
            }
            other => panic!("expected If, got {:?}", other),
        }
    }

    #[test]
    fn bare_keywords_fail_at_the_operand() {
        assert_eq!(
            parse("fn main() -> i64 {\n let x = 1;\n let y = x +\n ret 0;\n}").unwrap_err(),
            "line 4:2: expected expression, found 'ret'"
        );
        for keyword in [
            "ret", "if", "while", "let", "match", "fn", "struct", "enum", "const", "pub", "break",
            "consume", "iface", "impl", "drop", "type", "use", "extern", "resource",
        ] {
            for (prefix, suffix) in [
                ("let y =", ";"),
                ("let y = x +", ";"),
                ("ret !", ";"),
                ("g(1,", ")"),
                ("ret", " + 1;"),
            ] {
                let src = format!("fn f() {{ {prefix}\n  {keyword}{suffix} }}");
                assert_eq!(
                    parse(&src).unwrap_err(),
                    format!("line 2:3: expected expression, found '{keyword}'"),
                    "{src}"
                );
            }
        }
    }

    #[test]
    fn missing_operands_and_delimiters_report_source_tokens() {
        assert_eq!(
            parse("fn main() -> i64 {\n let a = ;\n ret 0;\n}").unwrap_err(),
            "line 2:10: expected expression, found ';'"
        );
        for prefix in [
            "x +", "x -", "x *", "x /", "x ==", "x &&", "x <<", "!", "-", "f(", "f(x,",
        ] {
            for token in ["ret", "let", "while", "fn", "break", "}", ";"] {
                let src = format!("fn f() {{ let a = {prefix}\n    {token} 0; }}");
                assert_eq!(
                    parse(&src).unwrap_err(),
                    format!("line 2:5: expected expression, found '{token}'"),
                    "{src}"
                );
            }
        }
        for (tail, error) in [
            ("x + ; }", "2:9: expected expression, found ';'"),
            ("-}", "2:6: expected expression, found '}'"),
            ("g(,x) }", "2:7: expected expression, found ','"),
            ("g(1 + ) }", "2:11: expected expression, found ')'"),
            ("x + && y }", "2:9: expected expression, found '&&'"),
            ("(x; }", "2:7: expected ')', found ';'"),
            ("g(x }", "2:9: expected ')', found '}'"),
            ("g(x", "2:8: expected ')', found end of file"),
            ("x +\n", "3:1: expected expression, found end of file"),
            ("x + // λ", "2:13: expected expression, found end of file"),
            ("x;", "2:7: expected '}', found end of file"),
        ] {
            let src = format!("fn f() {{\nret {tail}");
            assert_eq!(parse(&src).unwrap_err(), format!("line {error}"), "{src}");
        }
    }

    #[test]
    fn result_variable_is_scoped_to_postconditions() {
        let p = parse(
            "iface I { fn f() -> i64 ens ok((ret)); }
             fn f() -> i64 ens ok((ret + 1)) ens ret >= 0 { ret 1 }",
        )
        .unwrap();
        assert_eq!(p.ifaces[0].methods[0].ensures[0].to_source(), "ok(ret)");
        assert_eq!(p.functions[0].ensures[0].to_source(), "ok((ret + 1))");
        let src = "fn f() -> i64 ens if ret > 0 { ret == 1 } else { ret == 0 } { ret 1 }";
        let p = Parser::new(tokenize(src).unwrap())
            .parse_program_raw()
            .unwrap();
        let ExprKind::IfExpr { then_body, .. } = &p.functions[0].ensures[0].kind else {
            panic!()
        };
        let StmtKind::Expr(value) = &then_body[0].kind else {
            panic!()
        };
        assert_eq!(value.to_source(), "(ret == 1)");
        for src in [
            "fn f() -> i64 req \nret > 0 { ret 1 }",
            "fn f() -> i64 ens ret > 0 { ret \nret }",
            "fn f() -> i64 ens ret > 0 dec \nret { ret 1 }",
        ] {
            assert_eq!(
                parse(src).unwrap_err(),
                "line 2:1: expected expression, found 'ret'"
            );
        }
    }

    #[test]
    fn value_expressions_and_contextual_names_still_parse() {
        let src = "f(if -x < 0 { 1 } else { 2 }, match x { 1 => 3, _ => 4 })";
        let expr = Parser::new(tokenize(src).unwrap()).parse_expr().unwrap();
        let ExprKind::Call { args, .. } = &expr.kind else {
            panic!()
        };
        assert!(
            matches!(&args[0].kind, ExprKind::IfExpr { then_body, else_body, .. }
            if then_body.len() == 1 && else_body.len() == 1)
        );
        assert!(
            matches!(&args[1].kind, ExprKind::MatchExpr { scrutinee, arms }
            if scrutinee.to_source() == "x" && arms.len() == 2)
        );
        parse(
            "struct S { n: i64 }
             impl S { fn drop(view self) -> i64 { ret self.n } }
             fn f(x: i64, s: S) -> i64 {
                let y = x + if true { 1 } else { 2 };
                let z = g(match x { 1 => y, _ => 0 });
                ret drop(z) + impl::f() + iface::extern() + s.drop()
            }",
        )
        .unwrap();
    }

    #[test]
    fn duplicate_while_dec_points_to_second_keyword() {
        for clauses in ["dec n", "dec n + 1 inv n >= 0"] {
            let src = format!("fn f(n: i64) {{\n  while n > 0 {clauses}\n    dec n {{}}\n}}");
            assert_eq!(
                parse(&src).unwrap_err(),
                "line 3:5: E_DUPLICATE_DEC: duplicate `dec` clause on `while` loop"
            );
        }
    }

    #[test]
    fn test_error_messages_include_line_col() {
        let lex_errs = [
            tokenize("\"unterminated").unwrap_err(),
            tokenize("\n'x").unwrap_err(),
            tokenize("0xZZZZ").unwrap_err(),
            tokenize("99999999999999999999999999").unwrap_err(),
            tokenize("@")
                .err()
                .unwrap_or_else(|| tokenize("$").unwrap_err()),
        ];
        for e in &lex_errs {
            assert!(
                e.starts_with("line ") && e.contains(':'),
                "expected 'line <L>:<C>:' prefix, got: {}",
                e
            );
        }

        let parse_errs = [
            parse("fn broken(x: UnknownType) -> i64 { ret 0 }").unwrap_err(),
            parse("fn broken() -> i64 { for i in 0 10 {} }").unwrap_err(),
            parse("pub use foo::bar;").unwrap_err(),
        ];
        for e in &parse_errs {
            assert!(
                e.starts_with("line ") && e.contains(':'),
                "expected 'line <L>:<C>:' prefix, got: {}",
                e
            );
        }
    }

    #[test]
    fn test_nested_for_loops_and_multiline_quotes() {
        let src = r#"
            fn grid(n: i64, m: i64) -> i64 {
                let s: i64 = 0;
                for i in 0..n {
                    for j in 0..=m {
                        s = s + 1;
                    }
                }
                ret s
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        assert!(matches!(&body[1].kind, StmtKind::Let { name, .. } if name == "__for_lo_0"));
        assert!(matches!(&body[2].kind, StmtKind::Let { name, .. } if name == "__for_hi_0"));
        if let StmtKind::If { then_body, .. } = &body[3].kind {
            if let StmtKind::While {
                body: outer_body, ..
            } = &then_body[1].kind
            {
                assert!(
                    matches!(&outer_body[0].kind, StmtKind::Let { name, .. } if name == "__for_lo_1")
                );
                assert!(
                    matches!(&outer_body[1].kind, StmtKind::Let { name, .. } if name == "__for_hi_1")
                );
            } else {
                panic!("expected outer While");
            }
        } else {
            panic!("expected outer If");
        }

        let tokens = tokenize("\"\"\"a \"b\" \"\"c\"\" \\r\\n\"\"\"").unwrap();
        assert_eq!(
            tokens[0].kind,
            TokenKind::Str("a \"b\" \"\"c\"\" \r\n".to_string())
        );
    }

    #[test]
    fn test_payload_enum_declarations_and_discriminants() {
        let src = r#"
            pub enum Event {
                Delta(Slice<u8>),
                Err(i64) = 500,
                Done,
            }
            enum Plain {
                A,
                B = 10,
            }
        "#;
        let prog = parse(src).unwrap();
        assert_eq!(prog.enums.len(), 2);

        let ev = &prog.enums[0];
        assert!(ev.is_pub);
        assert_eq!(ev.name, "Event");
        assert!(ev.has_payloads());
        assert_eq!(
            ev.variants,
            vec![
                EnumVariantDecl {
                    name: "Delta".to_string(),
                    discriminant: 0,
                    payload: Some(Type::Slice(Box::new(Type::U8))),
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: 500,
                    payload: Some(Type::I64),
                },
                EnumVariantDecl {
                    name: "Done".to_string(),
                    discriminant: 501,
                    payload: None,
                },
            ]
        );

        let plain = &prog.enums[1];
        assert!(!plain.has_payloads());

        // Duplicate discriminant with payload variants must still be rejected
        let dup_disc = parse("enum Bad { A(i64) = 5, B(bool) = 5 }").unwrap_err();
        assert!(
            dup_disc.contains("duplicate enum discriminant 5"),
            "got: {}",
            dup_disc
        );

        // Implicit discriminant collision with payload variants rejected
        let dup_imp = parse("enum Bad2 { A(i64) = 1, B(u8) = 0, C(bool) }").unwrap_err();
        assert!(
            dup_imp.contains("duplicate enum discriminant 1"),
            "got: {}",
            dup_imp
        );

        // Duplicate variant name rejected
        assert!(parse("enum Bad3 { A(i64), A(u8) }").is_err());

        // Empty payload parens rejected
        assert!(parse("enum Bad4 { A() }").is_err());
    }

    #[test]
    fn test_payload_enum_construction_and_qualified_call_disambiguation() {
        let src = r#"
            use dep::ImportedEvent;
            enum Event {
                Delta(Slice<u8>),
                Err(i64) = 500,
                Done,
            }
            fn build(s: Slice<u8>, x: i64) -> Event {
                let a = Event::Delta(s);
                let b: Event = Event::Err(42);
                let c = Event::Done;
                let d = ImportedEvent::Delta(s);
                let e = dep::Event::Delta(s);
                let f = dep::Event::Done;
                let g: i64 = aether_core::foo(x);
                let h: i64 = aether_core::sub::helper(g);
                let i: i64 = aether_core::pair(g, h);
                ret b
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        assert_eq!(body.len(), 10);

        // let a = Event::Delta(s); -> inferred Type::Enum("Event") + payload Some(Var("s"))
        match &body[0].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Enum("Event".to_string()));
                assert_eq!(value.to_source(), "Event::Delta(s)");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: Some(p), .. }
                        if enum_name == "Event" && variant == "Delta" && matches!(&p.kind, ExprKind::Var(v) if v == "s")
                ));
            }
            other => panic!("expected Let a, got {:?}", other),
        }

        // let b: Event = Event::Err(42);
        match &body[1].kind {
            StmtKind::Let { value, .. } => {
                assert_eq!(value.to_source(), "Event::Err(42)");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: Some(p), .. }
                        if enum_name == "Event" && variant == "Err" && matches!(p.kind, ExprKind::Int(42))
                ));
            }
            other => panic!("expected Let b, got {:?}", other),
        }

        // let c = Event::Done;
        match &body[2].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Enum("Event".to_string()));
                assert_eq!(value.to_source(), "Event::Done");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: None, .. }
                        if enum_name == "Event" && variant == "Done"
                ));
            }
            other => panic!("expected Let c, got {:?}", other),
        }

        // let d = ImportedEvent::Delta(s); (imported, not in local enum_names)
        match &body[3].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Enum("ImportedEvent".to_string()));
                assert_eq!(value.to_source(), "ImportedEvent::Delta(s)");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: Some(_), .. }
                        if enum_name == "ImportedEvent" && variant == "Delta"
                ));
            }
            other => panic!("expected Let d, got {:?}", other),
        }

        // let e = dep::Event::Delta(s); (3-segment cross-crate payload enum)
        match &body[4].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Enum("dep::Event".to_string()));
                assert_eq!(value.to_source(), "dep::Event::Delta(s)");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: Some(_), .. }
                        if enum_name == "dep::Event" && variant == "Delta"
                ));
            }
            other => panic!("expected Let e, got {:?}", other),
        }

        // let f = dep::Event::Done; (3-segment cross-crate unit enum)
        match &body[5].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(*ty, Type::Enum("dep::Event".to_string()));
                assert_eq!(value.to_source(), "dep::Event::Done");
                assert!(matches!(
                    &value.kind,
                    ExprKind::EnumVariant { enum_name, variant, payload: None, .. }
                        if enum_name == "dep::Event" && variant == "Done"
                ));
            }
            other => panic!("expected Let f, got {:?}", other),
        }

        // Cross-crate qualified function calls must NOT be misparsed as EnumVariant
        match &body[6].kind {
            StmtKind::Let { value, .. } => {
                assert!(matches!(
                    &value.kind,
                    ExprKind::Call { callee, args, .. } if callee == "aether_core::foo" && args.len() == 1
                ));
            }
            other => panic!("expected Call aether_core::foo, got {:?}", other),
        }
        match &body[7].kind {
            StmtKind::Let { value, .. } => {
                assert!(matches!(
                    &value.kind,
                    ExprKind::Call { callee, args, .. } if callee == "aether_core::sub::helper" && args.len() == 1
                ));
            }
            other => panic!("expected Call aether_core::sub::helper, got {:?}", other),
        }
        match &body[8].kind {
            StmtKind::Let { value, .. } => {
                assert!(matches!(
                    &value.kind,
                    ExprKind::Call { callee, args, .. } if callee == "aether_core::pair" && args.len() == 2
                ));
            }
            other => panic!("expected Call aether_core::pair, got {:?}", other),
        }
    }

    #[test]
    fn test_match_and_let_match_pattern_bindings() {
        let src = r#"
            enum Event {
                Delta(Slice<u8>),
                Err(i64) = 500,
                Done,
            }
            fn handle(ev: Event) -> i64 {
                let out: i64 = 0;
                match ev {
                    Event::Delta(s) => {
                        out = slice.len(s);
                    },
                    Event::Err(code) => {
                        out = code;
                    },
                    Event::Done => {
                        out = 1;
                    },
                }
                let res: i64 = match ev {
                    Event::Delta(_) => 10,
                    Event::Err(code) => code + 1,
                    dep::Event::Done => 0,
                    _ => -1,
                };
                for i in 0..=2 {
                    match ev {
                        Event::Err(e) => {
                            if e == i {
                                break;
                            }
                        },
                        _ => {},
                    }
                }
                ret match ev {
                    Event::Err(c) => c + out + res,
                    _ => out + res,
                }
            }
        "#;
        let prog = parse(src).unwrap();
        let body = &prog.functions[0].body;
        // let out, match ev, let res = match, for (3 stmts), ret match = 7 stmts
        assert_eq!(body.len(), 7);

        // Standalone match statement
        match &body[1].kind {
            StmtKind::Match { arms, .. } => {
                assert_eq!(arms.len(), 3);
                assert_eq!(arms[0].binding.as_deref(), Some("s"));
                assert!(matches!(
                    arms[0].pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { enum_name, variant, payload: None, .. })
                        if enum_name == "Event" && variant == "Delta"
                ));
                assert_eq!(arms[1].binding.as_deref(), Some("code"));
                assert!(matches!(
                    arms[1].pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { enum_name, variant, payload: None, .. })
                        if enum_name == "Event" && variant == "Err"
                ));
                assert_eq!(arms[2].binding, None);
                assert!(matches!(
                    arms[2].pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { enum_name, variant, payload: None, .. })
                        if enum_name == "Event" && variant == "Done"
                ));
            }
            other => panic!("expected Match stmt, got {:?}", other),
        }

        // LetMatch expression with `_` payload discard, named binding, 3-segment pattern, wildcard
        match &body[2].kind {
            StmtKind::LetMatch { arms, .. } => {
                assert_eq!(arms.len(), 4);
                assert_eq!(arms[0].binding, None); // Event::Delta(_) -> None
                assert!(matches!(
                    arms[0].pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { enum_name, variant, payload: None, .. })
                        if enum_name == "Event" && variant == "Delta"
                ));
                assert_eq!(arms[1].binding.as_deref(), Some("code"));
                assert_eq!(arms[2].binding, None);
                assert!(matches!(
                    arms[2].pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::EnumVariant { enum_name, variant, payload: None, .. })
                        if enum_name == "dep::Event" && variant == "Done"
                ));
                assert!(arms[3].pattern.is_none());
                assert_eq!(arms[3].binding, None);
            }
            other => panic!("expected LetMatch, got {:?}", other),
        }

        let looped = inclusive_loop(&body[5]);
        let StmtKind::Match { arms, .. } = &looped.body[0].kind else {
            panic!("expected Match inside inclusive loop");
        };
        assert_eq!(arms[0].binding.as_deref(), Some("e"));

        // ret match
        match &body[6].kind {
            StmtKind::Match { arms, .. } => {
                assert_eq!(arms.len(), 2);
                assert_eq!(arms[0].binding.as_deref(), Some("c"));
                assert!(matches!(arms[0].body[0].kind, StmtKind::Return(_)));
                assert!(arms[1].pattern.is_none());
                assert_eq!(arms[1].binding, None);
            }
            other => panic!("expected ret Match, got {:?}", other),
        }

        parse("enum E { A(i64) } fn f(e: E) -> i64 { match e { E::A(123) => ret 1, _ => ret 0 } }")
            .unwrap();
        assert!(parse(
            "enum E { A(i64) } fn f(e: E) -> i64 { match e { E::A(1 + 2) => ret 1, _ => ret 0 } }"
        )
        .is_err());
    }

    #[test]
    fn test_fs_and_net_builtin_namespaces() {
        let src = r#"
            fn io_ops(path: Slice<u8>, buf: Slice<u8>, port: i64) -> i64
                eff { fs.read, net.tcp }
            {
                let fd: i64 = fs.open(path, 0, 0);
                let n: i64 = fs.read(fd, buf);
                let srv: i64 = net.tcp_listen(port);
                let sent: i64 = net.send(srv, buf);
                ret n + sent
            }
        "#;
        let prog = parse(src).unwrap();
        let f = &prog.functions[0];
        assert_eq!(f.effects, vec!["fs.read", "net.tcp"]);
        let expected = [
            ("fs.open", 3usize),
            ("fs.read", 2),
            ("net.tcp_listen", 1),
            ("net.send", 2),
        ];
        for (idx, (expected_callee, expected_argc)) in expected.iter().enumerate() {
            match &f.body[idx].kind {
                StmtKind::Let { value, .. } => match &value.kind {
                    ExprKind::Call { callee, args, .. } => {
                        assert_eq!(callee, expected_callee);
                        assert_eq!(args.len(), *expected_argc);
                    }
                    other => panic!("expected Call {}, got {:?}", expected_callee, other),
                },
                other => panic!("expected Let at {}, got {:?}", idx, other),
            }
        }
    }

    #[test]
    fn test_utf8_escape_in_string_literal_no_panic() {
        let tokens = tokenize("\"\\é\"").expect("escaped UTF-8 char must not panic");
        assert_eq!(tokens[0].kind, TokenKind::Str("é".to_string()));

        let tokens2 = tokenize("\"a\\🚀b\"").expect("escaped 4-byte UTF-8 char must not panic");
        assert_eq!(tokens2[0].kind, TokenKind::Str("a🚀b".to_string()));
    }

    #[test]
    fn test_i64_min_literals_and_overflow_rejection() {
        // Expressions: decimal and hex i64::MIN
        let prog = parse(
            r#"
            enum Extreme {
                Min = -9223372036854775808,
                Next,
                HexMin = -0x8000000000000000
            }
            "#,
        );
        // Duplicate discriminant (-9223372036854775808 == -0x8000000000000000) should be caught!
        assert!(prog.is_err());

        let prog = parse(
            r#"
            enum Extreme {
                Min = -9223372036854775808,
                Next
            }
            enum ExtremeHex {
                Min = -0x8000000000000000
            }
            fn main() -> i64 {
                let x = -9223372036854775808;
                let y = -0x8000000000000000;
                let max_ok = 9223372036854775807;
                let hex_max_ok = 0x7FFFFFFFFFFFFFFF;
                ret x
            }
            "#,
        )
        .expect("i64::MIN and i64::MAX literals must parse");

        assert_eq!(prog.enums[0].variants[0].discriminant, i64::MIN);
        assert_eq!(prog.enums[0].variants[1].discriminant, i64::MIN + 1);
        assert_eq!(prog.enums[1].variants[0].discriminant, i64::MIN);

        let body = &prog.functions[0].body;
        match &body[0].kind {
            StmtKind::Let { value, .. } => assert!(matches!(value.kind, ExprKind::Int(i64::MIN))),
            other => panic!("expected Let with i64::MIN, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::Let { value, .. } => assert!(matches!(value.kind, ExprKind::Int(i64::MIN))),
            other => panic!("expected Let with hex i64::MIN, got {:?}", other),
        }
        match &body[2].kind {
            StmtKind::Let { value, .. } => assert!(matches!(value.kind, ExprKind::Int(i64::MAX))),
            other => panic!("expected Let with i64::MAX, got {:?}", other),
        }
        match &body[3].kind {
            StmtKind::Let { value, .. } => assert!(matches!(value.kind, ExprKind::Int(i64::MAX))),
            other => panic!("expected Let with hex i64::MAX, got {:?}", other),
        }

        // Positive literals > i64::MAX and wrapping hex literals must be rejected cleanly
        assert!(parse("fn f() -> i64 { let x = 9223372036854775808; ret x }").is_err());
        assert!(parse("fn f() -> i64 { let x = 0x8000000000000000; ret x }").is_err());
        assert!(parse("fn f() -> i64 { let x = 0xFFFFFFFFFFFFFFFF; ret x }").is_err());
        assert!(parse("fn f() -> i64 { let x = -0xFFFFFFFFFFFFFFFF; ret x }").is_err());
        assert!(parse("enum E { A = 9223372036854775808 }").is_err());
        assert!(parse("enum E { A = 0x8000000000000000 }").is_err());
        assert!(parse("enum E { A = 0xFFFFFFFFFFFFFFFF }").is_err());
    }

    #[test]
    fn test_char_literal_rejects_unescaped_quote_and_non_ascii() {
        assert!(tokenize("'''").is_err(), "unescaped ''' must be rejected");
        assert!(tokenize("''").is_err(), "empty '' must be rejected");
        assert!(
            tokenize("'é'").is_err(),
            "non-ASCII char literal must be rejected"
        );
        assert!(
            tokenize("'\\é'").is_err(),
            "non-ASCII escaped char literal must be rejected"
        );

        // Escaped single quote and normal ASCII remain valid
        let toks = tokenize("'\\'' 'a'").expect("escaped quote and ASCII char must succeed");
        assert_eq!(toks[0].kind, TokenKind::Int(b'\'' as i64));
        assert_eq!(toks[1].kind, TokenKind::Int(b'a' as i64));
    }

    #[test]
    fn test_expect_type_gt_splits_ge_in_slice_binding() {
        let prog = parse(
            r#"
            fn f(x: Slice<u8>, y: Slice<Slice<u8>>) -> i64 {
                let s: Slice<u8>= x;
                let s2: Slice<Slice<u8>>= y;
                ret 0
            }
            "#,
        )
        .expect("Slice<u8>= and Slice<Slice<u8>>= must parse cleanly");

        match &prog.functions[0].body[0].kind {
            StmtKind::Let { name, ty, .. } => {
                assert_eq!(name, "s");
                assert_eq!(*ty, Type::Slice(Box::new(Type::U8)));
            }
            other => panic!("expected Let s, got {:?}", other),
        }
        match &prog.functions[0].body[1].kind {
            StmtKind::Let { name, ty, .. } => {
                assert_eq!(name, "s2");
                assert_eq!(*ty, Type::Slice(Box::new(Type::Slice(Box::new(Type::U8)))));
            }
            other => panic!("expected Let s2, got {:?}", other),
        }
    }

    #[test]
    fn test_qualified_const_array_lengths_and_new_resource() {
        let prog = parse(
            r#"
            fn f() -> dep::Res@Open {
                let buf: [u8; dep::N] = [0; dep::N];
                let own r: dep::Res@Open = new dep::Res@Open;
                ret r
            }
            "#,
        )
        .expect("qualified const array lengths and new dep::Res@Open must parse");

        let body = &prog.functions[0].body;
        match &body[0].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(
                    *ty,
                    Type::NamedArray(Box::new(Type::U8), "dep::N".to_string())
                );
                match &value.kind {
                    ExprKind::ArrayRepeatConst(val, name) => {
                        assert!(matches!(val.kind, ExprKind::Int(0)));
                        assert_eq!(name, "dep::N");
                    }
                    other => panic!("expected ArrayRepeatConst, got {:?}", other),
                }
            }
            other => panic!("expected Let buf, got {:?}", other),
        }
        match &body[1].kind {
            StmtKind::Let { ty, value, .. } => {
                assert_eq!(
                    *ty,
                    Type::Resource {
                        name: "dep::Res".to_string(),
                        state: "Open".to_string(),
                    }
                );
                assert!(matches!(
                    &value.kind,
                    ExprKind::NewResource { name, state } if name == "dep::Res" && state == "Open"
                ));
            }
            other => panic!("expected Let r, got {:?}", other),
        }
    }

    #[test]
    fn inclusive_for_with_let_match_break_wraps_one_body() {
        let prog = parse(
            r#"
            fn f(c: i64) -> i64 {
                let sum: i64 = 0;
                for i in 0..=1 {
                    let x = match c {
                        0 => { break }
                        _ => { 1 }
                    };
                    sum = sum + x;
                }
                for j in 0..=1 {
                    let y = match c {
                        0 => { break }
                        _ => { 1 }
                    };
                }
                ret sum
            }
            "#,
        )
        .expect("for ..=.. containing LetMatch with break must parse");

        for (guard, var, index, bound) in [(3, "i", 0, "x"), (6, "j", 1, "y")] {
            let looped = inclusive_loop(&prog.functions[0].body[guard]);
            assert_eq!(
                looped.exit,
                format!("(__for_broke_{index} || ({var} >= __for_hi_{index}))")
            );
            assert_eq!(looped.invariants[2], format!("(!__for_broke_{index})"));
            let [_, peel, wrapper] = looped.body else {
                panic!("expected one-shot wrapper, got {:?}", looped.body);
            };
            assert!(
                matches!(&peel.kind, StmtKind::Let { name, .. } if *name == format!("__for_peel_{index}"))
            );
            let StmtKind::While {
                invariants, body, ..
            } = &wrapper.kind
            else {
                panic!("expected wrapper While");
            };
            assert_eq!(invariants.len(), 2);
            assert!(matches!(&body[1].kind, StmtKind::LetMatch { name, .. } if name == bound));
        }
    }
}

#[cfg(test)]
mod v3_tests {
    use crate::lexer::{tokenize, TokenKind};
    use crate::parser::Parser;
    use word_ast::*;

    fn parse(src: &str) -> Result<Program, String> {
        Parser::new(tokenize(src)?).parse_program()
    }

    fn body(src: &str) -> Vec<Stmt> {
        parse(src).unwrap().functions.pop().unwrap().body
    }

    fn lets(src: &str) -> Vec<(Type, Expr)> {
        body(src)
            .into_iter()
            .filter_map(|s| match s.kind {
                StmtKind::Let { ty, value, .. } => Some((ty, value)),
                _ => None,
            })
            .collect()
    }

    fn expr(src: &str) -> String {
        let prelude = "struct Pair<A,B> { a: A, b: B } enum Option<T> { Some(T), None } fn id<T>(x: T) -> T { ret x }";
        lets(&format!("{prelude} fn f() {{ let v = {src}; }}"))[0]
            .1
            .to_source()
    }

    fn assert_err(src: &str, needle: &str) {
        let err = parse(src).unwrap_err();
        assert!(err.starts_with("line "), "{err}");
        assert!(err.contains(needle), "{err} lacks {needle}");
    }

    #[test]
    fn floats_lex_only_with_a_digit_after_dot() {
        let kinds = |s: &str| -> Vec<TokenKind> {
            tokenize(s).unwrap().into_iter().map(|t| t.kind).collect()
        };
        for (src, v) in [
            ("3.17", 3.17),
            ("0.5", 0.5),
            ("1.0e-3", 1.0e-3),
            ("1e9", 1e9),
        ] {
            assert_eq!(kinds(src)[0], TokenKind::Float(f64::to_bits(v)), "{src}");
        }
        assert_eq!(
            kinds("0..10")[..3],
            [TokenKind::Int(0), TokenKind::DotDot, TokenKind::Int(10)]
        );
        assert_eq!(kinds("1.max")[0], TokenKind::Int(1));
        assert_eq!(
            kinds("a.0.5")[2..5],
            [TokenKind::Int(0), TokenKind::Dot, TokenKind::Int(5)]
        );
        assert!(tokenize("1e999").unwrap_err().starts_with("line 1:1:"));
        assert!(tokenize("1e-999").is_err());
    }

    #[test]
    fn float_to_source_relexes_to_same_bits() {
        for v in [0.0, 1.0, 0.1, 1e300, 1.5e-7, f64::MAX, 5e-324, 1e16] {
            let e = Expr {
                kind: ExprKind::Float(v.to_bits()),
                span: Span::new(1, 1),
            };
            let tok = tokenize(&e.to_source()).unwrap().remove(0);
            assert_eq!(tok.kind, TokenKind::Float(v.to_bits()), "{v}");
        }
    }

    #[test]
    fn casts_bind_between_unary_and_mul_and_chain() {
        assert_eq!(
            expr("-a as u8 * b as i32 as f64"),
            "(((-a) as u8) * ((b as i32) as f64))"
        );
        assert_eq!(expr("a.b[0] as usize < 3"), "((a.b[0] as usize) < 3)");
        assert_eq!(
            lets("fn f() { let as = 1; as = 2; let y = as + 1; }").len(),
            2
        );
        assert_err("fn f() { let v = 1 as bool; }", "cast target");
        assert_err(
            "struct S { a: i64 } fn f() { let v = 1 as S; }",
            "cast target",
        );
        assert_err(
            "type P = i64 { v > 0 } fn f() { let v = 1 as P; }",
            "cast target",
        );
    }

    #[test]
    fn numeric_type_names_are_contextual() {
        let p = parse(
            "fn f(i32: i32, b: u64, c: usize, d: f32, e: i8, g: i16, h: u16, j: u32, k: f64) {}",
        )
        .unwrap();
        let tys: Vec<String> = p.functions[0]
            .params
            .iter()
            .map(|p| p.ty.display())
            .collect();
        assert_eq!(
            tys,
            ["i32", "u64", "usize", "f32", "i8", "i16", "u16", "u32", "f64"]
        );
        assert_eq!(p.functions[0].params[0].name, "i32");
    }

    #[test]
    fn untyped_lets_use_infer_only_where_type_is_unknown() {
        let tys: Vec<Type> = lets(
            "struct B<T> { v: T } fn f(x: u8) { let a = 1; let b = x; let c = 1.5; let d = [x]; let e = [1, -2]; let g = B { v: 1 }; let h = B<u8> { v: 1 }; let i = true; let j = match x { _ => 1 }; }",
        )
        .into_iter()
        .map(|(t, _)| t)
        .collect();
        assert_eq!(
            tys[..4],
            [Type::Infer, Type::Infer, Type::Infer, Type::Infer]
        );
        assert_eq!(tys[4], Type::Array(Box::new(Type::I64), 2));
        assert_eq!(tys[5], Type::Infer);
        assert_eq!(tys[6].display(), "B<u8>");
        assert_eq!(tys[7], Type::Bool);
        assert!(matches!(
            body("fn f(x: i64) { let j = match x { _ => 1 }; }")[0].kind,
            StmtKind::LetMatch {
                ty: Type::Infer,
                ..
            }
        ));
    }

    #[test]
    fn for_counters_stay_i64_with_casts_and_type_args() {
        let b = body("fn id<T>(x: T) -> T { ret x } fn f(n: u8) { for i in 0..=id::<i64>(n as i64) { if i == 1 { break; } } }");
        let mut counters = 0;
        for s in &b {
            if let StmtKind::Let { name, ty, .. } = &s.kind {
                if name.starts_with("__for_lo") || name.starts_with("__for_hi") {
                    assert_eq!(*ty, Type::I64);
                    counters += 1;
                }
            }
        }
        assert_eq!(counters, 2);
    }

    #[test]
    fn generic_declarations_and_type_uses() {
        let p = parse(
            "struct Node<T> { v: T, next: Slice<Node<T>> } enum Option<T> { Some(T), None } struct Pair<A, B> { a: A, b: B } fn f<T>(x: T, y: Pair<Pair<T, u8>, Option<i64>>, s: Slice<Slice<u8>>) -> T { let z: Option<Option<T>>= Option::None; ret x }",
        )
        .unwrap();
        assert_eq!(p.structs[0].type_params, ["T"]);
        assert_eq!(p.structs[0].fields[0].1, Type::TypeParam("T".to_string()));
        assert_eq!(p.enums[0].type_params, ["T"]);
        let f = &p.functions[0];
        assert_eq!(f.type_params, ["T"]);
        assert_eq!(f.params[1].ty.display(), "Pair<Pair<T, u8>, Option<i64>>");
        assert!(f.params[1].ty.contains_generic());
        assert!(p.has_generics());
        assert!(!parse("struct S { a: i64 } fn f(s: S) {}")
            .unwrap()
            .has_generics());
        assert_err("fn f<T, T>() {}", "duplicate type parameter");
        assert_err("fn f<u8>() {}", "shadows");
        assert_err("fn f(x: Nope<i64>) {}", "unknown type");
        assert_err("fn g<T>() {} fn f(x: T) {}", "unknown type");
    }

    #[test]
    fn generic_expressions() {
        for (src, out) in [
            ("id::<i64>(x)", "id::<i64>(x)"),
            ("id<i64>(x)", "id::<i64>(x)"),
            ("id<Pair<i64, u8>>(x)", "id::<Pair<i64, u8>>(x)"),
            (
                "Pair<i64,u8> { a: 1, b: 2 }",
                "Pair::<i64, u8> { a: 1, b: 2 }",
            ),
            (
                "Pair::<i64,u8> { a: 1, b: 2 }",
                "Pair::<i64, u8> { a: 1, b: 2 }",
            ),
            ("Option<i64>::Some(1)", "Option::<i64>::Some(1)"),
            ("Option::<i64>::None", "Option::<i64>::None"),
            ("later<i64>(x)", "later::<i64>(x)"),
            ("other<u32>(x)", "other::<u32>(x)"),
        ] {
            assert_eq!(expr(src), out, "{src}");
            assert_eq!(expr(out), out, "{out}");
        }
    }

    #[test]
    fn comparisons_are_not_mistaken_for_generics() {
        assert_eq!(expr("a < b"), "(a < b)");
        assert_eq!(expr("a < b >> (c)"), "(a < (b >> c))");
        assert_eq!(expr("g(a < b, c > (d))"), "g((a < b), (c > d))");
        assert_eq!(expr("a < b > c"), "((a < b) > c)");
        assert!(matches!(
            body("fn f() { while a < b > 0 {} }")[0].kind,
            StmtKind::While { .. }
        ));
    }

    #[test]
    fn split_shift_token_survives_backtracking() {
        let b = body(
            "struct B<T> { v: T } fn g<T>() -> i64 { ret 0 } fn f(a: [i64; 1]) { a[g<B<i64>>()]; }",
        );
        assert!(matches!(&b[0].kind, StmtKind::Expr(e) if e.to_source() == "a[g::<B<i64>>()]"));
    }

    #[test]
    fn match_alternatives_preserve_spans_and_expression_pipes() {
        let b = body("fn f(n: i64) { match n | 4 {\n  1 | 2 | 3 => { use_n(n | 8); }\n  (4 | 8) => {}\n  _ => {} } }");
        let StmtKind::Match { scrutinee, arms } = &b[0].kind else {
            panic!()
        };
        assert_eq!(scrutinee.to_source(), "(n | 4)");
        assert_eq!(arms.len(), 5);
        for (i, arm) in arms[..3].iter().enumerate() {
            let pat = arm.pattern.as_ref().unwrap();
            assert_eq!(pat.to_source(), (i + 1).to_string());
            assert_eq!((pat.span.line, pat.span.col), (2, 3 + 4 * i));
            assert!(
                matches!(&arm.body[0].kind, StmtKind::Expr(e) if e.to_source() == "use_n((n | 8))")
            );
        }
        assert_eq!(arms[3].pattern.as_ref().unwrap().to_source(), "(4 | 8)");
        assert!(arms[4].pattern.is_none());
    }

    #[test]
    fn match_alternatives_reject_overlap_and_invalid_bindings() {
        for (patterns, message) in [
            ("1 | 1 => 0", "duplicate match pattern"),
            ("1 | 2 => 0, 2 | 3 => 1", "duplicate match pattern"),
            ("-1 | 0 => 0, -1 => 1", "duplicate match pattern"),
            ("_ => 0, 1 => 1", "unreachable match pattern"),
            ("_ | 1 => 0", "unreachable match pattern"),
            ("1 | _ => 0", "wildcard overlaps"),
            ("true | false => 0, false => 1", "duplicate match pattern"),
            ("E::A(x) | E::B => x", "payload binding"),
            (".A | .B(x, y) => x", "payload binding"),
        ] {
            assert_err(
                &format!("fn f(n: i64) -> i64 {{ ret match n {{ {patterns} }}; }}"),
                message,
            );
        }
    }

    #[test]
    fn generic_match_patterns() {
        let b = body("enum Option<T> { Some(T), None } fn f(o: Option<i64>) { match o { Option<i64>::Some(v) => ret, Option::<i64>::None => ret, Option::Some(w) => ret, _ => ret } }");
        let StmtKind::Match { arms, .. } = &b[0].kind else {
            panic!("expected match");
        };
        let pats: Vec<String> = arms
            .iter()
            .filter_map(|a| a.pattern.as_ref().map(Expr::to_source))
            .collect();
        assert_eq!(
            pats,
            ["Option::<i64>::Some", "Option::<i64>::None", "Option::Some"]
        );
        assert_eq!(arms[0].binding.as_deref(), Some("v"));
    }

    #[test]
    fn inout_is_contextual() {
        let p = parse("fn f(inout x: i64, inout: i64, own y: u8) { f(x, inout, y) }").unwrap();
        let params = &p.functions[0].params;
        assert_eq!(params[0].ownership, Ownership::Inout);
        assert_eq!(params[1].name, "inout");
        assert_eq!(params[1].ownership, Ownership::Copy);
    }

    #[test]
    fn drop_declarations() {
        let p = parse(
            "struct B<T> { v: T } drop B<T>(own s) eff { io.print } { consume s; } fn drop() {}",
        )
        .unwrap();
        let d = &p.drops[0];
        assert_eq!((d.type_name.as_str(), d.self_name.as_str()), ("B", "s"));
        assert_eq!(d.type_params, ["T"]);
        assert_eq!(d.effects, ["io.print"]);
        assert_eq!(p.functions[0].name, "drop");
        assert_err(
            "struct S { a: i64 } drop S(s) {} drop S(t) {}",
            "duplicate drop",
        );
        assert!(parse("pub drop S(s) {}").is_err());
        assert!(parse("drop S(s);").is_err());
    }

    #[test]
    fn extern_forms() {
        let p = parse(
            "pub extern \"C\" fn a(x: i32) -> f64 eff { ffi, io, ffi }; extern \"C\" { fn b(); fn c(view s: Slice<u8>); } pub extern \"C\" fn d(x: i64) -> i64 eff { io } req x > 0 { ret x } fn extern() {}",
        )
        .unwrap();
        let names: Vec<&str> = p.extern_fns.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["a", "b", "c"]);
        assert!(p.extern_fns[0].is_pub);
        assert_eq!(p.extern_fns[0].effects, ["ffi", "io"]);
        assert_eq!(p.extern_fns[1].effects, ["ffi"]);
        let d = &p.functions[0];
        assert!(d.is_extern_c && d.is_pub);
        assert_eq!(d.effects, ["io"]);
        assert_eq!(d.requires.len(), 1);
        assert!(!p.functions[1].is_extern_c);
        assert_err("extern \"Rust\" fn a();", "ABI");
        assert_err("extern \"C\" fn a<T>();", "generic");
        assert_err("extern \"C\" { fn a() {} }", "expected ';'");
        let contracts = parse(r#"extern "C" fn a() req true; extern "C" { fn b(x: i64) -> i64 ens ret > 0 eff { io } req x > 0; }"#).unwrap();
        assert_eq!(contracts.extern_fns[0].requires.len(), 1);
        let b = &contracts.extern_fns[1];
        assert_eq!(b.requires[0].to_source(), "(x > 0)");
        assert_eq!(b.ensures[0].to_source(), "(ret > 0)");
        assert_eq!(b.effects, ["io", "ffi"]);
        assert_err(
            "type P = i64 { v > 0 } extern \"C\" fn a() -> P;",
            "return refinement",
        );
    }

    #[test]
    fn type_helpers() {
        assert!(Type::U8.can_widen_to(&Type::I16));
        assert!(Type::I32.can_widen_to(&Type::I64));
        assert!(Type::F32.can_widen_to(&Type::F64));
        assert!(Type::Bool.can_widen_to(&Type::Bool));
        assert!(!Type::U64.can_widen_to(&Type::I64));
        assert!(!Type::I8.can_widen_to(&Type::U64));
        assert!(!Type::I32.can_widen_to(&Type::F64));
        assert_eq!(Type::Usize.bit_width(), Some(64));
        assert_eq!(Type::I8.int_bounds(), Some((-128, 127)));
        assert_eq!(Type::U64.int_bounds(), Some((0, u64::MAX as i128)));
        assert_eq!(Type::F64.int_bounds(), None);
        assert_eq!(Type::Infer.display(), "_");
    }

    #[test]
    fn drop_info_is_transitive_and_recursion_safe() {
        let mut p = parse(
            "resource R [Open] struct H { r: R@Open } struct W { h: Slice<H>, n: Option<H> } enum Option<T> { Some(T), None } struct D { a: i64 } struct O { d: Option<D> } struct L { next: Slice<L>, a: [i64; 2] } drop D(s) {}",
        );
        let early = DropInfo::new(&p.unwrap());
        assert!(early.is_move_only(&Type::Struct("W".to_string())));
        assert!(!early.is_move_only(&Type::Struct("L".to_string())));
        p = parse(
            "resource R [Open] struct H { r: R@Open } enum Option<T> { Some(T), None } struct D { a: i64 } struct O { d: Option<D> } struct G<T> { g: Slice<T>, n: T } drop D(s) {}",
        );
        let mut p = p.unwrap();
        p.structs[0].crate_name = "k".to_string();
        let mut rec = p.structs[1].clone();
        rec.name = "Rec".to_string();
        rec.fields = vec![("x".to_string(), Type::Struct("Rec".to_string()))];
        p.structs.push(rec);
        let info = DropInfo::new(&p);
        let s = |n: &str| Type::Struct(n.to_string());
        assert!(info.needs_drop(&s("D")) && info.needs_drop(&s("O")));
        assert!(info.needs_drop(&Type::Array(Box::new(s("D")), 2)));
        assert!(!info.needs_drop(&Type::Slice(Box::new(s("D")))));
        assert!(!info.needs_drop(&s("H")) && !info.needs_drop(&s("Rec")));
        assert!(info.is_move_only(&s("H")) && info.is_move_only(&s("k::H")));
        assert!(!info.is_move_only(&s("Rec")) && !info.is_move_only(&Type::I64));
        let g = |arg| Type::Generic {
            name: "G".to_string(),
            args: vec![arg],
        };
        assert!(info.needs_drop(&g(s("D"))) && !info.needs_drop(&g(Type::I64)));
        assert!(info.decl("D").is_some() && info.decl("H").is_none());
    }

    #[test]
    fn every_repository_word_file_still_parses() {
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    walk(&path, out);
                } else if path.extension().is_some_and(|e| e == "word") {
                    out.push(path);
                }
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = Vec::new();
        for dir in ["examples", "selfhost", "std"] {
            walk(&root.join(dir), &mut files);
        }
        files.sort();
        assert!(!files.is_empty());
        let tokens: Vec<_> = files
            .iter()
            .map(|f| {
                let src = std::fs::read_to_string(f).unwrap();
                tokenize(&src).unwrap_or_else(|e| panic!("{}: {e}", f.display()))
            })
            .collect();
        let mut structs = std::collections::HashSet::new();
        let mut enums = std::collections::HashSet::new();
        let mut aliases = std::collections::HashMap::new();
        let mut pending: Vec<usize> = (0..files.len()).collect();
        loop {
            let before = pending.len();
            let mut errors = Vec::new();
            pending.retain(|&i| {
                let mut local_aliases = aliases.clone();
                for win in tokens[i].windows(2) {
                    if matches!(win[0].kind, TokenKind::Struct | TokenKind::Enum) {
                        if let TokenKind::Ident(name) = &win[1].kind {
                            local_aliases.remove(name);
                        }
                    }
                }
                let mut p = Parser::with_known_types(
                    tokens[i].clone(),
                    local_aliases,
                    structs.clone(),
                    enums.clone(),
                );
                let parsed = if tokens[i].iter().any(|t| t.kind == TokenKind::Use) {
                    p.parse_program_raw()
                } else {
                    p.parse_program()
                };
                match parsed {
                    Ok(prog) => {
                        let namespace = files[i]
                            .ancestors()
                            .find(|dir| dir.parent().is_some_and(|p| p.ends_with("crates")))
                            .and_then(|dir| dir.file_name()?.to_str())
                            .map(|name| name.replace('-', "_"));
                        if let Some(ns) = namespace {
                            for s in prog.structs.iter().filter(|s| s.is_pub) {
                                structs.insert(format!("{ns}::{}", s.name));
                            }
                            for e in prog.enums.iter().filter(|e| e.is_pub) {
                                enums.insert(format!("{ns}::{}", e.name));
                            }
                            for a in prog.type_aliases.iter().filter(|a| a.is_pub) {
                                aliases.insert(
                                    format!("{ns}::{}", a.name),
                                    (a.base.clone(), a.refinement.clone()),
                                );
                            }
                        }
                        structs.extend(prog.structs.iter().map(|s| s.name.clone()));
                        enums.extend(prog.enums.iter().map(|e| e.name.clone()));
                        for a in prog.type_aliases {
                            aliases.insert(a.name, (a.base, a.refinement));
                        }
                        false
                    }
                    Err(e) => {
                        errors.push(format!("{}: {e}", files[i].display()));
                        true
                    }
                }
            });
            if pending.is_empty() {
                break;
            }
            assert!(pending.len() < before, "{}", errors.join("\n"));
        }
    }
}

#[cfg(test)]
mod phase3_tests {
    use crate::lexer::tokenize;
    use crate::parser::Parser;
    use word_ast::*;

    fn parse(src: &str) -> Result<Program, String> {
        Parser::new(tokenize(src)?).parse_program()
    }

    fn err(src: &str) -> String {
        parse(src).unwrap_err()
    }

    #[test]
    fn opaque_struct_with_invariants() {
        let p = parse(
            "pub opaque struct Buf<T> { ptr: i64, cap: i64, init: i64 } inv init >= 0 && init <= cap inv cap <= 16
             opaque struct Wrap { b: Buf<i64> } inv b.cap >= 0
             struct Plain { a: i64 }",
        )
        .unwrap();
        let s = &p.structs[0];
        assert!(s.is_pub && s.is_opaque);
        let inv: Vec<String> = s.invariants.iter().map(Expr::to_source).collect();
        assert_eq!(inv, ["((init >= 0) && (init <= cap))", "(cap <= 16)"]);
        assert_eq!(p.structs[1].invariants[0].to_source(), "(b.cap >= 0)");
        assert!(!p.structs[2].is_opaque && p.structs[2].invariants.is_empty());
    }

    #[test]
    fn plain_struct_invariants_preserve_visibility() {
        let p = parse("struct S { a: i64 } inv a >= 0").unwrap();
        assert!(!p.structs[0].is_opaque);
        assert_eq!(p.structs[0].invariants[0].to_source(), "(a >= 0)");
        assert!(parse("opaque fn f() {}").is_err());
    }

    #[test]
    fn opaque_old_and_inout_stay_identifiers() {
        let p = parse(
            "struct opaque { old: i64 }
             fn old(opaque: i64) -> i64 ens ret == old(opaque) { let inout: i64 = opaque; ret inout }",
        )
        .unwrap();
        assert!(!p.structs[0].is_opaque);
        assert_eq!(
            p.functions[0].ensures[0].to_source(),
            "(ret == old(opaque))"
        );
    }

    #[test]
    fn borrow_returns() {
        let p = parse(
            "struct inout { a: i64 }
             fn a(view s: Slice<u8>) -> view Slice<u8> { ret s }
             fn b<T>(inout x: T) -> inout T { ret mem.place::<T>(0) }
             fn c() -> inout { ret inout { a: 1 } }
             fn d() -> i64 { ret 1 }",
        )
        .unwrap();
        let own: Vec<Ownership> = p.functions.iter().map(|f| f.ret_ownership).collect();
        assert_eq!(
            own,
            [
                Ownership::View,
                Ownership::Inout,
                Ownership::Copy,
                Ownership::Copy
            ]
        );
        assert_eq!(p.functions[2].ret_ty, Type::Struct("inout".to_string()));
    }

    #[test]
    fn extern_c_cannot_return_a_borrow() {
        for src in [
            "extern \"C\" fn f(view s: Slice<u8>) -> view i64;",
            "extern \"C\" fn f(view s: i64) -> view i64 { ret s }",
            "extern \"C\" { fn f(inout s: i64) -> inout i64; }",
        ] {
            let e = err(src);
            assert!(e.contains("cannot return a borrow"), "{e}");
        }
    }

    #[test]
    fn mem_intrinsic_type_args() {
        let p = parse(
            "struct P { a: i64 } fn f() -> i64 { mem.put::<P>(0, P { a: 1 }); ret mem.size_of::<Slice<u8>>() }",
        )
        .unwrap();
        let body = &p.functions[0].body;
        let StmtKind::Return(e) = &body[1].kind else {
            panic!("expected ret");
        };
        assert!(matches!(&e.kind, ExprKind::Call { callee, type_args, .. }
            if callee == "mem.size_of" && type_args == &[Type::Slice(Box::new(Type::U8))]));
        assert_eq!(e.to_source(), "mem.size_of::<Slice<u8>>()");
        assert!(!p.has_generics());
        let open = parse("fn f<T>() -> i64 { ret mem.size_of::<T>() }").unwrap();
        assert!(open.has_generics());
        let mut stripped = open.clone();
        stripped.functions[0].type_params.clear();
        assert!(stripped.has_generics());
    }

    #[test]
    fn misplaced_intrinsic_type_args_are_rejected() {
        for src in [
            "fn f() { io.println::<i64>(1) }",
            "fn f() -> i64 { ret mem.size_of::<i64> }",
            "fn f() -> i64 { ret mem.size_of::x() }",
        ] {
            assert!(parse(src).is_err(), "{src}");
        }
    }

    #[test]
    fn invariants_count_for_has_generics() {
        let p = parse("opaque struct S { a: i64 } inv a >= size::<i64>()").unwrap();
        assert!(p.has_generics());
    }

    #[test]
    fn thread_and_env_result_types() {
        let p = parse(
            "fn f(x: i64) { let own t: Thread@Running = thread.spawn(w, x); let u = thread.spawn(w, x); let e = os.env(\"A\"); let n = atomic.load(x); rt.trap() }",
        )
        .unwrap();
        let running = Type::Resource {
            name: "Thread".to_string(),
            state: "Running".to_string(),
        };
        let lets: Vec<(Ownership, Type)> = p.functions[0]
            .body
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Let { ownership, ty, .. } => Some((*ownership, ty.clone())),
                _ => None,
            })
            .collect();
        assert_eq!(lets[0], (Ownership::Own, running.clone()));
        assert_eq!(lets[1], (Ownership::Own, running));
        assert_eq!(lets[2], (Ownership::Copy, Type::Slice(Box::new(Type::U8))));
        assert_eq!(lets[3], (Ownership::Copy, Type::Infer));
    }

    #[test]
    fn thread_named_values_keep_field_access() {
        let p = parse("struct S { rt: i64 } fn f(thread: S) -> i64 { ret thread.rt }").unwrap();
        let StmtKind::Return(e) = &p.functions[0].body[0].kind else {
            panic!("expected ret");
        };
        assert!(matches!(&e.kind, ExprKind::FieldAccess(_, f) if f == "rt"));
    }
}

#[cfg(test)]
mod forward_decl_tests {
    use crate::lexer::tokenize;
    use crate::parser::Parser;
    use std::collections::{HashMap, HashSet};
    use word_ast::*;

    fn parse(src: &str) -> Result<Program, String> {
        Parser::new(tokenize(src).unwrap()).parse_program()
    }

    const PRELUDE: &str = "enum Option<T> { Some(T), None } opaque struct Box<T> { p: i64 }";

    fn node_next(p: &Program) -> Type {
        p.structs.iter().find(|s| s.name == "Node").unwrap().fields[0]
            .1
            .clone()
    }

    fn option_box_node() -> Type {
        Type::Generic {
            name: "Option".into(),
            args: vec![Type::Generic {
                name: "Box".into(),
                args: vec![Type::Struct("Node".into())],
            }],
        }
    }

    #[test]
    fn self_referential_struct_parses_in_any_order() {
        let node = "struct Node { next: Option<Box<Node>>, v: i64 }";
        for src in [format!("{PRELUDE} {node}"), format!("{node} {PRELUDE}")] {
            assert_eq!(node_next(&parse(&src).unwrap()), option_box_node(), "{src}");
        }
        let p = Parser::with_known_types(
            tokenize(node).unwrap(),
            HashMap::new(),
            HashSet::from(["Box".to_string()]),
            HashSet::from(["Option".to_string()]),
        )
        .parse_program()
        .unwrap();
        assert_eq!(node_next(&p), option_box_node());
    }

    #[test]
    fn later_declared_types_are_usable() {
        let p = parse("struct N { e: E } enum E { A(Slice<u8>), B }").unwrap();
        assert_eq!(p.structs[0].fields[0].1, Type::Enum("E".into()));

        let p = parse(
            "fn f(s: S, e: E, o: O, g: G<i64>, a: A) -> i64 {
                let x = S { v: 1 }
                let y: E = E::B
                ret x.v
            }
            struct S { v: i64 }
            enum E { B }
            opaque struct O { v: i64 }
            struct G<T> { v: T }
            type A = B
            type B = Slice<Slice<G<S>>>",
        )
        .unwrap();
        let tys: Vec<Type> = p.functions[0].params.iter().map(|x| x.ty.clone()).collect();
        assert_eq!(tys[0], Type::Struct("S".into()));
        assert_eq!(tys[1], Type::Enum("E".into()));
        assert_eq!(tys[2], Type::Struct("O".into()));
        assert!(matches!(&tys[3], Type::Generic { name, .. } if name == "G"));
        assert_eq!(tys[4], p.type_aliases[1].base);
        assert_eq!(p.type_aliases[0].base, p.type_aliases[1].base);
        assert!(matches!(
            &p.functions[0].body[0],
            Stmt {
                kind: StmtKind::Let {
                    value: Expr {
                        kind: ExprKind::StructLit { .. },
                        ..
                    },
                    ..
                },
                ..
            }
        ));
    }

    #[test]
    fn unknown_and_unresolvable_types_still_fail_with_position() {
        for (src, want) in [
            ("struct S { a: Nope }", "line 1:15: unknown type 'Nope'"),
            (
                "fn f(x: A) {}\ntype A = B\ntype B = A",
                "line 1:9: unknown type 'A'",
            ),
            (
                "fn f(x: R) {}\nresource R [Open]",
                "line 1:9: unknown type 'R'",
            ),
            (
                "fn f(x: A) {}\nconst N: i64 = 2\ntype A = [i64; N]",
                "line 1:9: unknown type 'A'",
            ),
        ] {
            assert_eq!(parse(src).unwrap_err(), want, "{src}");
        }
    }

    #[test]
    fn recursive_types_do_not_hang_drop_info() {
        let p = parse(
            "struct A { a: A, b: [A; 2] }
             enum L { C(L), N }
             struct X { y: Y } struct Y { x: X }
             struct P<T, U> { t: T, u: U }
             struct G<T> { g: G<P<T, T>> }
             struct H { g: G<i64> }",
        )
        .unwrap();
        let info = DropInfo::new(&p);
        for name in ["A", "X", "Y"] {
            assert!(!info.needs_drop(&Type::Struct(name.into())), "{name}");
        }
        assert!(!info.needs_drop(&Type::Enum("L".into())));
        assert!(info.needs_drop(&Type::Struct("H".into())));
    }

    #[test]
    fn gate_v7_ast_regressions() {
        let deep_parens = format!(
            "fn f() -> i64 {{ ret {}1{}; }}",
            "(".repeat(250),
            ")".repeat(250)
        );
        assert!(
            parse(&deep_parens).is_err(),
            "deep parens must error cleanly instead of stack overflow"
        );
        let deep_bang = format!("fn f() -> bool {{ ret {}true; }}", "!".repeat(250));
        assert!(
            parse(&deep_bang).is_err(),
            "deep unary ! must error cleanly"
        );

        for bad_alias_use in [
            "type Pos = i64 { v > 0 }\nstruct S { x: Pos }",
            "type Pos = i64 { v > 0 }\nconst C: Pos = -5",
            "type Pos = i64 { v > 0 }\nenum E { A(Pos) }",
            "type Pos = i64 { v > 0 }\nfn f(a: [Pos; 2]) -> i64 { ret 0; }",
            "type Pos = i64 { v > 0 }\nstruct B<T> { x: T }\nfn f(b: B<Pos>) -> i64 { ret 0; }",
        ] {
            assert!(
                parse(bad_alias_use).is_err(),
                "refined alias in non-refinable slot must be rejected: {bad_alias_use}"
            );
        }

        assert!(
            parse(
                "struct B<T> { x: T }\nimpl<T> B<T> { fn f<T>(view self, y: T) -> i64 { ret 0; } }"
            )
            .is_err(),
            "method type parameter shadowing impl type parameter must be rejected"
        );

        let nested_tail = parse(
            "fn f(a: bool, b: bool) -> i64 { let x = if a { if b { 1 } else { 2 } } else { 3 }; ret x; }",
        )
        .expect("nested tail if-expr must parse cleanly");
        assert!(matches!(
            nested_tail.functions[0].body[0].kind,
            StmtKind::LetMatch { .. }
        ));

        let tail_try = parse(
            "enum Option<T> { Some(T), None }\n\
             fn g(x: i64) -> Option<i64> { ret Option::Some(x); }\n\
             fn f(c: bool) -> Option<i64> { let x = if c { g(42)? } else { 7 }; ret Option::Some(x); }",
        )
        .expect("tail ? in if-expr must retain its conditional origin");
        let StmtKind::Let {
            value:
                Expr {
                    kind: ExprKind::IfExpr { then_body, .. },
                    ..
                },
            ..
        } = &tail_try.functions[1].body[0].kind
        else {
            panic!()
        };
        assert!(matches!(
            then_body[0].kind,
            StmtKind::Expr(Expr {
                kind: ExprKind::Try(_),
                ..
            })
        ));

        let mut param_ref_ctx =
            parse("enum Color { Red, Blue }\nfn f(c: Color { v == .Red }) -> i64 { ret 0; }")
                .expect("contextual variant in param refinement must parse");
        word_surface::resolve_surface(&mut param_ref_ctx)
            .expect("contextual variant in param refinement must resolve");
        let pref = param_ref_ctx.functions[0].params[0]
            .refinement
            .as_ref()
            .unwrap();
        assert!(
            pref.to_source().contains("Color::Red"),
            "got: {}",
            pref.to_source()
        );

        let break_in_ifexpr = parse(
            "fn f() -> i64 { let s: i64 = 0; for i in 0..=3 { let v: i64 = if i == 1 { break; 0 } else { i }; s = s + v; } ret s; }",
        )
        .expect("for ..= with break in if-expr must parse");
        let body_src = format!("{:?}", break_in_ifexpr.functions[0].body);
        assert!(
            body_src.contains("__for_broke_0"),
            "must use break-aware peeled loop: {body_src}"
        );
    }

    #[test]
    fn gate_v8_ast_regressions() {
        let mut c3 = parse(
            "enum Option<T> { Some(T), None }\n\
             struct Bx<T> { v: Option<T>, k: T }\n\
             fn main() -> i64 { let b = Bx { v: .Some(4), k: 1 }; match b.v { .Some(q) => { ret q; } .None => { ret 0; } } }",
        )
        .expect("c3 must parse");
        word_surface::resolve_surface(&mut c3)
            .expect("c3 contextual variant on bare generic struct must resolve");
        let c3_src = format!("{:?}", c3.functions[0].body);
        assert!(
            c3_src.contains("Option") && !c3_src.contains("TypeParam(\"T\")"),
            "got: {c3_src}"
        );

        let mut c_def = parse(
            "enum Color { Red, Green }\n\
             const C: Color = .Green;\n\
             struct S { m: Color = .Green, n: i64 = if true { 1 } else { 2 } }\n\
             fn main() -> i64 { let s = S {}; ret s.n; }",
        )
        .expect("contextual const and struct defaults must parse");
        word_surface::resolve_surface(&mut c_def).expect("const and struct defaults must resolve");
        assert!(c_def.consts[0].value.to_source().contains("Color::Green"));
        assert!(c_def.structs[0].defaults[0]
            .as_ref()
            .unwrap()
            .to_source()
            .contains("Color::Green"));

        let mut m8 = parse(
            "struct P { x: i64 }\n\
             iface Two<T> { fn two(view self, a: T, b: i64) -> T; }\n\
             impl<T> Two<T> for P { fn two(view self, a: T, b: i64) -> T { ret a; } }\n\
             fn g2<U, A: Two<U>>(view t: A, x: U, y: U) -> U { let z = x; ret t.two(z, if true { z = y; 1 } else { 2 }); }",
        )
        .expect("m8 must parse");
        word_surface::resolve_surface(&mut m8).expect("m8 must resolve");
        let g2_fn = m8.functions.iter().find(|f| f.name == "g2").unwrap();
        let g2_dbg = format!("{:?}", g2_fn.body);
        assert!(
            g2_dbg.contains("__eval_"),
            "unbounded generic non-mutated owned arg must hoist LTR: {g2_dbg}"
        );

        let h1 = parse(
            "enum Maybe { Just(i64), Nothing }\n\
             fn mk(x: i64) -> Maybe { ret Maybe::Just(x); }\n\
             fn f() -> i64 {\n\
                 let last: i64 = 0;\n\
                 for i in 0..=2 inv last >= 0 {\n\
                     let v = match mk(i) { Maybe::Just(i) => i, Maybe::Nothing => { break } };\n\
                     last = i + v;\n\
                 }\n\
                 ret last;\n\
             }",
        )
        .expect("h1 peeled for ..= with LetMatch break must parse");
        let h1_dbg = format!("{:?}", h1.functions[1].body);
        assert!(
            h1_dbg.contains("__for_peel_"),
            "must use guarded one-shot while without arm splice: {h1_dbg}"
        );

        let t1 = parse(
            "fn f(z: bool, a: bool, b: bool) -> i64 {\n\
                 let r = if z { if a { if b { ret 1; } else { ret 2; } } else { 5 } } else { 6 };\n\
                 ret r;\n\
             }",
        )
        .expect("nested diverging if tail promotion must parse");
        assert!(matches!(
            t1.functions[0].body[0].kind,
            StmtKind::LetMatch { .. }
        ));

        let mut deep_match = String::from("fn f() -> i64 {\n");
        for _ in 0..160 {
            deep_match.push_str("match 1 { _ => ");
        }
        deep_match.push_str("ret 0;");
        for _ in 0..160 {
            deep_match.push_str(" }");
        }
        deep_match.push_str("\n}");
        assert!(
            parse(&deep_match).is_err(),
            "deep non-braced match arms must hit depth cap cleanly"
        );
    }
}
