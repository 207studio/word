use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn check(src: &str, accepted: bool) {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    let errors = Verifier::new(&program).verify_uncached().diagnostics;
    if accepted {
        assert!(errors.is_empty(), "{src}\n{errors:#?}");
    } else {
        assert!(
            errors
                .iter()
                .any(|e| matches!(e.code, "E_ASSERT_FAIL" | "E_CONTRACT_UNDECIDABLE")),
            "{src}\n{errors:#?}"
        );
    }
}

fn snapshot(src: &str, projection: &str) {
    for read in ["seq_get(s, 0)", "map_get(m, 7)"] {
        let body = src
            .replace(
                "STORE",
                "
            ghost let s:Seq<Cell> = seq_push(seq_empty(), x);
            ghost let m:Map<i64,Cell> = map_put(map_empty(), 7, x);
            assert(READ == x);
        ",
            )
            .replace("READ", read);
        check(
            &body.replace("GOAL", &projection.replace("READ", read)),
            true,
        );
        check(&body.replace("GOAL", &format!("{read} == x")), false);
        check(&body.replace("GOAL", &format!("x == {read}")), false);
    }
}

#[test]
fn embedded_array_tracks_writes() {
    snapshot(
        "struct Cell { n:i64, data:[i64;2] }
        fn f(inout x:Cell) req x.data[0] == 1 {
            STORE
            x.data[0] = 2;
            assert(GOAL);
        }",
        "READ.n == x.n",
    );
}

#[test]
fn embedded_slice_tracks_writes() {
    snapshot(
        "struct Cell { n:i64, data:Slice<i64> }
        fn f(inout x:Cell) req x.data.len > 0 && x.data[0] == 1 eff { mem } {
            STORE
            x.data[0] = 2;
            assert(GOAL);
        }",
        "READ.n == x.n && READ.data.len == x.data.len",
    );
}

#[test]
fn nested_point_preserves_scalar_projections() {
    snapshot(
        "struct Point { x:i64, y:i64 }
        struct Cell { data:Point, flag:bool }
        fn f(inout x:Cell) req x.data.x == 1 {
            STORE
            x.data.x = 2;
            assert(GOAL);
        }",
        "READ.data.x == 1 && READ.data.y == x.data.y && READ.flag == x.flag",
    );
}

#[test]
fn nested_models_track_same_length_updates() {
    for (ty, init, update) in [
        (
            "Seq<i64>",
            "seq_push(seq_empty(), 1)",
            "seq_set(x.data.items, 0, 2)",
        ),
        (
            "Map<i64,i64>",
            "map_put(map_empty(), 4, 1)",
            "map_put(x.data.items, 4, 2)",
        ),
    ] {
        snapshot(
            &format!(
                "struct Inner {{ n:i64, ghost items:{ty} = {init} }}
            struct Cell {{ data:Inner }}
            fn f(inout x:Cell) {{
                ghost x.data.items = {init};
                STORE
                ghost x.data.items = {update};
                assert(GOAL);
            }}"
            ),
            "READ.data.n == x.data.n",
        );
    }
}

#[test]
fn enum_payload_is_part_of_a_literal_snapshot() {
    let src = "enum Choice { A(i64), B }
        struct Cell { data:Choice }
        fn f() {
            ghost let s:Seq<Cell> = seq_push(seq_empty(), Cell {data:Choice::A(1)});
            assert(seq_get(s, 0) == Cell {data:Choice::A(1)});
        }";
    check(src, true);
    check(
        &src.replace("== Cell {data:Choice::A(1)", "== Cell {data:Choice::A(2)"),
        false,
    );
}

#[test]
fn owned_variant_fields_retain_the_payload_until_the_next_write() {
    let source = "struct Child { id: i64 }
        enum Branch { Leaf, Link(Child) }
        struct Parent { branch: Branch }
        fn preserve(inout root: Parent, view other: Parent) {
            ghost let xs: Seq<Parent> = seq_push(seq_empty(), root);
            UPDATE
            assert(same_value(seq_get(xs, 0), root));
        }";
    check(&source.replace("UPDATE", ""), true);
    for mutation in [
        "root.branch = Branch::Link(Child { id: 7 });",
        "root = other;",
        "match inout root.branch { Branch::Link(c) => { c.id = 2; } Branch::Leaf => {} }",
    ] {
        check(&source.replace("UPDATE", mutation), false);
    }
}

#[test]
fn aliased_enum_payload_cannot_use_tag_equality() {
    check(
        "enum Data { Items(Slice<i64>), Empty }
        struct Cell { data:Data }
        fn f(inout x:Cell) eff { mem } {
            ghost let s:Seq<Cell> = seq_push(seq_empty(), x);
            match x.data { Data::Items(xs) => { if xs.len > 0 { xs[0] = 2; } }, _ => {} }
            assert(seq_get(s, 0) == x);
        }",
        false,
    );
}

#[test]
fn map_key_equality_is_independent_of_record_projections() {
    let source = "struct Label { id:i64, metadata:i64 }
        fn f() {
            let a = Label { id: 1, metadata: 7 };
            let b = Label { id: 1, metadata: 8 };
            ghost let xs:Seq<Label> = seq_push(seq_push(seq_empty(), a), b);
            ghost let m:Map<Label,i64> = map_put(map_put(map_empty(), a, 1), b, 2);
            assert(seq_get(xs, 0).metadata != seq_get(xs, 1).metadata);
            assert(GOAL);
        }";
    check(&source.replace("GOAL", "map_get(m, b) == 2"), true);
    check(&source.replace("GOAL", "map_get(m, a) == 1"), false);
}

#[test]
fn keys_preserve_sequence_values() {
    let src = "struct Bytes { n:i64, ghost items:Seq<u8> = seq_empty() }
        struct Key { bytes:Bytes }
        model key units:Seq<u8> = bytes.items
        fn f(inout x:Key, inout y:Key) {
            ghost x.bytes.items = seq_view(\"abc\");
            ghost y.bytes.items = seq_view(\"abc\");
            ghost let m:Map<Key,i64> = map_put(map_empty(), x, 4);
            assert(map_get(m, y) == 4);
        }";
    check(src, true);
    check(
        &src.replace(
            "y.bytes.items = seq_view(\"abc\")",
            "y.bytes.items = seq_view(\"abd\")",
        ),
        false,
    );
}

#[test]
fn copied_record_keeps_stored_fields() {
    let src = "struct Cell { n:i64, value:f64 }
        fn copy<T>(x:T) -> T ens same_value(ret,old(x)) { ret x }
        fn f(x:Cell) req x.n == 1 {
            let y = copy(x);
            ghost let s:Seq<Cell> = seq_push(seq_empty(), y);
            x.n = 2;
            ghost let m:Map<i64,Cell> = map_put(map_empty(), 7, seq_get(s,0));
            assert(map_get(m,7).n == 1);
            assert(same_value(map_get(m,7).value,x.value));
            assert(same_value(y,map_get(m,7)));
        }";
    check(src, true);
    check(&src.replace("same_value(y,", "same_value(x,"), false);
    check(&src.replace(".n == 1);", ".n == 2);"), false);
}

#[test]
fn key_model_values_use_stored_contents() {
    let src = "struct Bytes { n:i64, ghost items:Seq<u8> = seq_empty() }
        struct Text { bytes:Bytes }
        model key units:Seq<u8> = bytes.items
        fn f(inout x:Text) {
            ghost x.bytes.items = seq_view(\"abc\");
            ghost let s:Seq<Text> = seq_push(seq_empty(), x);
            ghost let m:Map<i64,Text> = map_put(map_empty(), 7, seq_get(s,0));
            assert(same_value(map_get(m,7),x));
            ghost x.bytes.items = seq_view(\"xyz\");
            assert(!same_value(map_get(m,7),x));
        }";
    check(src, true);
    check(&src.replace("!same_value", "same_value"), false);
}

#[test]
fn equal_model_keys_preserve_distinct_record_fields() {
    let src = r#"struct Data { tag:i64, ghost data:Seq<i64> = seq_empty() }
        struct Packet { body:Data }
        model key entries:Seq<i64> = body.data
        fn f() {
            let a = Packet { body:Data { tag:1 } };
            let b = Packet { body:Data { tag:2 } };
            ghost a.body.data = seq_push(a.body.data, 11);
            ghost b.body.data = seq_push(b.body.data, 11);
            ghost let old_items:Seq<Packet> = seq_push(seq_empty(), a);
            ghost let items:Seq<Packet> = seq_set(old_items, 0, b);
            ghost let values:Map<i64, Packet> = map_put(map_empty(), 7, b);
            assert(GOAL);
        }"#;
    for (left, right) in [
        (
            "seq_get(old_items, 0).body.tag",
            "seq_get(items, 0).body.tag",
        ),
        (
            "seq_get(old_items, 0).body.tag",
            "map_get(values, 7).body.tag",
        ),
    ] {
        check(&src.replace("GOAL", &format!("{left} == {right}")), false);
        check(&src.replace("GOAL", &format!("{left} != {right}")), true);
    }
    for pair in ["a, b", "seq_get(old_items, 0), seq_get(items, 0)"] {
        check(&src.replace("GOAL", &format!("same_value({pair})")), false);
        check(&src.replace("GOAL", &format!("!same_value({pair})")), true);
    }
    check(&src.replace("GOAL", "a == b"), false);
    check(&src.replace("GOAL", "a != b"), true);
}

#[test]
fn returned_key_sequence_preserves_elements() {
    let src = r#"struct Bytes { n:i64, ghost data:Seq<u8> = seq_empty() }
        struct Text { bytes:Bytes }
        model key units:Seq<u8> = bytes.data
        fn read(x:Text) -> Text
            ens same_value(ret, seq_get(seq_push(seq_empty(), x), 0))
        { ret x }
        fn f(inout x:Text, inout z:Text) req x.bytes.n == z.bytes.n {
            ghost x.bytes.data = seq_view("ab");
            let y = read(x);
            ghost z.bytes.data = seq_view("ab");
            assert(seq_get(y.units, 0) == 97);
            assert(y.bytes.n == x.bytes.n);
            assert(same_value(y, z));
            ghost z.bytes.data = seq_view("ac");
            assert(y.units != z.units);
        }"#;
    check(src, true);
    let independent = src.replace(" req x.bytes.n == z.bytes.n", "");
    check(&independent, false);
    check(
        &independent.replace("same_value(y, z)", "y.units == z.units"),
        true,
    );
    check(&src.replace("== 97", "== 98"), false);
    check(&src.replace("!= z.units", "== z.units"), false);
}

#[test]
fn returned_key_sequence_preserves_symbolic_inputs() {
    let src = r#"struct Packet { ghost data:Seq<i64> = seq_empty(), label:i64 }
        struct Envelope { packet:Packet }
        model key entries:Seq<i64> = packet.data
        fn carry(x:Envelope) -> Envelope
            ens same_value(ret, seq_get(seq_push(seq_empty(), x), 0))
        { ret x }
        fn f(x:Envelope, z:Envelope)
            req seq_len(x.entries) == 3
            req seq_get(x.entries, 1) == 41
            req seq_len(z.entries) == 3
        {
            let saved = carry(x);
            let other = carry(z);
            assert(seq_len(saved.entries) == 3);
            assert(seq_get(saved.entries, 1) == 41);
        }"#;
    check(src, true);
    check(
        &src.replace("ens same_value", "ens true && same_value"),
        true,
    );
    check(&src.replace("saved.entries, 1", "other.entries, 1"), false);
    check(
        &src.replace("saved.entries, 1) == 41", "saved.entries, 1) == 42"),
        false,
    );
}

#[test]
fn byte_strings_are_stored_by_value() {
    let src = "fn f() {
        ghost let s:Seq<Slice<u8>> = seq_push(seq_empty(), \"abc\");
        ghost let m:Map<i64,Slice<u8>> = map_put(map_empty(), 7, seq_get(s,0));
        assert(same_value(map_get(m,7),\"abc\"));
    }";
    check(src, true);
    check(&src.replace(",\"abc\"", ",\"abd\""), false);
}
