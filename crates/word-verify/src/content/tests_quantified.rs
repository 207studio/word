use crate::Verifier;
use word_parse::{lexer::tokenize, parser::Parser};

fn errors(src: &str) -> Vec<crate::Diagnostic> {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(src: &str) {
    let errors = errors(src);
    assert!(errors.is_empty(), "{src}\n{errors:#?}");
}

fn rejects(src: &str) {
    assert!(!errors(src).is_empty(), "{src}");
}

#[test]
fn user_stack_uses_real_slots_and_an_immutable_snapshot() {
    let src = include_str!("../../../../examples/stage98_user_stack.word");
    proves(src);
    rejects(&src.replace("slots[self.size] = value;", "slots[self.size] = 0;"));
    rejects(&src.replace("let top = slots[self.size];", "let top = slots[0];"));
    rejects(&src.replace("map_put(first, other, y)", "map_put(first, k, y)"));
}

#[test]
fn sequence_update_swap_and_pop_preserve_the_frame() {
    proves(
        "fn f(a:[i64;3], v:i64) {
        ghost let s: Seq<i64> = seq_view(a, 2);
        ghost let t: Seq<i64> = seq_swap(seq_push(s, v), 0, 2);
        ghost let u: Seq<i64> = seq_pop(seq_set(t, 1, v));
        assert(seq_len(s) == 2 && seq_get(s, 0) == a[0]);
        assert(seq_len(t) == 3 && seq_get(t, 0) == v);
        assert(seq_get(t, 1) == a[1] && seq_get(t, 2) == a[0]);
        assert(seq_len(u) == 2 && seq_get(u, 0) == v && seq_get(u, 1) == v);
        assert(seq_len(seq_empty()) == 0);
    }",
    );
    proves(
        "fn f(view xs:Slice<i64>, i:i64, j:i64) req i >= 0 && i < xs.len && j >= 0 && j < xs.len {
        ghost let s: Seq<i64> = seq_view(xs);
        ghost let t: Seq<i64> = seq_swap(s, i, j);
        assert(seq_get(t, j) == xs[i] && seq_get(t, i) == xs[j]);
        assert(perm(t, s));
    }",
    );
}

#[test]
fn partial_operations_require_domain_evidence() {
    for src in [
        "fn f() { ghost let s: Seq<i64> = seq_pop(seq_empty()); }",
        "fn f() { ghost let s: Seq<i64> = seq_set(seq_empty(), 0, 1); }",
        "fn f() { ghost let s: Seq<i64> = seq_swap(seq_push(seq_empty(), 3), 1, 0); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, 3); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, -1); }",
        "fn f(a:[i64;2]) { ghost let s: Seq<i64> = seq_view(a, 1); assert(seq_get(s, 1) == a[1]); }",
        "fn f() { ghost let m: Map<i64, i64> = map_empty(); ghost let n: i64 = map_get(m, 0); }",
        "fn f() { ghost let m: Map<i64, i64> = map_put(map_empty(), 1, 2); assert(map_get(map_del(m, 1), 1) == 2); }",
        "fn f(k:i64, j:i64) { ghost let m: Map<i64, i64> = map_put(map_empty(), k, 1); assert(map_has(m, j)); }",
        "fn f(x:i64) { ghost let s: Seq<i64> = seq_push(seq_empty(), x + 1); }",
    ] { rejects(src); }
}

#[test]
fn typed_collections_preserve_booleans() {
    proves(
        "fn f(b:bool) {
        ghost let s: Seq<bool> = seq_push(seq_empty(), b);
        ghost let m: Map<bool,bool> = map_put(map_empty(), b, true);
        assert(seq_get(s, 0) == b);
        assert(map_get(m, b));
        assert(!map_has(map_del(m, b), b));
    }",
    );
}

#[test]
fn vector_reads_depend_on_the_actual_storage_offset() {
    let source = "pub opaque struct RawBuf__i64 { ptr: i64, init: i64, cap: i64 }
        pub opaque struct Vec__i64 { buf: RawBuf__i64 }
        fn fetch(view b: RawBuf__i64, i: i64) -> i64 eff { mem, raw_mem } {
            ret mem.copy::<i64>(b.ptr, i * mem.size_of::<i64>());
        }
        fn renamed(view xs: Vec__i64, i: i64) -> i64 eff { mem } {
            ret fetch(xs.buf, i);
        }
        impl Vec__i64 {
            fn get(view self, index: i64) -> i64 eff { mem } { ret renamed(self, index); }
        }";
    let read = |src: &str| {
        let mut ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
        ast.structs[0].crate_name = "std-alloc".into();
        ast.structs[0].mono_origin = Some("RawBuf".into());
        ast.structs[1].crate_name = "std-collections".into();
        ast.structs[1].mono_origin = Some("Vec".into());
        ast.functions[0].crate_name = "std-alloc".into();
        ast.functions[1].crate_name = "std-collections".into();
        ast.functions[2].crate_name = "std-collections".into();
        let verifier = Verifier::new(&ast);
        let cx = crate::UnitCx::new(&verifier.frozen);
        matches!(
            cx.collection_operation(&ast.functions[2]),
            Some(super::Operation::Get)
        )
    };
    assert!(read(source));
    assert!(!read(
        &source.replace("renamed(self, index)", "renamed(self, 0)")
    ));
    assert!(!read(&source.replace("renamed(self, index)", "0")));
    assert!(!read(&source.replace("i * mem.size_of", "0 * mem.size_of")));
    assert!(!read(
        &source.replace("fetch(xs.buf, i)", "fetch(xs.buf, 0)")
    ));
    assert!(!read(
        &source
            .replace("renamed", "std_collections__vec_get")
            .replace("ret fetch(xs.buf, i);", "ret 9;")
    ));
}

#[test]
fn resizing_keeps_the_allocated_prefix() {
    let source = "struct Pairs { pairs: i64, slots: i64, cap: i64 }
    fn resize(inout b: Pairs, capacity: i64) -> bool {
        let row = 16;
        let size = capacity * row;
        if size > 268435456 { ret false; }
        if b.cap > 0 {
            mem.free(b.slots, b.cap * 5);
            if capacity > b.cap {
                b.pairs = mem.realloc(b.pairs, b.cap * row, size);
            }
        } else { b.pairs = mem.alloc(size); }
        b.slots = mem.alloc(capacity * 5);
        b.cap = capacity;
        ret true;
    }";
    let recognizes = |source: &str| {
        let mut ast = Parser::new(tokenize(source).unwrap())
            .parse_program()
            .unwrap();
        ast.functions[0].crate_name = "std-alloc".into();
        super::table::preserves_pairs_on_resize(&ast.functions[0]).is_some()
    };
    assert!(recognizes(source));
    for invalid in [
        source.replace("b.cap * row, size", "b.cap * row, 8"),
        source.replace("b.cap * row, size", "8, size"),
        source.replace("capacity > b.cap", "capacity < b.cap"),
        source.replace("capacity * row", "capacity * 8"),
        source.replace(
            "b.pairs = mem.realloc",
            "b.pairs = mem.realloc(b.pairs, b.cap * row, 8); b.pairs = mem.realloc",
        ),
    ] {
        assert!(!recognizes(&invalid), "{invalid}");
    }
}
