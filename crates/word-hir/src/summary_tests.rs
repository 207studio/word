use crate::{compute_summaries, FnSummary, MemorySource, RoReturn, RoWrite};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const D: &str = "struct D { p: i64 }\n\
    drop D(self) eff { mem, raw_mem } { mem.free(self.p, 16); }\n\
    fn mk(p: i64) -> D { ret D { p: p }; }\n";

fn summary(src: &str, name: &str) -> FnSummary {
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    compute_summaries(&program)
        .get_for_callee("", name)
        .unwrap()
        .clone()
}

fn frees(src: &str, name: &str) -> Vec<usize> {
    summary(src, name).frees_params.into_iter().collect()
}

fn with_d(body: &str, name: &str) -> Vec<usize> {
    frees(&format!("{D}{body}"), name)
}

fn kill_frees(body: &str) -> Vec<usize> {
    with_d(
        &format!("fn kill(p: i64) -> i64 eff {{ mem, raw_mem }} {{ {body} }}\n"),
        "kill",
    )
}

#[test]
fn inline_array_writes_keep_sibling_ownership_separate() {
    let src = r#"
        struct Entry { p: i64 }
        struct Row { entries: [Entry; 8], buf: i64 }
        struct Data { row: Row }
        fn write(inout data: Data, p: i64) {
            for i in 0..8 { data.row.entries[i] = Entry { p: p }; }
        }
        fn release_buffer(inout data: Data, p: i64) eff { raw_mem, mem } {
            write(data, p);
            mem.free(data.row.buf, 8);
        }
        fn release_entry(inout data: Data, p: i64) eff { raw_mem, mem } {
            write(data, p);
            mem.free(data.row.entries[0].p, 8);
        }
    "#;
    assert_eq!(frees(src, "release_buffer"), [0]);
    assert_eq!(frees(src, "release_entry"), [0, 1]);
}

#[test]
fn lengths_do_not_transfer_the_input_storage_to_a_copy() {
    let src = r#"
        struct Owned { ptr: i64, len: i64 }
        drop Owned(self) eff { mem, raw_mem } { mem.free(self.ptr, self.len); }
        fn copy(view bytes: Slice<u8>) -> Owned eff { mem, raw_mem } {
            ret Owned { ptr: mem.alloc(bytes.len), len: bytes.len };
        }
        fn read(view bytes: Slice<u8>) eff { mem, raw_mem } {
            let local = copy(bytes);
        }
        fn length(view bytes: Slice<u8>) -> i64 { ret bytes.len; }
        fn count(view bytes: Slice<u8>) -> i64 { ret slice.len(bytes); }
        fn field(view o: Owned) -> i64 { ret o.len; }
        fn address(view bytes: Slice<u8>) -> i64 eff { raw_mem } { ret slice.ptr(bytes); }
    "#;
    assert!(frees(src, "read").is_empty());
    for name in ["copy", "length", "count"] {
        assert!(summary(src, name).returns_params.is_empty(), "{name}");
    }
    for name in ["field", "address"] {
        assert_eq!(
            summary(src, name).returns_params,
            BTreeSet::from([0]),
            "{name}"
        );
    }
}

#[test]
fn transferring_an_owned_value_preserves_the_live_source() {
    let src = format!(
        "{D}
        enum Maybe {{ Full(D), Empty }}
        fn change(inout x: D, own y: D) -> D {{
            let own saved: D = x;
            x = y;
            ret saved;
        }}
        fn choose(own m: Maybe, own d: D) -> D {{
            match m {{
                Maybe::Full(v) => {{ ret v; }}
                Maybe::Empty => {{ ret d; }}
            }}
        }}
        fn discard(own m: Maybe) {{
            match m {{
                Maybe::Full(v) => {{}}
                Maybe::Empty => {{}}
            }}
        }}"
    );
    let change = summary(&src, "change");
    assert!(change.frees_params.is_empty(), "{change:?}");
    assert_eq!(change.returns_params, BTreeSet::from([0]));
    assert_eq!(frees(&src, "choose"), vec![1]);
    assert_eq!(frees(&src, "discard"), vec![0]);
}

#[test]
fn putting_an_owner_transfers_it_and_preserves_its_provenance() {
    let src = format!(
        "{D}
        fn put(dst: i64, own value: D) eff {{ mem, raw_mem }} {{ mem.put::<D>(dst, 0, value); }}
        fn add(dst: i64, p: i64) eff {{ mem, raw_mem }} {{ mem.put::<D>(dst, 0, mk(p)); }}
        fn pop(dst: i64) eff {{ mem, raw_mem }} {{ let d = mem.take::<D>(dst, 0); }}
        fn both(dst: i64, p: i64) eff {{ mem, raw_mem }} {{ add(dst, p); pop(dst); }}"
    );
    for name in ["put", "add"] {
        let s = summary(&src, name);
        assert!(s.frees_params.is_empty(), "{s:?}");
        assert!(s.memory.stores[&0].contains(&MemorySource::Param(1)));
    }
    assert!(summary(&src, "both").frees_params.contains(&1));
}

#[test]
fn a_constant_base_plus_an_inout_array_element_is_a_scalar_offset() {
    let src = "const BASE: i64 = 1;
        fn send(inout page: [i64; 8]) -> i64 {
            let count = page[0];
            if count < 0 || count >= 7 { ret 5; }
            let index = BASE + count;
            page[index] = 9;
            page[0] = count + 1;
            ret 0;
        }";
    assert!(frees(src, "send").is_empty());
    let freeing = "const BASE: i64 = 0;
        fn release(inout page: [i64; 8]) eff { mem, raw_mem } {
            let ptr = BASE + page[0];
            mem.free(ptr, 16);
        }";
    assert_eq!(frees(freeing, "release"), [0]);
}

#[test]
fn inferred_call_result_local_is_dropped() {
    assert_eq!(kill_frees("let d = mk(p); ret 0;"), [0]);
}

#[test]
fn discarded_temporaries_are_dropped() {
    assert_eq!(kill_frees("mk(p); ret 0;"), [0]);
    assert_eq!(kill_frees("if 1 > 0 { mk(p); } ret 0;"), [0]);
    assert_eq!(
        kill_frees("let i = 0; while i < 1 { i = i + 1; mk(p); } ret 0;"),
        [0]
    );
}

#[test]
fn inferred_match_if_and_block_tail_values_are_dropped() {
    assert_eq!(
        kill_frees("let a = match p { 0 => mk(p), _ => mk(p) }; ret 0;"),
        [0]
    );
    assert_eq!(
        kill_frees("let c = 1; let d = if c > 0 { let t = mk(p); t } else { mk(0) }; ret 0;"),
        [0]
    );
}

#[test]
fn field_of_inferred_drop_value_is_dropped() {
    assert_eq!(kill_frees("let d = mk(0); d.p = p; ret 0;"), [0]);
    assert_eq!(
        with_d(
            "fn st(inout d: D, p: i64) -> i64 { d.p = p; ret 0; }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let d = mk(0); let z = st(d, p); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn moved_and_returned_values_are_not_dropped() {
    let none: [usize; 0] = [];
    assert_eq!(
        with_d("fn keep(p: i64) -> D { let d = mk(p); ret d; }\n", "keep"),
        none
    );
    assert_eq!(
        with_d(
            "fn keep(p: i64) -> D { let d = mk(p); let e = d; ret e; }\n",
            "keep"
        ),
        none
    );
    assert_eq!(
        with_d(
            "struct W { d: D }\nfn keep(p: i64) -> W { let d = mk(p); ret W { d: d }; }\n",
            "keep"
        ),
        none
    );
}

#[test]
fn match_binding_may_shadow_its_scrutinee() {
    let src = "enum O { S(D), N }\n\
         fn get(own x: O) -> D { match x { O::S(x) => ret x, O::N => ret mk(0), } }\n";
    assert_eq!(
        summary(&format!("{D}{src}"), "get").returns_params,
        BTreeSet::from([0])
    );
}

#[test]
fn drop_through_a_generic_owner_is_not_lost() {
    assert_eq!(
        with_d(
            "fn sink<T>(own x: T) -> i64 { ret 0; }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let d = mk(p); let z = sink(d); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn array_backed_slice_store_keeps_provenance() {
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); slice.set(s, 0, p); mem.free(a[0], 16); ret 0;"),
        [0]
    );
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); let t = slice.sub(s, 0, 1); slice.set(t, 0, p); mem.free(a[0], 16); ret 0;"),
        [0]
    );
    assert_eq!(
        kill_frees("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); slice.set(s, 0, p); let q = slice.get(s, 0); mem.free(q, 16); ret 0;"),
        [0]
    );
}

#[test]
fn slice_store_through_callee_and_struct_field_keeps_provenance() {
    let wr = "fn wr(s: Slice<i64>, p: i64) -> i64 eff { mem } { slice.set(s, 0, p); ret 0; }\n";
    assert_eq!(
        frees(
            &format!("{wr}fn kill(p: i64) -> i64 eff {{ mem, raw_mem }} {{ let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); let z = wr(s, p); mem.free(a[0], 16); ret 0; }}\n"),
            "kill"
        ),
        [0]
    );
    assert_eq!(
        frees(
            "struct H { s: Slice<i64> }\n\
             fn kill(p: i64) -> i64 eff { mem, raw_mem } { let a: [i64; 2] = [0, 0]; let h = H { s: slice.from_array(a, 0, 2) }; slice.set(h.s, 0, p); mem.free(a[0], 16); ret 0; }\n",
            "kill"
        ),
        [0]
    );
}

fn regrow(body: &str) -> bool {
    let src = format!(
        "struct B {{ ptr: i64, cap: i64 }}\n\
         fn regrow(inout b: B, c: i64) -> i64 eff {{ mem, raw_mem }} {{ {body} }}\n"
    );
    let s = summary(&src, "regrow");
    assert!(s.frees_params.contains(&0), "{body}");
    s.replaces_params.contains(&0)
}

#[test]
fn replacement_must_follow_the_free_on_every_path() {
    for body in [
        "mem.free(b.ptr, 16); if c > 0 { b.ptr = mem.alloc(16); } ret 0;",
        "mem.free(b.ptr, 16); if c > 0 { ret 0; } b.ptr = mem.alloc(16); ret 0;",
        "b.ptr = mem.alloc(16); mem.free(b.ptr, 16); ret 0;",
        "mem.free(b.ptr, 16); let i = 0; while i < c { i = i + 1; b.ptr = mem.alloc(16); } ret 0;",
        "mem.free(b.ptr, 16); b.ptr = b.ptr; ret 0;",
        "let q = b.ptr; mem.free(q, 16); b.ptr = q; ret 0;",
        "mem.free(b.ptr, 16); b = B { ptr: b.ptr, cap: 0 }; ret 0;",
    ] {
        assert!(!regrow(body), "{body}");
    }
    for body in [
        "mem.free(b.ptr, 16); b.ptr = mem.alloc(16); ret 0;",
        "mem.free(b.ptr, 16); if c > 0 { b.ptr = mem.alloc(16); } else { b.ptr = 0; } ret 0;",
        "let q = b.ptr; b.ptr = mem.alloc(16); mem.free(q, 16); ret 0;",
        "mem.free(b.ptr, 16); b = B { ptr: mem.alloc(16), cap: b.cap }; ret 0;",
    ] {
        assert!(regrow(body), "{body}");
    }
}

#[test]
fn reserve_with_early_returns_before_the_free_replaces() {
    let src = "struct RawBuf<T> { ptr: i64, cap: i64, init: i64 }\n\
         pub fn rawbuf_reserve<T>(inout b: RawBuf<T>, need: i64) eff { mem, raw_mem } {\n\
             if need <= b.cap { ret; }\n\
             let max = 268435456 / mem.size_of::<T>();\n\
             if need > max { rt.trap(); }\n\
             let grown = b.cap * 2;\n\
             if grown < need { grown = need; }\n\
             let fresh = mem.alloc(grown * mem.size_of::<T>());\n\
             if b.init > 0 { mem.move_bytes(fresh, 0, b.ptr, 0, b.init * mem.size_of::<T>()); }\n\
             if b.cap > 0 { mem.free(b.ptr, b.cap * mem.size_of::<T>()); }\n\
             b.ptr = fresh;\n\
             b.cap = grown;\n\
         }\n";
    let s = summary(src, "rawbuf_reserve");
    assert_eq!(s.frees_params, BTreeSet::from([0]));
    assert_eq!(s.replaces_params, BTreeSet::from([0]));
}

#[test]
fn overwriting_a_drop_local_frees_the_old_value() {
    assert_eq!(kill_frees("let d: D = mk(p); d = mk(0); ret 0;"), [0]);
    assert_eq!(
        with_d(
            "fn kill(p: i64) -> D { let d: D = mk(p); d = mk(0); ret d; }\n",
            "kill"
        ),
        [0]
    );
    let none: [usize; 0] = [];
    assert_eq!(
        with_d(
            "fn keep(p: i64) -> D { let d: D = mk(0); d = mk(p); ret d; }\n",
            "keep"
        ),
        none
    );
}

#[test]
fn overwriting_an_inout_drop_value_frees_and_replaces() {
    let ow = "fn ow(inout d: D) -> i64 eff { mem, raw_mem } { d = D { p: 0 }; ret 0; }\n";
    let s = summary(&format!("{D}{ow}"), "ow");
    assert_eq!(s.frees_params, BTreeSet::from([0]));
    assert_eq!(s.replaces_params, BTreeSet::from([0]));
    assert_eq!(
        with_d(
            &format!("{ow}fn kill(p: i64) -> D {{ let d: D = mk(p); let z = ow(d); ret d; }}\n"),
            "kill"
        ),
        [0]
    );
}

#[test]
fn overwriting_a_drop_field_frees_the_old_value() {
    assert_eq!(
        with_d(
            "struct W { d: D }\nfn kill(p: i64) -> W { let w = W { d: mk(p) }; w.d = mk(0); ret w; }\n",
            "kill"
        ),
        [0]
    );
}

#[test]
fn shadowed_returned_name_does_not_exempt_the_inner_value() {
    assert_eq!(
        with_d(
            "fn kill2(p: i64) -> D { if p > 0 { let d: D = D { p: p }; } let d: D = D { p: 0 }; ret d; }\n",
            "kill2"
        ),
        [0]
    );
}

#[test]
fn projected_method_receivers_preserve_effects_in_either_declaration_order() {
    let types = "struct Cell { address: i64, tag: i64 } struct Row { cell: Cell }";
    let method = "impl Cell {
        fn update(view self, value: i64) eff { mem, raw_mem } {
            mem.store_i64(self.address, 0, value);
        }
    }";
    for name in ["A", "Z"] {
        let code = format!(
            "{types} fn {name}(view row: Row, value: i64) {{ row.cell.update(value); }} {method}"
        );
        let effects = summary(&code, name);
        assert_eq!(effects.derefs_params, [0].into());
        assert_eq!(
            effects.derefs_param_fields[&0],
            Some(["cell.address".into()].into())
        );
        assert!(effects.transitive_effects.contains("raw_mem"));
    }
}

#[test]
fn memory_access_composes_parameter_projections() {
    let src = "struct Pair { a: i64, b: i64 }
        struct Row { pair: Pair }
        fn read(p:i64) -> i64 eff { mem, raw_mem } { let q = p; ret mem.load_i64(q, 0); }
        fn write(v:i64, p:i64) eff { mem, raw_mem } { mem.store_i64(p, 0, v); }
        fn both(view r:Row, v:i64) -> i64 eff { mem, raw_mem } { write(v, r.pair.a); ret read(r.pair.b); }
        fn move_bytes(a:i64, n:i64, b:i64) eff { mem, raw_mem } { mem.move_bytes(b, 0, a, 0, n); }
        fn indirect(p:i64) -> i64 eff { mem, raw_mem } { ret read(mem.load_i64(p,0)); }";
    let both = summary(src, "both");
    assert_eq!(both.derefs_params, [0].into());
    assert_eq!(
        both.derefs_param_fields[&0],
        Some(["pair.a".into(), "pair.b".into()].into())
    );
    assert!(both.frees_params.is_empty());
    assert_eq!(summary(src, "write").derefs_params, [1].into());
    assert_eq!(summary(src, "move_bytes").derefs_params, [0, 2].into());
    assert_eq!(summary(src, "indirect").memory.derefs, [0].into());
}

#[test]
fn canonical_bytes_cover_every_field() {
    let set = || BTreeSet::from([1usize]);
    let names = || BTreeSet::from(["x".to_string()]);
    type Mutation = fn(&mut FnSummary, BTreeSet<usize>, BTreeSet<String>);
    let mutations: Vec<Mutation> = vec![
        |s, _, _| s.canonical_key = "k".into(),
        |s, _, _| s.ret_ro = RoReturn::Whole,
        |s, _, _| s.param_ro_writes = BTreeMap::from([(0, RoWrite::Whole)]),
        |s, v, _| s.derefs_params = v,
        |s, _, n| s.derefs_param_fields = BTreeMap::from([(0, Some(n))]),
        |s, v, _| s.memory.derefs = v,
        |s, v, _| s.frees_params = v,
        |s, _, n| s.frees_param_fields = BTreeMap::from([(0, Some(n))]),
        |s, v, _| s.explicit_frees = v,
        |s, v, _| s.opaque_inputs = v,
        |s, v, _| s.replaces_params = v,
        |s, v, _| s.param_stores = BTreeMap::from([((0, String::new()), v)]),
        |s, v, _| s.returns_params = v,
        |s, _, n| s.return_fields = BTreeMap::from([(0, Some(n))]),
        |s, _, _| {
            s.return_sources =
                BTreeMap::from([("@Ok".into(), BTreeSet::from([MemorySource::Param(1)]))])
        },
        |s, v, _| s.mutates_params = v,
        |s, v, _| s.memory.frees = v,
        |s, v, _| s.memory.explicit_frees = v,
        |s, v, _| s.memory.returns = v,
        |s, _, _| s.memory.result = BTreeSet::from([MemorySource::Param(1)]),
        |s, _, _| s.memory.result = BTreeSet::from([MemorySource::Memory(1)]),
        |s, _, _| s.memory.stores = BTreeMap::from([(0, BTreeSet::from([MemorySource::Param(1)]))]),
        |s, v, _| s.memory.indirect_writes = v,
        |s, v, _| s.memory.loads = BTreeMap::from([((0, String::new()), v)]),
        |s, _, n| s.direct_effects = n,
        |s, _, n| s.transitive_effects = n,
        |s, _, _| s.in_recursive_scc = true,
        |s, _, n| s.scc_members = n,
    ];
    let mut seen = BTreeSet::from([FnSummary::default().canonical_bytes()]);
    for (i, mutate) in mutations.iter().enumerate() {
        let mut s = FnSummary::default();
        mutate(&mut s, set(), names());
        assert!(seen.insert(s.canonical_bytes()), "mutation {i}");
    }
}

fn dag(depth: usize, leaf: &str, member: impl Fn(usize, usize) -> String) -> String {
    let mut src: String = (0..depth).map(|i| member(i, i + 1)).collect();
    src.push_str(leaf);
    src
}

#[test]
fn dag_shaped_types_are_summarised_in_linear_time() {
    let start = Instant::now();
    let structs = |leaf: &str| {
        dag(40, leaf, |i, n| {
            format!("struct S{i} {{ f0: S{n}, f1: S{n} }}\n")
        })
    };
    for (leaf, slices) in [
        ("struct S40 { }\n", false),
        ("struct S40 { s: Slice<u8> }\n", true),
    ] {
        let src = format!(
            "{}fn stub(x: S0) -> S0 {{ }}\nfn f(view s: S0) -> S0 {{ ret s; }}\n",
            structs(leaf)
        );
        let s = summary(&src, "stub");
        assert_eq!(s.ret_ro != RoReturn::None, slices);
        assert_eq!(s.param_ro_writes.contains_key(&0), slices);
        summary(&src, "f");
    }
    let enums = dag(40, "enum E40 { A }\n", |i, n| {
        format!("enum E{i} {{ A(E{n}), B(E{n}) }}\n")
    });
    summary(
        &format!("{enums}fn f(e: E0) -> E0 {{ let x = e; ret x; }}\n"),
        "f",
    );
    let drops = dag(
        23,
        "struct S23 { p: i64 }\ndrop S23(self) eff { mem, raw_mem } { mem.free(self.p, 16); }\n",
        |i, n| format!("struct S{i} {{ f0: S{n}, f1: S{n} }}\n"),
    );
    assert_eq!(
        frees(
            &format!("{drops}fn f(own s: S0) -> i64 {{ ret 0; }}\n"),
            "f"
        ),
        [0]
    );
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
}

const B: &str = "struct B { ptr: i64, cap: i64 }\nstruct O { inner: B, n: i64 }\n\
    fn regrow(inout b: B) -> i64 eff { mem, raw_mem } { mem.free(b.ptr, 16); b.ptr = mem.alloc(16); ret 0; }\n";

fn replaces(params: &str, body: &str) -> bool {
    let src = format!("{B}fn target({params}) -> i64 eff {{ mem, raw_mem }} {{ {body} ret 0; }}\n");
    let s = summary(&src, "target");
    assert!(s.frees_params.contains(&0), "{body}");
    s.replaces_params.contains(&0)
}

#[test]
fn a_value_derived_from_the_freed_pointer_is_not_a_replacement() {
    for body in [
        "let q = b.ptr + 0; mem.free(b.ptr, 16); b.ptr = q;",
        "let a: [i64; 1] = [b.ptr]; mem.free(b.ptr, 16); b.ptr = a[0];",
        "let t = B { ptr: b.ptr, cap: 0 }; mem.free(b.ptr, 16); b.ptr = t.ptr;",
        "let q = if b.cap > 0 { b.ptr } else { 0 }; mem.free(b.ptr, 16); b.ptr = q;",
        "let q = match b.cap { 0 => 0, _ => b.ptr }; mem.free(b.ptr, 16); b.ptr = q;",
        "let q = b.ptr as u64; mem.free(b.ptr, 16); b.ptr = q as i64;",
        "let a = mem.alloc(16); mem.store_i64(a, 0, b.ptr); mem.free(b.ptr, 16); b.ptr = mem.load_i64(a, 0);",
        "let q = b.ptr + 0; mem.free(b.ptr, 16); b = B { ptr: q, cap: 0 };",
        "let q = b.ptr; b.ptr = mem.alloc(16); mem.free(q, 16); b.ptr = q;",
        "let q = b.ptr; let z = regrow(b); b.ptr = q;",
        "b = B { ptr: mem.alloc(16), cap: 16 }; mem.free(b.ptr, 16);",
    ] {
        assert!(!replaces("inout b: B", body), "{body}");
    }
    for body in [
        "let q = b.cap + 0; mem.free(b.ptr, 16); b.ptr = q;",
        "let a: [i64; 1] = [b.cap]; mem.free(b.ptr, 16); b.ptr = a[0];",
        "let q = if b.cap > 0 { mem.alloc(16) } else { 0 }; mem.free(b.ptr, 16); b.ptr = q;",
        "let z = regrow(b); let y = regrow(b);",
    ] {
        assert!(replaces("inout b: B", body), "{body}");
    }
}

#[test]
fn a_droppable_value_rebuilt_from_its_own_pointer_is_not_replaced() {
    let swap = |body: &str| {
        let src =
            format!("{D}fn swap(inout d: D) -> i64 eff {{ mem, raw_mem }} {{ {body} ret 0; }}\n");
        let s = summary(&src, "swap");
        assert_eq!(s.frees_params, BTreeSet::from([0]), "{body}");
        s.replaces_params
    };
    let none = BTreeSet::new();
    assert_eq!(swap("let q = d.p + 0; mem.free(d.p, 16); d.p = q;"), none);
    assert_eq!(swap("d = D { p: d.p };"), none);
    assert_eq!(swap("d = D { p: 0 };"), BTreeSet::from([0]));
}

#[test]
fn replacing_a_local_copy_replaces_the_source_only_when_written_back() {
    assert!(!replaces(
        "inout b: O",
        "let c = b.inner; let z = regrow(c);"
    ));
    assert!(replaces(
        "inout b: O",
        "let c = b.inner; let z = regrow(c); b.inner = c;"
    ));
}

#[test]
fn a_freed_parameter_moved_into_another_is_not_a_replacement() {
    let src = format!(
        "{B}fn mv(inout b: B, inout c: B) -> i64 eff {{ mem, raw_mem }} {{ mem.free(b.ptr, 16); mem.free(c.ptr, 16); b.ptr = c.ptr; c.ptr = mem.alloc(16); ret 0; }}\n"
    );
    assert_eq!(summary(&src, "mv").replaces_params, BTreeSet::from([1]));
}

#[test]
fn moving_bytes_out_of_a_buffer_does_not_carry_its_pointer() {
    for (from, to) in [("b.ptr", "fresh"), ("fresh", "b.ptr")] {
        let body = format!(
            "let fresh = mem.alloc(32); mem.move_bytes({to}, 0, {from}, 0, 16); if b.cap > 0 {{ mem.free(b.ptr, b.cap); }} b.ptr = fresh; b.cap = 32;"
        );
        assert!(replaces("inout b: B", &body), "{body}");
    }
}

const MEM: &str = "struct P { ptr: i64, cap: i64 }\n\
    struct S { buf: i64 }\n\
    drop S(self) eff { mem, raw_mem } { let q = mem.load_i64(self.buf, 0); mem.free(q, 16); mem.free(self.buf, 16); }\n\
    fn put_in(a: i64, p: i64) -> i64 eff { raw_mem } { mem.store_i64(a, 0, p); ret 0; }\n\
    fn get_from(a: i64) -> i64 eff { raw_mem } { ret mem.load_i64(a, 0); }\n\
    fn free_in(a: i64) -> i64 eff { mem, raw_mem } { mem.free(mem.load_i64(a, 0), 16); ret 0; }\n\
    fn wrap(p: i64) -> i64 eff { mem, raw_mem } { let a = mem.alloc(16); mem.store_i64(a, 0, p); ret a; }\n\
    fn swap_in(a: i64, p: i64) -> i64 eff { raw_mem } { let old = mem.load_i64(a, 0); mem.store_i64(a, 0, p); ret old; }\n\
    fn set_ptr(inout b: P, p: i64) -> i64 { b.ptr = p; ret 0; }\n\
    fn work(p: i64) -> i64 eff { mem, raw_mem } { mem.free(p, 16); ret 0; }\n";

fn memory_kill(body: &str) -> Vec<usize> {
    frees(&format!("{MEM}fn kill(p: i64) -> i64 eff {{ mem, raw_mem, sync }} {{ let a = mem.alloc(16); {body} ret 0; }}\n"), "kill")
}

#[test]
fn provenance_survives_memory() {
    for body in [
        "mem.store_i64(a, 0, p); let q = mem.load_i64(a, 0); mem.free(q, 16);",
        "mem.store_u64(a, 0, p as u64); mem.free(mem.load_u64(a, 0) as i64, 16);",
        "mem.put::<P>(a, 0, P { ptr: p, cap: 0 }); let x: P = mem.take::<P>(a, 0); mem.free(x.ptr, 16);",
        "mem.put::<P>(a, 0, P { ptr: p, cap: 0 }); let x: P = mem.copy::<P>(a, 0); mem.free(x.ptr, 16);",
        "let c = mem.alloc(16); mem.store_i64(a, 0, p); mem.move_bytes(c, 0, a, 0, 16); mem.free(mem.load_i64(c, 0), 16);",
        "atomic.store(a, 0, p); mem.free(atomic.load(a, 0), 16);",
        "let o = atomic.cas(a, 0, 0, p); mem.free(mem.load_i64(a, 0), 16);",
        "mem.store_i64(a, 0, p); mem.free(atomic.fetch_add(a, 0, 0), 16);",
        "let s = mem.slice::<i64>(a, 0, 2); slice.set(s, 0, p); mem.free(mem.load_i64(a, 0), 16);",
        "mem.store_i64(a, 0, p); let s = mem.slice::<i64>(a, 0, 2); mem.free(s[0], 16);",
        "let z = set_ptr(mem.place::<P>(a, 0), p); let x: P = mem.take::<P>(a, 0); mem.free(x.ptr, 16);",
        "let c = a + 8; mem.store_i64(c, 0, p); mem.free(mem.load_i64(a, 8), 16);",
        "let c = mem.alloc(16); mem.store_i64(a, 0, p); mem.store_i64(c, 0, a); mem.free(mem.load_i64(mem.load_i64(c, 0), 0), 16);",
        "let h = P { ptr: a, cap: 0 }; mem.store_i64(h.ptr, 0, p); mem.free(mem.load_i64(h.ptr, 0), 16);",
        "mem.store_i64(4096, 0, p); mem.free(mem.load_i64(8192, 0), 16);",
        "mem.unlisted(a, p); mem.free(mem.load_i64(a, 0), 16);",
        "mem.free(mem.unlisted(p), 16);",
    ] {
        assert_eq!(memory_kill(body), [0], "{body}");
    }
}

#[test]
fn provenance_survives_memory_across_calls_and_drops() {
    for body in [
        "let z = put_in(a, p); mem.free(mem.load_i64(a, 0), 16);",
        "mem.store_i64(a, 0, p); mem.free(get_from(a), 16);",
        "mem.store_i64(a, 0, p); let z = free_in(a);",
        "mem.free(mem.load_i64(wrap(p), 0), 16);",
        "mem.store_i64(a, 0, p); let s = S { buf: a };",
        "let z = swap_in(a, p); mem.free(swap_in(a, 0), 16);",
        "let t = thread.spawn(work, p);",
    ] {
        assert_eq!(memory_kill(body), [0], "{body}");
    }
}

#[test]
fn unrelated_memory_is_not_freed() {
    let none: [usize; 0] = [];
    for body in [
        "mem.store_i64(a, 0, p); mem.free(a, 16);",
        "let t = mem.alloc(16); mem.store_i64(a, 0, p); mem.store_i64(a, 8, t); mem.free(mem.load_i64(a, 8), 16);",
        "let t = mem.alloc(16); mem.store_i64(a, 0, p); mem.store_i64(a, 0, t); mem.free(mem.load_i64(a, 0), 16);",
        "let w = wrap(p); let v = wrap(a); mem.free(get_from(v), 16);",
        "mem.free(swap_in(a, p), 16);",
        "mem.free(mem.load_i64(p, 0), 16);",
        "let x = mem.size_of::<P>(); mem.free(a, x);",
    ] {
        assert_eq!(memory_kill(body), none, "{body}");
    }
}

#[test]
fn aliased_arguments_see_the_stores_of_the_callee() {
    let src = format!(
        "{MEM}fn through(x: i64, y: i64, p: i64) -> i64 eff {{ raw_mem }} {{ mem.store_i64(x, 0, p); ret mem.load_i64(y, 0); }}\n\
         fn same(p: i64) -> i64 eff {{ mem, raw_mem }} {{ let a = mem.alloc(16); mem.free(through(a, a, p), 16); ret 0; }}\n\
         fn apart(p: i64) -> i64 eff {{ mem, raw_mem }} {{ let a = mem.alloc(16); let c = mem.alloc(16); mem.free(through(a, c, p), 16); ret 0; }}\n"
    );
    assert_eq!(frees(&src, "same"), [0]);
    let none: [usize; 0] = [];
    assert_eq!(frees(&src, "apart"), none);
}

fn alias_chain(links: usize) -> Vec<usize> {
    let mut body = String::from("let a: [i64; 2] = [0, 0]; let s0 = slice.from_array(a, 0, 2); ");
    for i in 1..=links {
        body.push_str(&format!("let s{i} = s{}; ", i - 1));
    }
    body.push_str(&format!(
        "slice.set(s{links}, 0, p); mem.free(a[0], 16); ret 0;"
    ));
    kill_frees(&body)
}

#[test]
fn a_saturated_alias_closure_reaches_every_candidate() {
    for links in [5, 254, 255, 256, 257, 300] {
        assert_eq!(alias_chain(links), [0], "{links}");
    }
    let mut fan = String::from("let a: [i64; 2] = [0, 0]; let s = slice.from_array(a, 0, 2); ");
    for i in 0..300 {
        fan.push_str(&format!("let t{i} = slice.sub(s, 0, 1); "));
    }
    fan.push_str("slice.set(t299, 0, p); let q = slice.get(t0, 0); mem.free(q, 16); ret 0;");
    assert_eq!(kill_frees(&fan), [0]);
}

fn nested(depth: usize, leaf: &str) -> (String, String) {
    let mut types: String = (0..depth)
        .map(|i| format!("struct N{i} {{ f: N{} }}\n", i + 1))
        .collect();
    types.push_str(&format!("struct N{depth} {{ {leaf} }}\n"));
    (types, vec!["f"; depth].join("."))
}

#[test]
fn paths_deeper_than_the_cap_stay_conservative() {
    let (types, path) = nested(20, "p: i64, q: i64");
    let run = |body: &str| {
        summary(
            &format!(
                "{types}fn go(inout n: N0) -> i64 eff {{ mem, raw_mem }} {{ {body} ret 0; }}\n"
            ),
            "go",
        )
    };
    let kept = run(&format!(
        "let q = n.{path}.p; mem.free(n.{path}.p, 16); n.{path}.p = q;"
    ));
    assert_eq!(kept.frees_params, BTreeSet::from([0]));
    assert!(kept.replaces_params.is_empty());
    let (types, path) = nested(20, "s: Slice<u8>");
    let src = format!("{types}fn poison(inout n: N0) -> i64 {{ n.{path}.s = \"ro\"; ret 0; }}\n");
    assert_eq!(
        summary(&src, "poison").param_ro_writes.get(&0),
        Some(&RoWrite::Whole)
    );
}

#[test]
fn drops_nested_deeper_than_the_type_walk_still_free_memory() {
    for depth in [1, 24, 25, 60] {
        let mut src = String::from(MEM);
        src.extend((0..depth).map(|i| format!("struct N{i} {{ f: N{} }}\n", i + 1)));
        src.push_str(&format!(
            "struct N{depth} {{ s: S }}\nfn sink(own n: N0) -> i64 {{ ret 0; }}\n"
        ));
        assert_eq!(
            summary(&src, "sink").memory.frees,
            BTreeSet::from([0]),
            "{depth}"
        );
    }
}

#[test]
fn duplicate_declarations_terminate_and_join() {
    let start = Instant::now();
    let pair = |a: &str, b: &str| summary(&format!("{B}{a}\n{b}\n"), "dup");
    let eff = "eff { mem, raw_mem }";
    let writes = "fn dup(inout x: i64) { x = x + 1; }";
    let reads = "fn dup() -> i64 { ret 6; }";
    for s in [pair(writes, reads), pair(reads, writes)] {
        assert_eq!(s.mutates_params, BTreeSet::from([0]));
    }
    let by_ref = format!(
        "fn dup(inout b: B) -> i64 {eff} {{ mem.free(b.ptr, 16); b.ptr = mem.alloc(16); ret 0; }}"
    );
    let by_val = format!("fn dup(b: B) -> i64 {eff} {{ mem.free(b.ptr, 16); ret 0; }}");
    for s in [pair(&by_ref, &by_val), pair(&by_val, &by_ref)] {
        assert_eq!(s.frees_params, BTreeSet::from([0]));
        assert!(s.replaces_params.is_empty());
    }
    let calls = "fn dup(a: i64) -> i64 { ret other(a); }";
    let stores = "fn dup(a: i64) -> i64 { io.println(\"x\"); ret dup(a); }";
    let other = "fn other(a: i64) -> i64 eff { mem, raw_mem } { mem.free(a, 16); ret a; }";
    for (x, y) in [(calls, stores), (stores, calls)] {
        let s = summary(&format!("{x}\n{y}\n{other}\n"), "dup");
        assert_eq!(s.frees_params, BTreeSet::from([0]));
        assert_eq!(s.returns_params, BTreeSet::from([0]));
        assert!(s.in_recursive_scc);
        assert!(s
            .transitive_effects
            .is_superset(&BTreeSet::from(["io".to_string(), "mem".to_string()])));
    }
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn self_embedding_values_terminate() {
    let start = Instant::now();
    let src = "struct R { f: R, g: R, h: R, s: Slice<u8> }\n\
         fn knot(inout r: R, p: i64) -> R eff { mem, raw_mem } {\n\
             let i = 0;\n\
             while i < 9 { r.f = r; r.g = r; r.h = r; r.s = \"ro\"; r = r.f; i = i + 1; }\n\
             mem.free(r.g.f.h, 16);\n\
             ret r;\n\
         }\n";
    let s = summary(src, "knot");
    assert_eq!(s.frees_params, BTreeSet::from([0]));
    assert!(s.replaces_params.is_empty());
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn realloc_transfers_contents_and_revokes_the_previous_owner() {
    assert!(regrow("b.ptr = mem.realloc(b.ptr, 16, 32); ret 0;"));
    let s = summary(
        "fn resize(p: i64, stored: i64) -> i64 eff { mem, raw_mem } {
        mem.store_i64(p, 0, stored);
        let q = mem.realloc(p, 8, 32);
        mem.free(mem.load_i64(q, 0), 8);
        ret q;
    }",
        "resize",
    );
    assert_eq!(s.frees_params, BTreeSet::from([0, 1]));
    assert!(s.returns_params.is_empty());
    let inferred = summary(
        "fn resize(p: i64) -> i64 { ret mem.realloc(p, 8, 32); }",
        "resize",
    );
    assert_eq!(
        inferred.direct_effects,
        BTreeSet::from(["mem".into(), "raw_mem".into()])
    );
}

#[test]
fn wait_propagates_divergence_through_spawn_but_wake_does_not() {
    for (body, waits) in [("sync.wait(p, 0, 2)", true), ("sync.wake_one(p, 0)", false)] {
        let src = format!(
            "fn work(p: i64) -> i64 {{ {body}; ret 0; }}
            fn start(p: i64) -> i64 {{ let t = thread.spawn(work, p); ret thread.join(t); }}"
        );
        let start = summary(&src, "start");
        assert_eq!(
            start.direct_effects,
            BTreeSet::from(["thread".into(), "mem".into()])
        );
        for effect in ["thread", "mem", "sync", "raw_mem"] {
            assert!(start.transitive_effects.contains(effect), "{start:?}");
        }
        assert_eq!(start.transitive_effects.contains("diverge"), waits);
        assert!(start.memory.stores.is_empty());
    }
}

#[test]
fn every_memory_intrinsic_has_an_explicit_rule() {
    use crate::memory::{mem_rule, MemRule};
    for name in [
        "mem.size_of",
        "mem.alloc",
        "mem.realloc",
        "mem.free",
        "mem.slice",
        "mem.place",
        "mem.take",
        "mem.copy",
        "mem.put",
        "mem.load_u8",
        "mem.load_i64",
        "mem.load_u64",
        "mem.store_u8",
        "mem.store_i64",
        "mem.store_u64",
        "mem.move_bytes",
        "atomic.load",
        "atomic.store",
        "atomic.cas",
        "atomic.fetch_add",
        "sync.wait",
        "sync.wake_one",
    ] {
        assert!(
            !matches!(mem_rule(name), None | Some(MemRule::Opaque)),
            "{name}"
        );
    }
    assert_eq!(mem_rule("atomic.unlisted"), Some(MemRule::Opaque));
    assert_eq!(mem_rule("slice.get"), None);
}

#[test]
fn each_loop_test_preserves_prefix_effects_and_drop_provenance() {
    let src = format!(
        "{D}fn run(p: i64) eff {{ mem, raw_mem }} {{
        let guard = mk(p);
        while guard.p > 0 {{ break; }}
    }}"
    );
    let mut p = Parser::new(tokenize(&src).unwrap())
        .parse_program_raw()
        .unwrap();
    let f = p.functions.last_mut().unwrap();
    let prefix = f.body.remove(0);
    let word_ast::StmtKind::While { test_prefix, .. } = &mut f.body[0].kind else {
        panic!()
    };
    test_prefix.push(prefix);
    let summaries = compute_summaries(&p);
    let run = summaries.get_for_callee("", "run").unwrap();
    assert!(run.frees_params.contains(&0), "{run:?}");
    assert!(run.transitive_effects.contains("raw_mem"), "{run:?}");
}

#[test]
fn continue_drops_locals_and_carries_values_into_the_next_iteration() {
    let src = format!(
        "{D}fn run(p: i64, q: i64, ignored: i64, b: bool) eff {{ mem, raw_mem }} {{
        let previous = 0;
        while b {{
            let d = mk(q);
            mem.free(previous, 16);
            previous = p;
            continue;
            mem.free(ignored, 16);
        }}
    }}"
    );
    assert_eq!(frees(&src, "run"), [0, 1]);
}

#[test]
fn tuple_unpack_only_frees_owned_fields_that_are_not_returned() {
    let src = format!(
        "{D}
        enum Msg {{ Data(D, i64), Empty }}
        enum Pair {{ Both(D, D) }}
        fn extract(p: i64, q: i64) -> D {{
            let pair = Pair::Both(mk(p), mk(q));
            match pair {{ Pair::Both(a, b) => {{ ret a; }} }}
        }}
        fn separate(p: i64, q: i64) -> D {{
            let (a, b) = (mk(p), mk(q));
            ret a;
        }}
        fn peek(view m: Msg) -> i64 {{
            match m {{ Msg::Data(d, n) => {{ ret n; }} Msg::Empty => {{ ret 0; }} }}
        }}"
    );
    let p = Parser::new(tokenize(&src).unwrap())
        .parse_program_raw()
        .unwrap();
    for p in [&p, &word_mono::elaborate_program(&p).unwrap()] {
        let summaries = compute_summaries(p);
        assert_eq!(
            summaries
                .get_for_callee("", "separate")
                .unwrap()
                .frees_params,
            BTreeSet::from([1])
        );
        let extract = summaries.get_for_callee("", "extract").unwrap();
        assert_eq!(extract.frees_params, BTreeSet::from([1]));
        assert_eq!(extract.returns_params, BTreeSet::from([0]));
        assert!(summaries
            .get_for_callee("", "peek")
            .unwrap()
            .frees_params
            .is_empty());
    }
}

#[test]
fn recursive_result_drops_only_the_selected_payload() {
    let src = format!(
        "{D}
        enum Result<T, E> {{ Ok(T), Err(E) }}
        fn read(p: i64, at: i64) -> Result<D, i64> eff {{ mem, diverge }} {{
            if at < 0 {{ ret Result::Err(at); }}
            if at == 0 {{ ret Result::Ok(mk(p)); }}
            let d = forward(p, at - 1)?;
            if at == 1 {{ ret Result::Err(at); }}
            ret Result::Ok(d);
        }}
        fn forward(p: i64, at: i64) -> Result<D, i64> eff {{ mem, diverge }} {{
            let d = read(p, at)?;
            ret Result::Ok(d);
        }}"
    );
    let raw = Parser::new(tokenize(&src).unwrap())
        .parse_program_raw()
        .unwrap();
    for program in [&raw, &word_mono::elaborate_program(&raw).unwrap()] {
        let summaries = compute_summaries(program);
        for name in ["read", "forward"] {
            let s = summaries.get_for_callee("", name).unwrap();
            assert_eq!(s.frees_params, BTreeSet::from([0]), "{s:?}");
            assert_eq!(s.returns_params, BTreeSet::from([0, 1]), "{s:?}");
        }
    }
}

#[test]
fn empty_variants_do_not_return_the_mutated_containers_contents() {
    let src = format!(
        "{MEM}
        enum Maybe {{ None, Some(S) }}
        fn save(dst: i64, p: i64) -> Maybe eff {{ raw_mem }} {{
            mem.store_i64(dst, 0, p);
            ret Maybe::None;
        }}
        fn insert(dst: i64, p: i64) eff {{ mem, raw_mem }} {{
            let previous = save(dst, p);
        }}"
    );
    assert!(frees(&src, "insert").is_empty());
    let populated = src.replace("ret Maybe::None;", "ret Maybe::Some(S { buf: dst });");
    assert!(frees(&populated, "insert").contains(&1));
}

#[test]
fn direct_and_indirect_stores_have_distinct_destinations() {
    let src = format!(
        "{MEM}
        fn save(dst: i64, p: i64) eff {{ raw_mem }} {{
            mem.store_i64(dst, 0, p);
        }}
        fn check(p: i64) eff {{ mem, raw_mem }} {{
            let outer = mem.alloc(16);
            let inner = mem.alloc(16);
            mem.store_i64(outer, 0, inner);
            save(outer, p);
            let owner = S {{ buf: inner }};
        }}"
    );
    assert!(frees(&src, "check").is_empty());
    let nested = src.replace("mem.store_i64(dst,", "mem.store_i64(mem.load_i64(dst, 0),");
    assert_eq!(frees(&nested, "check"), [0]);
}

#[test]
fn scoped_mutation_sources_follow_projections_and_end_at_the_arm() {
    let src = "enum Slot { Some(i64), None }
        struct Grid { data: [[i64; 1]; 2] }
        fn project(inout x: Grid) -> inout i64 { ret x.data[0][0]; }
        fn change(inout x: i64) { x = 1; }
        fn update(inout a: Slot, inout b: Grid, inout c: Grid, inout d: Grid) {
            match inout a {
                Slot::Some(x) => { let inout y = x; change(y); }
                Slot::None => {}
            }
            if true { let inout y = c; }
            let y = project(b);
            change(y);
            d.data[1][0] = 2;
        }";
    assert_eq!(
        summary(src, "update").mutates_params,
        BTreeSet::from([0, 1, 3])
    );
}

#[test]
fn nested_drop_frees_the_handle_but_not_the_capacity() {
    let src = "
        struct Buf { ptr: i64, cap: i64 }
        drop Buf(self) eff { mem, raw_mem } { mem.free(self.ptr, self.cap); }
        struct Owner { buf: Buf }
        fn make(p: i64, n: i64) -> Owner {
            ret Owner { buf: Buf { ptr: p, cap: n } };
        }
        fn run(p: i64, n: i64) -> i64 eff { mem, raw_mem } {
            let x: Owner = make(p, n);
            ret n;
        }";
    assert_eq!(frees(src, "run"), vec![0]);
}

#[test]
fn resizing_a_returned_buffer_does_not_free_its_size() {
    let src = "
        struct Buf { ptr: i64, cap: i64 }
        struct Boxed { buf: Buf }
        fn sized(n: i64) -> Boxed eff { mem, raw_mem } {
            ret Boxed { buf: Buf { ptr: mem.alloc(n), cap: n } };
        }
        fn grow(inout b: Buf) eff { mem, raw_mem } {
            b.ptr = mem.realloc(b.ptr, b.cap, 32);
        }
        fn run(n: i64) -> Boxed eff { mem, raw_mem } {
            let x = sized(n);
            grow(x.buf);
            ret x;
        }";
    assert!(frees(src, "run").is_empty());
}

#[test]
fn indexing_keeps_the_element_handle_separate_from_index_and_length() {
    let src = "
        fn release(items: [i64; 2], i: i64, len: i64) eff { mem, raw_mem } {
            mem.free(items[i], len);
        }
        fn through(p: i64, i: i64, len: i64) eff { mem, raw_mem } {
            release([p, 0], i, len);
        }";
    assert_eq!(frees(src, "release"), [0]);
    assert_eq!(frees(src, "through"), [0]);
}

#[test]
fn recursive_forwarding_to_an_external_memory_stub_keeps_the_handle() {
    let src = "
        pub fn release(p: i64) eff { mem } {}
        struct Handle { ptr: i64, len: i64 }
        fn wrap(p: i64, n: i64) -> Handle { ret Handle { ptr: p, len: n }; }
        fn visit(p: i64, n: i64) eff { mem, diverge } {
            if n > 0 { visit(p, n - 1); ret; }
            let h = wrap(p, n);
            release(h.ptr);
        }
        fn scalar(p: i64) eff { mem, raw_mem } {
            let q = mem.alloc(8);
            mem.store_i64(q, 0, p);
            release(12);
            mem.free(q, 8);
        }";
    let mut program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    program.functions[0].crate_name = "dep".into();
    let summaries = compute_summaries(&program);
    for name in ["dep::release", "visit"] {
        let s = summaries.get_for_callee("", name).unwrap();
        assert!(s.frees_params.is_empty(), "{name}: {s:?}");
        assert!(s.explicit_frees.is_empty(), "{name}: {s:?}");
        assert_eq!(s.opaque_inputs, BTreeSet::from([0]));
        assert_eq!(s.fallback_frees(), BTreeSet::from([0]));
    }
    for name in ["dep::release", "scalar"] {
        let s = summaries.get_for_callee("", name).unwrap();
        assert!(s.frees_params.is_empty(), "{name}: {s:?}");
        assert!(s.memory.frees.is_empty(), "{name}: {s:?}");
        assert!(s.memory.explicit_frees.is_empty(), "{name}: {s:?}");
    }
    assert!(summaries
        .get_for_callee("", "scalar")
        .unwrap()
        .opaque_inputs
        .is_empty());
}

#[test]
fn struct_moves_only_release_the_remaining_fields() {
    let src = format!(
        "{D}
        struct Pair {{ a: D, b: D }}
        struct W {{ pair: Pair }}
        fn select(w: W) -> D {{ ret w.pair.a; }}
        fn extract(p: i64, q: i64) -> D {{
            let w = W {{ pair: Pair {{ a: mk(p), b: mk(q) }} }};
            ret w.pair.a;
        }}
        fn swap(p: i64, q: i64) -> D {{
            let w = Pair {{ a: mk(p), b: mk(q) }};
            let a = w.a;
            w.a = w.b;
            w.b = a;
            ret w.b;
        }}
        fn temporary(p: i64, q: i64) -> D {{
            ret Pair {{ a: mk(p), b: mk(q) }}.a;
        }}"
    );
    let selected = summary(&src, "select");
    assert!(selected.returns_disjoint_fields(0), "{selected:?}");
    assert_eq!(
        selected.frees_param_fields[&0],
        Some(["pair.b".into()].into())
    );
    for name in ["extract", "swap", "temporary"] {
        let s = summary(&src, name);
        assert_eq!(s.frees_params, BTreeSet::from([1]), "{name}");
        assert_eq!(s.returns_params, BTreeSet::from([0]), "{name}");
    }
}

#[test]
fn a_wildcard_forwards_an_owned_place_but_drops_a_temporary() {
    let src = format!(
        "{D}
         enum Item {{ Full(D), Empty }}
         struct Holder {{ item: Item }}
         fn forward(own e: Item) -> Item {{ match e {{ _ => {{ ret e; }} }} }}
         fn field(own h: Holder) -> Item {{
             match h.item {{ Item::Empty => {{ ret Item::Empty; }} _ => {{ ret h.item; }} }}
         }}
         fn discard(p: i64) eff {{ mem, raw_mem }} {{ match Item::Full(mk(p)) {{ _ => {{}} }} }}"
    );
    for name in ["forward", "field"] {
        let s = summary(&src, name);
        assert_eq!(s.returns_params, BTreeSet::from([0]), "{s:?}");
        assert!(s.frees_params.is_empty(), "{s:?}");
    }
    assert_eq!(frees(&src, "discard"), [0]);
}

#[test]
fn non_freeing_drop_does_not_mark_pointer_field_as_freed() {
    let src = r#"
        struct Logger { log: i64, tag: i64 }
        drop Logger(self) eff { raw_mem } {
            mem.store_i64(self.log, 0, wrapping_add(mem.load_i64(self.log, 0), self.tag));
        }
        fn give(log: i64, k: i64) -> Logger eff { raw_mem } {
            let spare = Logger { log: wrapping_add(log, 0), tag: 1 };
            ret Logger { log: wrapping_add(log, 0), tag: k };
        }
    "#;
    let s = summary(src, "give");
    assert!(s.frees_params.is_empty(), "{s:?}");
    assert!(s.opaque_inputs.is_empty(), "{s:?}");
    assert_eq!(s.derefs_params, BTreeSet::from([0]), "{s:?}");
}
