use crate::{Diagnostic, Verifier};
use word_parse::{lexer::tokenize, parser::Parser};

fn diagnostics(src: &str) -> Vec<Diagnostic> {
    let ast = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let program = word_mono::monomorphize_program(&ast).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

fn proves(src: &str) {
    let errors = diagnostics(src);
    assert!(errors.is_empty(), "{src}\n{errors:#?}");
}

fn fails(src: &str, code: &str) {
    let errors = diagnostics(src);
    assert!(errors.iter().any(|d| d.code == code), "{src}\n{errors:#?}");
}

#[test]
fn transparent_invariants_cover_construction_entry_and_mutation() {
    let decl = "struct Span { low: i64, high: i64 } inv low <= high";
    proves(&format!("{decl} fn f(inout s: Span) {{ assert(s.low <= s.high); s.high = s.low; let t = Span {{ low: 1, high: 1 }}; }}"));
    for body in [
        "fn f() { let s = Span { low: 1, high: 0 }; }",
        "fn f(inout s: Span) { s.high = 0; s.low = 0; }",
        "fn clear(inout n: i64) ens n == 0 { n = 0; } fn f(inout s: Span) { clear(s.high); }",
        "struct Outer { s: Span } fn f(inout x: Outer) { x.s.low = 1; }",
    ] {
        fails(&format!("{decl} {body}"), "E_TYPE_INV");
    }
}

#[test]
fn ghost_predicates_compose_in_contracts_and_invariants() {
    let decl = "ghost fn nonnegative(x: i64) -> bool { ret x >= 0; }
        ghost fn inside(x: i64) -> bool { let lower = nonnegative(x); ret lower && !(x > 9); }
        struct Digit { n: i64 } inv inside(n)";
    proves(&format!("{decl} fn f(x: i64) -> i64 req inside(x) ens inside(ret) {{ let d = Digit {{ n: x }}; assert(nonnegative(d.n)); ret d.n; }}"));
    proves(&format!("{decl} fn f(n: i64) req inside(n) {{ let i = 0; while i < n inv inside(i) dec n - i {{ i = i + 1; }} assert(inside(i)); }}"));
    fails(
        &format!("{decl} fn f() {{ let d = Digit {{ n: 10 }}; }}"),
        "E_TYPE_INV",
    );
    fails(
        &format!("{decl} fn f() {{ assert(inside(10)); }}"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn ghost_predicates_accept_copy_structs() {
    let decl = "struct Rect { low: i64, high: i64 }
        ghost fn ordered(r: Rect) -> bool { ret r.low <= r.high; }";
    proves(&format!(
        "{decl} fn f(r: Rect) req ordered(r) {{ assert(r.low <= r.high); }}"
    ));
    fails(
        &format!("{decl} fn f(r: Rect) req r.low > r.high {{ assert(ordered(r)); }}"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn ghost_integer_and_boolean_calls_respect_congruence() {
    let decl = "ghost fn half(n: i64) -> i64 { ret n / 2; }
        ghost fn even(n: i64) -> bool { ret n % 2 == 0; }";
    proves(&format!("{decl} fn f(x: i64, y: i64) req x == y {{ assert(half(x) == half(y)); assert(even(x) == even(y)); assert(even(half(8))); }}"));
    fails(
        &format!("{decl} fn f() {{ assert(half(8) == half(6)); }}"),
        "E_ASSERT_FAIL",
    );
    fails(
        &format!("{decl} fn f() {{ assert(even(5)); }}"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn ghost_call_results_are_checked_before_becoming_facts() {
    let twice = "ghost fn twice(x: i64) -> i64 { ret x + x; }";
    proves(&format!(
        "{twice} fn f(x:i64) req x >= -100 && x <= 100 {{ ghost let g:i64 = twice(x); assert(g == x + x); }}"
    ));
    fails(
        &format!("{twice} fn f(x:i64) req x == 9223372036854775807 {{ ghost let g:i64 = twice(x); assert(false); }}"),
        "E_ASSERT_FAIL",
    );
    fails(
        "ghost fn bounded(x:i64) -> i64 req x > 0 ens ret == x { ret x; }
         fn f() { ghost let g:i64 = bounded(0); assert(g == 0); }",
        "E_PRECOND_FAIL",
    );
}

#[test]
fn ghost_calls_cannot_bypass_requirements_or_unfold_cycles() {
    for source in [
        "ghost fn constant(n: i64) -> i64 { ret 1; } fn f(x: i64) req constant(1 / (x - x)) == 1 {}",
        "ghost fn positive(n: i64) -> bool req n > 0 { ret true; } fn f() req positive(0) {}",
        "ghost fn id(n: i64) -> i64 req n > 0 { ret n; } fn f() ens id(0) == id(0) {}",
        "ghost fn a(n: i64) -> i64 { ret b(n); } ghost fn b(n: i64) -> i64 { ret a(n); } fn f() ens a(0) == a(0) {}",
        "ghost fn wrong(n: i64) -> i64 ens ret == 0 { ret n; } fn f() { assert(wrong(1) == 0); }",
    ] {
        assert!(!diagnostics(source).is_empty(), "{source}");
    }
}

#[test]
fn ghost_totality_checks_every_binding_and_nested_call() {
    use crate::{state::VerifyState, UnitCx};

    let source = "ghost fn double(x: i64) -> i64 { ret x + x; }
        ghost fn square(x: i64) -> i64 { let y = double(x); ret y * y; }
        ghost fn unused(x: i64) -> i64 { let z = 1 / x; ret x; }
        ghost fn nested(x: i64) -> i64 { ret unused(x); }
        ghost fn narrow(x: i64) -> i64 { let y: u8 = 1; ret x; }
        ghost fn contract(x: i64) -> i64 ens ret == x { ret x; }";
    let ast = Parser::new(tokenize(source).unwrap())
        .parse_program()
        .unwrap();
    let verifier = Verifier::new(&ast);
    let cx = UnitCx::new(&verifier.frozen);
    let st = VerifyState::new();
    for f in &ast.functions {
        let total = matches!(f.name.as_str(), "double" | "square");
        assert_eq!(cx.is_total_ghost(f, &st), total, "{}", f.name);
    }
}

#[test]
fn ghost_nonlinear_definition_preserves_integer_results() {
    let decl = "ghost fn tri(n: i64) -> i64 { let next = n + 1; ret n * next / 2; }";
    proves(&format!("{decl} fn f(x: i64, y: i64) req x == y {{ assert(tri(x) == tri(x)); assert(tri(x) == tri(y)); assert(tri(4) == 10); }}"));
    fails(
        &format!("{decl} fn f() {{ assert(tri(4) == 9); }}"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn pure_arguments_preserve_checked_model_reads() {
    let source = "ghost fn valid(n:i64) -> bool { ret n >= 0; }
        ghost fn tri(n:i64) -> i64 { ret n*(n+1)/2; }
        struct History { n:i64, ghost log:Seq<i64> = seq_empty() }
        inv valid(n)
        fn f() {
            let h=History { n:0 };
            h.n=7;
            ghost h.log=seq_push(h.log, h.n);
            assert(valid(seq_get(h.log,0)));
            assert(tri(seq_get(h.log,0))==28);
        }";
    proves(source);
    fails(&source.replace("==28", "==29"), "E_ASSERT_FAIL");
    for read in ["a[2]", "seq_get(xs,1)"] {
        let src = format!(
            "ghost fn always(n:i64) -> bool {{ ret true; }}
            fn f(a:[i64;2]) {{ ghost let xs:Seq<i64> = seq_empty(); assert(always({read})); }}"
        );
        assert!(!diagnostics(&src).is_empty());
    }
}

#[test]
fn ghost_scalar_invariants_use_the_current_field() {
    proves("struct Switch { n: i64, ghost active: bool = true } inv active == true fn f(view s: Switch) { assert(s.active); }");
    let decl = "struct Counter { limit: i64, ghost count: i64 = 0 } inv count <= limit";
    proves(&format!("{decl} fn f() {{ let c = Counter {{ limit: 2 }}; ghost c.count = 1; assert(c.count == 1); }}"));
    fails(
        &format!("{decl} fn f() {{ let c = Counter {{ limit: 2 }}; ghost c.count = 3; }}"),
        "E_TYPE_INV",
    );
    fails(&format!("{decl} fn f() {{ let c = Counter {{ limit: 2 }}; ghost c.count = 1; assert(c.count == 0); }}"), "E_ASSERT_FAIL");
}

#[test]
fn computed_sequence_projects_the_nested_ghost_path() {
    use word_ast::{ExprKind, Span, Type};
    use word_verify_contracts::{field_path, prepare, Bindings};

    let src = "struct Buffer<T> { size: i64, ghost items: Seq<T> = seq_empty() }
               struct Store<T> { buf: Buffer<T> } model contents: Seq<T> = buf.items
               struct Storage<T> { used: i64 } model len: i64 = used model values: Seq<T> = trusted_model(len)
               struct Wrapper<T> { inner: Storage<T> } model entries: Seq<T> = inner.values";
    let program = Parser::new(tokenize(src).unwrap()).parse_program().unwrap();
    let hir = word_hir::build_hir(&program);
    let index = prepare(&hir, &program).unwrap();
    let cx = index.bind(&hir);
    let ty = |name: &str| Type::Generic {
        name: name.into(),
        args: vec![Type::I64],
    };
    let vars = Bindings::from([("s".into(), ty("Store"))]);
    for path in ["s.contents", "s.buf.items"] {
        let (result, expanded) = cx
            .resolve_model_path("", &vars, None, path, Span::new(1, 1))
            .unwrap();
        assert_eq!(result, ty("Seq"));
        assert_eq!(field_path(&expanded).as_deref(), Some("s.buf.items"));
    }
    let (_, expanded) = cx
        .resolve_model_path(
            "",
            &vars,
            Some(&ty("Wrapper")),
            "ret.entries",
            Span::new(1, 1),
        )
        .unwrap();
    let ExprKind::Call { callee, args, .. } = expanded.kind else {
        panic!()
    };
    assert_eq!(callee, "trusted_model");
    assert_eq!(args.len(), 1);
    assert_eq!(field_path(&args[0]).as_deref(), Some("ret.inner.used"));
}

#[test]
fn sequence_invariants_follow_current_fields() {
    let decl = "struct Ledger { count: i64, ghost log: Seq<i64> = seq_empty() }
        inv count >= 0 && seq_len(log) <= count";
    proves(&format!(
        "{decl} fn f(value: i64) {{
        let l = Ledger {{ count: 0 }};
        l.count = l.count + 1;
        ghost l.log = seq_push(l.log, value);
        assert(seq_len(l.log) == 1);
    }}"
    ));
    proves(&format!("{decl} fn f(view l: Ledger, count: bool, log: i64) {{ assert(seq_len(l.log) <= l.count); }}"));
    for body in [
        "let l = Ledger { count: 0 }; ghost l.log = seq_push(l.log, 4);",
        "let l = Ledger { count: 1 }; ghost l.log = seq_push(l.log, 4); l.count = 0;",
    ] {
        fails(&format!("{decl} fn f() {{ {body} }}"), "E_TYPE_INV");
    }
    let nonempty = decl.replace("seq_empty()", "seq_push(seq_empty(), 3)");
    fails(
        &format!("{nonempty} fn f() {{ let l = Ledger {{ count: 0 }}; }}"),
        "E_TYPE_INV",
    );
}

#[test]
fn embedded_array_invariants_bind_cells_and_length() {
    let decl = "opaque struct Rows { floor: i64, data: [i64; 3] }
        inv forall i in 0..data.len => floor <= data[i]";
    proves(&format!(
        "{decl} fn f(view r: Rows) {{ assert(r.floor <= r.data[1]); }}"
    ));
    let init = "let r = Rows { floor: 1, data: [1,2,3] };";
    proves(&format!(
        "{decl} fn f() {{ {init} r.data = [4,4,4]; r.floor = 4; }}"
    ));
    for body in ["r.floor = 2;", "r.data = [3,0,3];"] {
        fails(&format!("{decl} fn f() {{ {init} {body} }}"), "E_TYPE_INV");
    }
    fails(
        &format!("{decl} fn f() {{ {} }}", init.replace("[1,2,3]", "[1,2,0]")),
        "E_TYPE_INV",
    );
}

#[test]
fn map_invariants_check_membership_and_size() {
    let decl = "struct Table { key: i64, ghost entries: Map<i64,i64> = map_empty() }
        inv map_len_spec(entries) == 0 || (map_has(entries, key) && map_get(entries, key) >= 0)";
    let init = "let t = Table { key: 7 }; ghost t.entries = map_put(t.entries, 7, 2);";
    proves(&format!(
        "{decl} fn f() {{ {init} assert(map_get(t.entries, t.key) == 2); }}"
    ));
    fails(
        &format!("{decl} fn f() {{ {init} t.key = 8; }}"),
        "E_TYPE_INV",
    );
    fails(
        &format!("{decl} fn f() {{ {init} ghost t.entries = map_put(t.entries, 7, -1); }}"),
        "E_TYPE_INV",
    );
}

#[test]
fn indexed_writes_recheck_all_containing_structs() {
    let decl = "struct Inner { data: [i64; 2] } inv data[0] >= 0
        struct Outer { row: Inner, cap: i64 } inv row.data[1] <= cap";
    let init = "let x = Outer { row: Inner { data: [1,1] }, cap: 3 };";
    proves(&format!("{decl} fn f() {{ {init} x.row.data[0] = 2; x.row.data[1] = 3; assert(x.row.data[1] == 3); }}"));
    for write in ["x.row.data[0] = -1;", "x.row.data[1] = 4;"] {
        fails(&format!("{decl} fn f() {{ {init} {write} }}"), "E_TYPE_INV");
    }
    fails(
        &format!("{decl} fn f() {{ {init} x.row.data[1] = 2; assert(x.row.data[1] == 1); }}"),
        "E_ASSERT_FAIL",
    );
}

#[test]
fn masked_and_guarded_invariant_reads_require_bounds() {
    let decl = "struct Ring { data: [i64; 4], head: i64 } inv data[head & 3] >= 0";
    proves(&format!(
        "{decl} fn f(view r: Ring) {{ assert(r.data[r.head & 3] >= 0); }}"
    ));
    fails(
        &format!("{decl} fn f(inout r: Ring) {{ r.data = [-1;4]; }}"),
        "E_TYPE_INV",
    );
    for inv in [
        "data[head] >= 0",
        "data[4] == 0",
        "forall i in 0..=data.len => data[i] >= 0",
    ] {
        fails(
            &format!("struct Ring {{ data: [i64;4], head: i64 }} inv {inv} fn f() {{}}"),
            "E_CONTRACT_UNDECIDABLE",
        );
    }
}

#[test]
fn quantified_sequence_reads_use_the_current_version() {
    let decl = "ghost fn valid(x: i64) -> bool { ret x >= 0; }
        struct History { tag: i64, ghost log: Seq<i64> = seq_empty() }
        inv forall i in 0..seq_len(log) => valid(seq_get(log, i))";
    let init = "let h = History { tag: 3 }; ghost h.log = seq_push(h.log, 1);";
    proves(&format!(
        "{decl} fn f() {{ {init} assert(seq_get(h.log, 0) == 1); }}"
    ));
    fails(
        &format!("{decl} fn f() {{ {init} ghost h.log = seq_set(h.log, 0, -1); }}"),
        "E_TYPE_INV",
    );
}

#[test]
fn views_do_not_grant_writes_into_invariant_bearing_arrays() {
    let start = "struct B { data: [i64;2] } inv data[0] >= 0
        fn f() eff {mem} { let x = B { data:[1,1] }; let p = slice.from_array(x.data, 0, 2);";
    proves(&format!("{start} let y = p[0]; }}"));
    fails(&format!("{start} p[0] = -1; }}"), "E_VIEW_MUTATE");
    fails(
        &format!("{start} let t = slice.sub(p, 0, 1); t[0] = -1; }}"),
        "E_VIEW_MUTATE",
    );
    proves("struct B { data: [i64;2] } fn f() eff {mem} { let x=B{data:[1,1]}; let p=slice.from_array(x.data,0,2); p[0]=-1; }");
}

#[test]
fn indexed_call_writeback_reestablishes_enclosing_invariants() {
    let decl = "struct B { data: [i64;2] } inv data[0] >= 0
        fn change(inout item:i64, value:i64) ens item == value {item=value;}
        fn f() { let x = B { data:[1,1] };";
    proves(&format!(
        "{decl} change(x.data[0], 3); assert(x.data[0] == 3); }}"
    ));
    proves(&format!(
        "{decl} change(x.data[1], -1); assert(x.data[0] == 1); }}"
    ));
    fails(&format!("{decl} change(x.data[0], -1); }}"), "E_TYPE_INV");
    fails(
        &format!("{decl} change(x.data[0], 3); assert(x.data[0] == 1); }}"),
        "E_ASSERT_FAIL",
    );
    fails(
        "struct B { data: [i64;2] } inv data[0] >= 0
        fn change(inout item:[i64;2]) {item[0]=-1;}
        fn f() {let x=B{data:[1,1]}; change(x.data);}",
        "E_TYPE_INV",
    );
}

#[test]
fn masks_and_remainders_agree_only_on_nonnegative_inputs() {
    for mask in [1, 3, 15, 31, 255, 1023] {
        let rem = mask + 1;
        proves(&format!(
            "fn f(x:i64) req x >= 0 {{assert((x & {mask}) == (x % {rem}));}}"
        ));
        proves(&format!(
            "fn f(x:i64) req x >= 0 {{assert((x % {rem}) == (x & {mask}));}}"
        ));
        fails(
            &format!("fn f(x:i64) req x == -1 {{assert((x & {mask}) == (x % {rem}));}}"),
            "E_ASSERT_FAIL",
        );
    }
    fails(
        "fn f(x:i64) req x >= 0 {assert((x & 15) == (x % 8));}",
        "E_ASSERT_FAIL",
    );
    fails(
        "fn f(x:i64) req x >= 0 {assert((x & 12) == (x % 13));}",
        "E_ASSERT_FAIL",
    );
}

#[test]
fn array_and_ghost_history_invariants_share_versions() {
    let start="struct Log { data:[i64;2], ghost values:Seq<i64> = seq_empty() }
        inv seq_len(values)<=data.len && (forall i in 0..seq_len(values) => seq_get(values,i)==data[i])
        fn f() {let x=Log{data:[1,2]}; ghost x.values=seq_push(x.values,1);";
    proves(&format!("{start} x.data[1]=3; }}"));
    fails(&format!("{start} x.data[0]=2; }}"), "E_TYPE_INV");
}
