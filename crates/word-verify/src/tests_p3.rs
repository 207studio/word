use super::*;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens).parse_program().expect("parse")
}

fn diags_for(src: &str, target: &str) -> Vec<Diagnostic> {
    let dir = std::env::temp_dir().join(format!("word_verify_p3_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let program = parse(src);
    Verifier::new_for_target(&program, target)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn summary(d: &[Diagnostic]) -> Vec<(&'static str, String)> {
    d.iter().map(|x| (x.code, x.message.clone())).collect()
}

fn ok(src: &str) {
    let d = diags_for(src, "linux-x64");
    assert!(
        d.is_empty(),
        "expected a proof for:\n{}\ngot {:?}",
        src,
        summary(&d)
    );
}

fn rejects(src: &str, code: &str) {
    let d = diags_for(src, "linux-x64");
    assert!(
        d.iter().any(|x| x.code == code),
        "expected {} for:\n{}\ngot {:?}",
        code,
        src,
        summary(&d)
    );
}

const ALLOC: &str = "let p = mem.alloc(64); let s = slice.from_buf(p, 0, 64);";

#[test]
fn realloc_checks_capabilities_sizes_and_targets() {
    let body = "let p = mem.alloc(32); let q = mem.realloc(p, 32, 16); mem.store_i64(q, 8, 4); mem.free(q, 16)";
    let program = format!("fn f() eff {{ mem, raw_mem }} {{ {body} }}");
    ok(&program);
    rejects(
        &format!("fn f() eff {{ mem }} {{ {body} }}"),
        "E_EFFECT_DENIED",
    );
    rejects(
        &program.replace("32, 16", "31, 16"),
        "E_MEM_BOUNDS_UNPROVEN",
    );
    rejects(&program.replace("32, 16", "32, 0"), "E_MEM_BOUNDS_UNPROVEN");
    rejects(&program.replace("q, 8,", "q, 9,"), "E_MEM_BOUNDS_UNPROVEN");
    rejects(&program.replace("32, 16", "32"), "E_ARITY_MISMATCH");
    for args in ["n, 32, 16", "p, n, 16", "p, 32, n"] {
        let src = format!("fn f(n: u8) eff {{ mem, raw_mem }} {{ let p = mem.alloc(32); let q = mem.realloc({args}); }}");
        rejects(&src, "E_TYPE_MISMATCH");
    }
    assert!(diags_for(&program, "baremetal-x64")
        .iter()
        .any(|d| d.code == "E_TARGET_UNSUPPORTED"));
}

#[test]
fn realloc_consumes_the_old_allocation_and_its_borrows() {
    for tail in [
        "mem.free(p, 64)",
        "mem.free(alias, 64)",
        "let bad = mem.realloc(p, 64, 24)",
        "let bad = mem.load_i64(p, 0)",
        "let bad = slice.load_u8(s, 0)",
    ] {
        rejects(&format!("fn f() eff {{ mem, raw_mem }} {{ {ALLOC} let alias = p; let q = mem.realloc(p, 64, 16); {tail} }}"), "E_USE_AFTER_FREE");
    }
    ok(&format!(
        "fn f() eff {{ mem, raw_mem }} {{ {ALLOC} p = mem.realloc(p, 64, 8); mem.free(p, 8) }}"
    ));
    rejects(&format!("fn f() eff {{ mem, raw_mem }} {{ {ALLOC} p = mem.realloc(p, 64, 8); let bad = slice.load_u8(s, 0) }}"), "E_USE_AFTER_FREE");
}

#[test]
fn realloc_loop_retains_the_new_owner_and_kills_previous_aliases() {
    let source = "fn f() eff { mem, raw_mem } {
        let p = mem.alloc(8); let q = mem.alloc(8);
        let s = slice.from_buf(p, 0, 8); let before = p;
        mem.store_i64(p, 0, q);
        let i = 0;
        while i < 3 inv i >= 0 && i <= 3 dec 3 - i {
            p = mem.realloc(p, 8, 8);
            i = i + 1;
        }
        let r = mem.load_i64(p, 0);
        mem.free(r, 8);
        mem.free(p, 8);
    }";
    ok(source);
    for extra in [
        "mem.free(before, 8)",
        "mem.free(q, 8)",
        "let x = slice.load_u8(s, 0)",
    ] {
        rejects(&source.replace("mem.free(p, 8)", extra), "E_USE_AFTER_FREE");
    }
    rejects(
        &source.replace("p = mem.realloc", "let other = mem.realloc"),
        "E_USE_AFTER_FREE",
    );
}

#[test]
fn realloc_preserves_pointer_provenance_and_consumption_across_calls() {
    let grow = "fn grow(p: i64) -> i64 eff { mem, raw_mem } { ret mem.realloc(p, 8, 32) }";
    rejects(&format!("{grow} fn f() eff {{ mem, raw_mem }} {{ let p = mem.alloc(8); let q = grow(p); mem.free(p, 8) }}"), "E_USE_AFTER_FREE");
    rejects(
        "fn f() eff { mem, raw_mem } {
        let p = mem.alloc(8); let q = mem.alloc(8);
        mem.store_i64(p, 0, q);
        let r = mem.realloc(p, 8, 16);
        let s = mem.load_i64(r, 0);
        mem.free(q, 8); mem.free(s, 8);
    }",
        "E_USE_AFTER_FREE",
    );
}

fn h1(decls: &str, ret: &str, body: &str) {
    let src = format!("{decls} fn f(c: bool) {ret} eff {{ mem }} {{ {ALLOC} {body} }}");
    rejects(&src, "E_USE_AFTER_FREE");
}

#[test]
fn h1_freed_slices_cannot_escape_by_any_route() {
    let holder = "struct H { d: Slice<u8> }";
    let wrap = "enum O { S(Slice<u8>), N }";
    let id = "fn id(x: Slice<u8>) -> Slice<u8> { ret x }";
    let view = "fn use_it(view x: Slice<u8>) -> i64 { ret 0 }";
    let ty = "-> Slice<u8>";
    h1("", ty, "mem.free(p, 64); ret s");
    h1(holder, "-> H", "mem.free(p, 64); ret H { d: s }");
    h1(holder, ty, "let h = H { d: s }; mem.free(p, 64); ret h.d");
    h1(wrap, "-> O", "mem.free(p, 64); ret O::S(s)");
    h1(wrap, "-> i64", "let e = O::S(s); mem.free(p, 64); match e { O::S(x) => { ret slice.load_u8(x, 0) }, O::N => {} } ret 0");
    h1(view, "-> i64", "mem.free(p, 64); ret use_it(s)");
    h1(
        id,
        "-> u8",
        "let t = id(s); mem.free(p, 64); ret slice.load_u8(t, 0)",
    );
    h1(id, ty, "mem.free(p, 64); ret id(s)");
    h1(
        "",
        "-> u8",
        "if c { mem.free(p, 64) } ret slice.load_u8(s, 0)",
    );
    h1("", "", "while c inv 0 <= 0 dec 1 { let x = slice.load_u8(s, 0); mem.free(p, 64); break }  let y = slice.load_u8(s, 1)");
    h1(
        "",
        "-> u8",
        "mem.free(p, 64); p = mem.alloc(64); ret slice.load_u8(s, 0)",
    );
    h1(
        "",
        "-> u8",
        "let t = slice.sub(s, 0, 8); mem.free(p, 64); ret slice.load_u8(t, 0)",
    );
    h1(
        "",
        "-> u8",
        "let t = s; mem.free(p, 64); ret slice.load_u8(t, 0)",
    );
    h1(
        "",
        ty,
        "let t = match c { true => s, false => s }; mem.free(p, 64); ret t",
    );
    h1(holder, "-> u8", "let h = H { d: slice.from_str(\"a\") }; h.d = s; mem.free(p, 64); ret slice.load_u8(h.d, 0)");
}

#[test]
fn h1_borrows_stored_into_parameters_are_checked_on_return() {
    rejects(
        "struct H { d: Slice<u8> } fn f(h: H) eff { mem } { let p = mem.alloc(8); h.d = slice.from_buf(p, 0, 8); mem.free(p, 8) }",
        "E_USE_AFTER_FREE",
    );
    rejects(
        "struct H { d: Slice<u8> } fn put(h: H, x: Slice<u8>) { h.d = x } fn f(h: H) eff { mem } { let p = mem.alloc(8); put(h, slice.from_buf(p, 0, 8)); mem.free(p, 8) }",
        "E_USE_AFTER_FREE",
    );
}

#[test]
fn h1_use_before_free_and_copied_scalars_stay_legal() {
    ok("fn f() -> u8 eff { mem } { let p = mem.alloc(64); let s = slice.from_buf(p, 0, 64); let x = slice.load_u8(s, 0); mem.free(p, 64); ret x }");
    ok("fn f() eff { mem } { let p = mem.alloc(8); let s = slice.from_buf(p, 0, 8); let x = slice.load_u8(s, 0); mem.free(p, 8); p = mem.alloc(8); let t = slice.from_buf(p, 0, 8); let y = slice.load_u8(t, 0); mem.free(p, 8) }");
    ok("fn f(n: i64) req n >= 0 eff { mem } { let i = 0; while i < n inv i >= 0 && i <= n dec n - i { let p = mem.alloc(8); let s = slice.from_buf(p, 0, 8); let x = slice.load_u8(s, 0); mem.free(p, 8); i = i + 1 } }");
}

#[test]
fn h2_only_an_owned_buffer_with_its_capacity_is_freed_without_raw_mem() {
    let denied = [
        "fn f() eff { mem } { let p = mem.alloc(64); let q = p; mem.free(q, 64) }",
        "fn f() -> u8 eff { mem } { let p = mem.alloc(64); let s = slice.from_buf(p, 0, 64); let q = p; mem.free(q, 64); ret slice.load_u8(s, 0) }",
        "fn f() eff { mem } { mem.free(4096, 64) }",
        "fn f(p: i64) eff { mem } { mem.free(p, 64) }",
        "struct H { p: i64 } fn f(h: H) eff { mem } { mem.free(h.p, 64) }",
        "fn f() eff { mem } { let p = mem.alloc(64); mem.free(p, 32) }",
        "fn f(n: i64) req n > 0 && n < 100 eff { mem } { let p = mem.alloc(n); mem.free(p, 64) }",
        "fn f() eff { mem } { let p = mem.alloc(64); p = 4096; mem.free(p, 64) }",
        "fn f(p: i64, c: bool) eff { mem } { if c { let p = mem.alloc(8) } mem.free(p, 8) }",
        "fn f(c: bool) eff { mem } { let p = mem.alloc(8); let q = mem.alloc(8); if c { p = q } mem.free(p, 8) }",
        "fn set(inout x: i64) { x = 4096 } fn f() eff { mem } { let p = mem.alloc(8); set(p); mem.free(p, 8) }",
        "fn f(p: i64) eff { mem } { if true { let p = mem.alloc(8) } let s = slice.from_buf(p, 0, 8) }",
    ];
    for src in denied {
        let d = diags_for(src, "linux-x64");
        assert!(!d.is_empty(), "accepted: {src}");
    }
    for src in &denied[..8] {
        rejects(src, "E_EFFECT_DENIED");
    }
    ok("fn f(n: i64) req n > 0 && n < 100 eff { mem } { let p = mem.alloc(n); mem.free(p, n) }");
    ok("fn f(p: i64) eff { mem, raw_mem } { mem.free(p, 64) }");
    rejects(
        "fn f() -> u8 eff { mem, raw_mem } { let p = mem.alloc(64); let s = slice.from_buf(p, 0, 64); let q = p; mem.free(q, 64); ret slice.load_u8(s, 0) }",
        "E_USE_AFTER_FREE",
    );
}

#[test]
fn h3_syscall6_needs_raw_mem() {
    let body = "{ ret os.syscall6(39, 0, 0, 0, 0, 0, 0) }";
    rejects(
        &format!("fn f() -> i64 eff {{ os }} {body}"),
        "E_EFFECT_DENIED",
    );
    ok(&format!("fn f() -> i64 eff {{ os, raw_mem }} {body}"));
}

#[test]
fn raw_memory_intrinsics_are_typed_and_gated() {
    let fx = "eff { mem, raw_mem }";
    ok(&format!("struct P {{ a: i64, b: u8 }} fn f(p: i64) {fx} {{ mem.put::<P>(p, 0, P {{ a: 1, b: 2 }}); let x = mem.copy::<P>(p, 0); let y: u8 = x.b; let z = mem.take::<i64>(p, 16); mem.move_bytes(p, 0, p, 8, 8) }}"));
    ok(&format!("fn f(p: i64) -> u8 req p > 0 {fx} {{ let s = mem.slice::<u8>(p, 0, 4); ret slice.load_u8(s, 3) }}"));
    rejects(&format!("fn f(p: i64) -> u8 {fx} {{ let s = mem.slice::<u8>(p, 0, 4); ret slice.load_u8(s, 4) }}"), "E_SLICE_BOUNDS");
    rejects(
        "fn f(p: i64) eff { mem } { let x = mem.take::<i64>(p, 0) }",
        "E_EFFECT_DENIED",
    );
    rejects(
        &format!("fn f(p: i64, o: i64) {fx} {{ let x = mem.take::<i64>(p, o) }}"),
        "E_MEM_BOUNDS_UNPROVEN",
    );
    rejects(
        &format!("fn f(p: i64) {fx} {{ let s = mem.slice::<u8>(p, 0, 0 - 1) }}"),
        "E_MEM_BOUNDS_UNPROVEN",
    );
    rejects(
        &format!("fn f(p: i64) {fx} {{ let s = mem.slice::<u8>(p, 0, 268435457) }}"),
        "E_MEM_BOUNDS_UNPROVEN",
    );
    rejects(
        &format!("fn f(p: i64, x: Slice<u8>) {fx} {{ mem.put::<Slice<u8>>(p, 0, x) }}"),
        "E_STACK_ESCAPE",
    );
    rejects(
        &format!("struct H {{ s: Slice<u8> }} fn f(p: i64) {fx} {{ let h = mem.take::<H>(p, 0) }}"),
        "E_STACK_ESCAPE",
    );
    rejects(&format!("resource Fd [Open] struct G {{ h: Fd@Open }} fn f(p: i64) {fx} {{ let h = mem.take::<G>(p, 0) }}"), "E_RESOURCE_LEAK");
    ok(&format!("resource Fd [Open] struct G {{ h: Fd@Open }} drop G(self) {{ let h: Fd@Open = self.h; consume h }} fn f(p: i64) {fx} {{ let g = mem.take::<G>(p, 0) }}"));
    rejects(&format!("struct B {{ n: i64 }} drop B(self) {{}} fn f(p: i64) {fx} {{ let x = mem.copy::<B>(p, 0) }}"), "E_COPY_MOVE_ONLY");
    ok(&format!("struct B {{ n: i64 }} drop B(self) {{}} fn f(p: i64) {fx} {{ let b = B {{ n: 1 }}; mem.put::<B>(p, 0, b) }}"));
    rejects(&format!("struct B {{ n: i64 }} drop B(self) {{}} fn f(p: i64) {fx} {{ let b = B {{ n: 1 }}; mem.put::<B>(p, 0, b); let c = b }}"), "E_USE_AFTER_MOVE");
    rejects(
        &format!("fn f(p: i64) {fx} {{ mem.put::<i64>(p, 0, 1.5) }}"),
        "E_TYPE_MISMATCH",
    );
    rejects(
        &format!("fn f(p: i64) {fx} {{ let x = mem.take(p, 0) }}"),
        "E_ARITY_MISMATCH",
    );
    rejects(
        &format!("fn f(p: i64) {fx} {{ let x = mem.place::<i64>(p, 0) }}"),
        "E_STACK_ESCAPE",
    );
    rejects(&format!("fn f() {fx} {{ mem.bogus() }}"), "E_UNKNOWN_FN");
    ok("fn f() -> i64 ens ret == 8 { ret mem.size_of::<i64>() }");
    ok("fn f() -> i64 ens ret == 1 { ret mem.size_of::<u8>() }");
    ok("struct P { a: i64, b: i64 } fn f(n: i64) -> i64 req n >= 0 && n < 1000 ens ret == n * 16 { ret n * mem.size_of::<P>() }");
    ok("fn f() -> i64 eff { mem } { let p = mem.alloc(8); let r: i64 = p; mem.free(p, 8); ret r }");
    ok("fn f() ens 1 == 1 eff { mem } { let p = mem.alloc(8); if p <= 0 { let z = 1 / 0 } mem.free(p, 8) }");
}

#[test]
fn atomics_need_sync_and_raw_mem() {
    let body = "{ atomic.store(p, 0, 1); let a = atomic.load(p, 0); let b = atomic.cas(p, 0, 1, 2); let c = atomic.fetch_add(p, 8, 1) }";
    ok(&format!("fn f(p: i64) eff {{ sync, raw_mem }} {body}"));
    rejects(
        &format!("fn f(p: i64) eff {{ raw_mem }} {body}"),
        "E_EFFECT_DENIED",
    );
    rejects(
        &format!("fn f(p: i64) eff {{ sync }} {body}"),
        "E_EFFECT_DENIED",
    );
    rejects(
        "fn f(p: i64, o: i64) eff { sync, raw_mem } { let a = atomic.load(p, o) }",
        "E_MEM_BOUNDS_UNPROVEN",
    );
}

#[test]
fn os_environment_and_exit() {
    ok("fn f() -> i64 eff { os } { let v = os.env(\"HOME\"); ret slice.len(v) }");
    ok("fn f() -> i64 ens ret >= -1 eff { os } { ret os.env_len(\"HOME\") }");
    rejects(
        "fn f() eff { os } { let v = os.env(\"\") }",
        "E_SLICE_BOUNDS",
    );
    rejects(
        "fn f(k: Slice<u8>) eff { os } { let n = os.env_len(k) }",
        "E_SLICE_BOUNDS",
    );
    ok("fn f(k: Slice<u8>) req k.len > 0 && k.len < 256 eff { os } { let n = os.env_len(k) }");
    rejects(
        "fn f() eff { os, mem } { let v = os.env(\"A\"); slice.store_u8(v, 0, 1) }",
        "E_VIEW_MUTATE",
    );
    rejects("fn g() -> Slice<u8> eff { os } { ret os.env(\"A\") } fn f() eff { os, mem } { let v = g(); if v.len > 0 { slice.store_u8(v, 0, 1) } }", "E_VIEW_MUTATE");
    rejects("fn f() { os.exit(1) }", "E_EFFECT_DENIED");
}

#[test]
fn trap_and_exit_end_the_path() {
    ok("fn f() -> i64 { rt.trap() }");
    ok("fn f() -> i64 eff { os } { os.exit(3) }");
    ok("fn f(x: i64) -> i64 ens ret > 0 { if x <= 0 { rt.trap() } ret x }");
    ok("fn f(x: i64) -> i64 eff { os } ens ret == 1 { if x != 1 { os.exit(1) } ret x }");
    ok("enum O { S(i64), N } fn f(o: O) -> i64 { let v = match o { O::S(x) => x, O::N => { rt.trap() } }; ret v }");
    ok("enum O { S(i64), N } fn f(o: O) -> i64 ens ret == 1 { match o { O::S(x) => { rt.trap() }, O::N => {} } ret 1 }");
    ok("struct B { n: i64 } drop B(self) {} fn take(own b: B) {} fn f(c: bool) { let b = B { n: 1 }; if c { rt.trap() } take(b) }");
    ok("resource Fd [Open] fn close(own h: Fd@Open) { consume h } fn f(own h: Fd@Open, c: bool) { if c { rt.trap() } close(h) }");
    ok("fn f(c: bool) eff { mem } { let p = mem.alloc(8); if c { mem.free(p, 8); rt.trap() } let s = slice.from_buf(p, 0, 8); mem.free(p, 8) }");
    rejects(
        "fn f(c: bool) -> i64 ens ret > 0 { if c { rt.trap() } ret 0 }",
        "E_POSTCOND_FAIL",
    );
    rejects("fn f(n: i64) req n >= 0 { let i = 0; while i < n inv i >= 0 dec n - i { rt.trap() } let z = 1 / (i - i) }", "E_DIV_BY_ZERO");
    rejects("fn f(n: i64) { let i = 0; while i < n inv i >= 0 && i <= n dec n - i { if i > 5 { rt.trap() } i = i + 1 } let z = 1 / 0 }", "E_DIV_BY_ZERO");
    rejects(
        "fn g() -> i64 { rt.trap() } fn f() -> i64 { let a = g(); ret 1 / 0 }",
        "E_DIV_BY_ZERO",
    );
    rejects(
        "fn f(c: bool) -> i64 { if c { rt.trap() } }",
        "E_MISSING_RETURN",
    );
}

#[test]
fn old_refers_to_the_entry_value() {
    ok("fn inc(inout x: i64) req x < 100 ens x == old(x) + 1 { x = x + 1 } fn f() -> i64 ens ret == 6 { let a = 5; inc(a); ret a }");
    ok("struct C { n: i64 } fn bump(inout c: C) req c.n >= 0 && c.n < 10 ens c.n == old(c.n) + 1 { c.n = c.n + 1 } fn f() -> i64 ens ret == 2 { let c = C { n: 0 }; bump(c); bump(c); ret c.n }");
    ok("fn f(x: i64) -> i64 req x < 10 ens ret == old(x) + 1 { x = x + 1; ret x }");
    rejects(
        "fn inc(inout x: i64) req x < 100 ens x == old(x) + 2 { x = x + 1 }",
        "E_POSTCOND_FAIL",
    );
    rejects("fn inc(inout x: i64) req x < 100 ens x == old(x) + 1 { x = x + 1 } fn f() -> i64 ens ret == 5 { let a = 5; inc(a); ret a }", "E_POSTCOND_FAIL");
    rejects("fn f(x: i64) req old(x) > 0 {}", "E_OLD_POSITION");
    rejects("fn f(x: i64) { let y = old(x) }", "E_OLD_POSITION");
    rejects("fn f(x: i64) ens old(x + 1) > 0 {}", "E_OLD_POSITION");
    rejects("fn f(x: i64) ens old(old(x)) > 0 {}", "E_OLD_POSITION");
    ok("fn old(x: i64) -> i64 { ret x } fn f() -> i64 { ret old(1) }");
}

#[test]
fn target_table() {
    let cases: [(&str, &str, &[&str]); 13] = [
        ("io", "io.println(\"x\")", &["wasm32", "baremetal-x64"]),
        (
            "clock",
            "let t = clock.now_ns()",
            &["wasm32", "baremetal-x64"],
        ),
        (
            "mem",
            "let p = mem.alloc(8); mem.free(p, 8)",
            &["baremetal-x64"],
        ),
        ("mem, raw_mem", "let x = mem.take::<i64>(64, 0)", &[]),
        ("sync, raw_mem", "let x = atomic.load(64, 0)", &[]),
        ("fs", "let r = fs.close(1)", &["wasm32", "baremetal-x64"]),
        ("os", "let n = os.argc()", &["wasm32", "baremetal-x64"]),
        ("os", "let s = os.argv(0)", &["wasm32", "baremetal-x64"]),
        (
            "os",
            "let b: [u8; 4] = [0; 4]; let n = os.cwd(slice.from_array(b, 0, 4))",
            &["wasm32", "baremetal-x64"],
        ),
        (
            "os",
            "let n = os.env_len(\"A\")",
            &["wasm32", "baremetal-x64"],
        ),
        ("os", "os.exit(0)", &["wasm32", "baremetal-x64"]),
        (
            "os",
            "let n = os.exec_sh(\"a\")",
            &["ios-arm64", "windows-x64", "wasm32", "baremetal-x64"],
        ),
        (
            "os, raw_mem",
            "let n = os.syscall6(1, 0, 0, 0, 0, 0, 0)",
            &[
                "macos-arm64",
                "ios-arm64",
                "windows-x64",
                "wasm32",
                "baremetal-x64",
            ],
        ),
    ];
    let targets = [
        "linux-x64",
        "linux-arm64",
        "android-arm64",
        "macos-arm64",
        "ios-arm64",
        "windows-x64",
        "wasm32",
        "baremetal-x64",
    ];
    for (eff, body, no) in cases {
        let src = format!("fn f() eff {{ {eff} }} {{ {body} }}");
        for target in targets {
            let unsupported = diags_for(&src, target)
                .iter()
                .any(|d| d.code == "E_TARGET_UNSUPPORTED");
            assert_eq!(unsupported, no.contains(&target), "{body} on {target}");
        }
    }
    for target in targets {
        for name in ["rt.trap", "mem.size_of", "mem.move_bytes"] {
            assert!(intrinsics::target_supports(name, target));
        }
        for name in ["net.send", "fs.open"] {
            assert_eq!(
                intrinsics::target_supports(name, target),
                !matches!(target, "wasm32" | "baremetal-x64")
            );
        }
    }
}

pub(super) fn workspace(crates: &[(&str, &str)]) -> Program {
    let mut program = Program::default();
    for (i, &(owner, source)) in crates.iter().enumerate() {
        let mut part = Parser::with_known_types_and_file(
            tokenize(source).unwrap(),
            HashMap::new(),
            program.structs.iter().map(|s| s.name.clone()).collect(),
            program.enums.iter().map(|e| e.name.clone()).collect(),
            i as u32,
        )
        .parse_program_raw()
        .unwrap();
        macro_rules! extend {
            ($($field:ident),*) => {
                $(for item in &mut part.$field {
                    item.crate_name = owner.to_string();
                }
                program.$field.append(&mut part.$field);)*
            };
        }
        extend!(
            functions,
            structs,
            enums,
            ifaces,
            iface_impls,
            drops,
            consts
        );
    }
    program
}

fn set(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

const LIB: &str = "
pub struct Buf { p: i64 }
drop Buf(self) eff { mem, raw_mem } { mem.free(self.p, 8) }
pub fn make() -> Buf eff { mem, raw_mem } { ret Buf { p: mem.alloc(8) } }
pub fn peek(view b: Buf) -> i64 eff { mem, raw_mem } { ret mem.copy::<i64>(b.p, 0) }
";

const APP: &str = "pub fn run() -> i64 eff { mem } { let b = make(); ret peek(b) }";

fn run_workspace(lib: &str, app: &str, sealed: &[&str]) -> Vec<Diagnostic> {
    let program = workspace(&[("lib", lib), ("app", app)]);
    let budgets = BTreeMap::from([
        ("lib".to_string(), set(&["mem", "raw_mem"])),
        ("app".to_string(), set(&["mem"])),
    ]);
    let mut policy = CrateCapPolicy::from_budgets(budgets);
    if !sealed.is_empty() {
        policy.sealed.insert("lib".to_string(), set(sealed));
    }
    let dir = std::env::temp_dir().join(format!("word_verify_p3_ws_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&program)
        .with_cap_policy(policy)
        .verify_program(&mut cache, false)
        .diagnostics
}

#[test]
fn sealed_effects_stop_at_the_crate_boundary() {
    let sealed = run_workspace(LIB, APP, &["raw_mem"]);
    assert!(sealed.is_empty(), "{:?}", summary(&sealed));
    let open = run_workspace(LIB, APP, &[]);
    assert!(
        open.iter()
            .any(|d| d.code == "E_EFFECT_DENIED" && d.function == "run"),
        "{:?}",
        summary(&open)
    );
    assert!(
        open.iter().any(|d| d.code == "E_CAP_BUDGET_EXCEEDED"),
        "{:?}",
        summary(&open)
    );
    let inside = run_workspace(
        "pub fn a() -> i64 eff { mem, raw_mem } { ret mem.copy::<i64>(8, 0) } fn b() -> i64 eff { mem } { ret a() }",
        "pub fn run() {}",
        &["raw_mem"],
    );
    assert!(
        inside
            .iter()
            .any(|d| d.code == "E_EFFECT_DENIED" && d.function == "b"),
        "{:?}",
        summary(&inside)
    );
}

#[test]
fn sealing_never_makes_effectful_code_look_pure() {
    let lib = "pub fn poke() -> i64 eff { raw_mem } { ret 0 }";
    let d = run_workspace(lib, "pub fn run() {}", &["raw_mem"]);
    assert!(
        d.iter().any(|x| x.code == "E_SEAL_PURE"),
        "{:?}",
        summary(&d)
    );
    let private = run_workspace(
        "fn poke() -> i64 eff { raw_mem } { ret 0 }",
        "pub fn run() {}",
        &["raw_mem"],
    );
    assert!(private.is_empty(), "{:?}", summary(&private));
}

#[test]
fn audit_reports_seals_and_direct_raw_mem_crates() {
    let program = workspace(&[("lib", LIB), ("app", APP)]);
    let budgets = BTreeMap::from([("app".to_string(), set(&["mem"]))]);
    let sealed = BTreeMap::from([("lib".to_string(), set(&["raw_mem"]))]);
    let report = audit_program_effects_sealed(&program, &budgets, &sealed);
    assert!(report.is_clean(), "{:?}", report.violations);
    assert_eq!(report.raw_mem_crates, set(&["lib"]));
    assert_eq!(report.crates["lib"].sealed, set(&["raw_mem"]));
    assert!(!report.crates["app"].transitive_effects.contains("raw_mem"));
    let open = audit_program_effects(&program, &budgets);
    assert!(open.violations.iter().any(|v| v.effect == "raw_mem"));
}

#[test]
fn h1_loops_breaks_and_element_stores() {
    let denied = [
        "fn f(n: i64) req n >= 0 && n < 9 eff { mem } { let t = slice.from_str(\"a\"); let i = 0; while i < n inv i >= 0 && i <= n dec n - i { let p = mem.alloc(8); if t.len > 0 { let x = slice.load_u8(t, 0) } t = slice.from_buf(p, 0, 8); mem.free(p, 8); i = i + 1 } }",
        "fn f(c: bool) -> Slice<u8> eff { mem } { let p = mem.alloc(8); let t = slice.from_str(\"a\"); while c inv 0 <= 0 dec 0 { t = slice.from_buf(p, 0, 8); break } mem.free(p, 8); ret t }",
        "fn f(out: Slice<Slice<u8>>) req out.len > 0 eff { mem } { let p = mem.alloc(8); out[0] = slice.from_buf(p, 0, 8); mem.free(p, 8) }",
        "fn f(out: Slice<Slice<u8>>) req out.len > 0 eff { mem } { let p = mem.alloc(8); slice.set(out, 0, slice.from_buf(p, 0, 8)); mem.free(p, 8) }",
        "fn put(out: Slice<Slice<u8>>, x: Slice<u8>) req out.len > 0 eff { mem } { out[0] = x } fn f(out: Slice<Slice<u8>>) req out.len > 0 eff { mem } { let p = mem.alloc(8); put(out, slice.from_buf(p, 0, 8)); mem.free(p, 8) }",
        "struct In { d: Slice<u8> } struct H { i: In } fn f() -> u8 eff { mem } { let p = mem.alloc(8); let h = H { i: In { d: slice.from_str(\"a\") } }; h.i.d = slice.from_buf(p, 0, 8); mem.free(p, 8); ret slice.load_u8(h.i.d, 0) }",
        "struct H { d: Slice<u8> } fn mk(x: Slice<u8>) -> H { ret H { d: x } } fn f() -> u8 eff { mem } { let p = mem.alloc(8); let h = mk(slice.from_buf(p, 0, 8)); let c = h; mem.free(p, 8); ret slice.load_u8(c.d, 0) }",
        "enum O { S(Slice<u8>), N } fn mk(x: Slice<u8>) -> O { ret O::S(x) } fn f() -> u8 eff { mem } { let p = mem.alloc(8); let e = mk(slice.from_buf(p, 0, 8)); mem.free(p, 8); match e { O::S(x) => { ret slice.load_u8(x, 0) }, O::N => {} } ret 0 }",
        "fn rel(p: i64) eff { mem, raw_mem } { mem.free(p, 8) } fn f() -> u8 eff { mem, raw_mem } { let p = mem.alloc(8); let s = slice.from_buf(p, 0, 8); rel(p); ret slice.load_u8(s, 0) }",
    ];
    for src in denied {
        rejects(src, "E_USE_AFTER_FREE");
    }
}

#[test]
fn h2_match_allocations_stay_owned_and_aliased_arms_do_not() {
    let head = "enum O { A, B } fn f(o: O) eff { mem } { let q = mem.alloc(8); let p: i64 = match o { O::A => { mem.alloc(8) }, O::B => { ";
    ok(&format!(
        "{head}mem.alloc(8) }} }}; mem.free(p, 8); mem.free(q, 8) }}"
    ));
    rejects(
        &format!("{head}q }} }}; mem.free(p, 8) }}"),
        "E_EFFECT_DENIED",
    );
}

#[test]
fn h2_capacity_survives_branches_that_agree() {
    ok("fn f(c: bool) eff { mem } { let p = mem.alloc(8); if c { mem.free(p, 8); p = mem.alloc(16) } else { mem.free(p, 8); p = mem.alloc(16) } mem.free(p, 16) }");
    rejects("fn f(c: bool) eff { mem } { let p = mem.alloc(8); if c { mem.free(p, 8); p = mem.alloc(16) } mem.free(p, 16) }", "E_EFFECT_DENIED");
}

#[test]
fn precision_opaque_helper_boundary() {
    let p = workspace(&[
        (
            "storage",
            "pub opaque struct Token { raw:i64 } pub fn read(view t:Token) -> i64 { ret t.raw; }",
        ),
        (
            "client",
            "fn f(view t:Token) { let x = read(t); let y = read(t); assert(x == y); }",
        ),
    ]);
    let errors = Verifier::new(&p).verify_uncached().diagnostics;
    assert!(
        errors.iter().any(|d| d.code == "E_ASSERT_FAIL"),
        "{errors:?}"
    );
}

#[test]
fn precision_sequence_to_slice() {
    let p = workspace(&[
        ("storage", "pub opaque struct Buffer { addr:i64, n:i64 }
            model size:i64 = n model data:Seq<i64> = trusted_model(n)
            inv n >= 0 && n <= 100
            pub fn expose(view b:Buffer, start:i64, count:i64) -> Slice<i64>
            req start == 0 && count == b.size ens ret.len == count eff { mem, raw_mem }
            { ret mem.slice::<i64>(b.addr,start,count); }
            pub fn borrow_all(view b:Buffer) -> Slice<i64> ens ret.len == b.size eff { mem, raw_mem }
            { ret expose(b,0,b.n); }"),
        ("client", "fn check(view xs:Slice<i64>) req forall i in 0..xs.len => xs[i] >= 0 {}
            fn f(view b:Buffer) req forall i in 0..b.size => seq_get(b.data,i) >= 0 eff { mem }
            { check(borrow_all(b)); }")
    ]);
    let mut policy = CrateCapPolicy::default();
    policy.sealed.insert("storage".into(), set(&["raw_mem"]));
    let errors = Verifier::new(&p)
        .with_cap_policy(policy)
        .verify_uncached()
        .diagnostics;
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn read_only_pairs_are_bounded_by_length() {
    let program = workspace(&[
        (
            "std-core",
            include_str!("../../../std/word-std/crates/std-core/src/lib.word"),
        ),
        (
            "storage",
            include_str!("../../../std/word-std/crates/std-alloc/src/lib.word"),
        ),
        (
            "collections",
            include_str!("../../../std/word-std/crates/std-collections/src/lib.word"),
        ),
        (
            "client",
            include_str!("../../../std/word-std/crates/std-collections/tests/read_only.word"),
        ),
    ]);
    let mut policy =
        CrateCapPolicy::from_budgets(BTreeMap::from([("client".into(), BTreeSet::new())]));
    policy.sealed.insert("storage".into(), set(&["raw_mem"]));
    policy
        .model_sources
        .insert("collections".into(), set(&["storage"]));
    let p = word_mono::elaborate_program_with(&program, |resolved| {
        let mut issues = Vec::new();
        let plan = crate::collect_closure_plan(
            resolved,
            &policy,
            &crate::ProofOptions::default(),
            &mut issues,
        );
        if issues.is_empty() {
            Ok(plan)
        } else {
            Err(issues.join("\n"))
        }
    })
    .unwrap();
    let report = Verifier::new(&p).with_cap_policy(policy).verify_uncached();
    let problems: Vec<_> = report
        .diagnostics
        .iter()
        .map(|d| (&d.owner_crate, &d.function, d.line, d.code, &d.message))
        .collect();
    assert!(problems.is_empty(), "{problems:?}");
}

#[test]
fn indexed_projection_cannot_hide_allocations_or_writes() {
    let raw = "pub opaque struct Cells { ptr: i64 }
        pub fn project(view s: Cells, i: i64) -> view i64 eff { mem, raw_mem } {
            ret mem.place::<i64>(s.ptr, i);
        }";
    let app = "opaque struct Rows { data: Cells }
        fn read(view rows: Rows, i: i64) -> view i64 { ret project(rows.data, i); }";
    for code in [
        "mem.store_u8(s.ptr, i, 0);",
        "let p = mem.alloc(8); mem.free(p, 8);",
        "",
    ] {
        let source = raw.replace("ret mem", &format!("{code} ret mem"));
        let program = workspace(&[("lib", &source), ("app", app)]);
        let mut policy = CrateCapPolicy::default();
        policy.sealed.insert("lib".into(), set(&["raw_mem"]));
        policy.model_sources.insert("app".into(), set(&["lib"]));
        let errors = Verifier::new(&program)
            .with_cap_policy(policy)
            .verify_uncached()
            .diagnostics;
        assert_eq!(
            errors
                .iter()
                .any(|d| d.function == "read" && d.code == "E_EFFECT_DENIED"),
            !code.is_empty(),
            "{errors:?}"
        );
    }
}

fn lowered_errors(src: &str) -> Vec<Diagnostic> {
    let program = word_mono::elaborate_program(&parse(src)).unwrap();
    Verifier::new(&program).verify_uncached().diagnostics
}

#[test]
fn wave35_try_loop() {
    let src = "opaque struct Ledger { data:Slice<i64> }
model len: i64 = data.len
model items:Seq<i64> = seq_view(data)
impl Ledger {
  fn len(view self) -> i64 ens ret == self.len { ret self.data.len; }
  fn get(view self, i:i64{0..self.len}) -> i64
    ens same_value(ret,seq_get(self.items,i)) eff {mem} { ret self.data[i]; }
}
enum Result<T,E> { Ok(T), Err(E) }
fn step(b:i64,x:i64)->Result<i64,i64> {
    if x < 0 { ret .Err(x); } ret .Ok(b +% x);
}
fn fold(view xs:Ledger)->Result<i64,i64> eff { mem } {
    let i=0; let bal=0;
    while i < xs.len() { let nb = step(bal,xs.get(i))?; bal=nb; i+=1; }
    ret .Ok(bal);
}";
    let run = |text: &str| {
        let program = word_mono::elaborate_program(&parse(text)).unwrap();
        let report = Verifier::new(&program).verify_uncached();
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert!(report.proven_obligations > 0);
        report.fresh_queries
    };
    let explicit = src.replace(
        "let nb = step(bal,xs.get(i))?; bal=nb;",
        "match step(bal,xs.get(i)) { .Ok(nb) => { bal=nb; } .Err(e) => { ret .Err(e); } }",
    );
    let baseline = run(&explicit);
    let queries = run(src);
    assert!(queries <= 2 * baseline, "{queries} vs {baseline}");
    let program = word_mono::elaborate_program(&parse(src)).unwrap();
    let mut verifier = Verifier::new(&program);
    verifier.prepare();
    let mut cx = UnitCx::new(&verifier.frozen);
    cx.work = std::rc::Rc::new(crate::budget::WorkBudget::new(
        crate::borrow::budget::Limits {
            function: 4,
            obligation: 65536,
        },
    ));
    let index = program
        .functions
        .iter()
        .position(|f| f.name == "fold")
        .unwrap();
    cx.verify_fn(crate::unit::UnitId::Function(index));
    assert_eq!(cx.diagnostics.len(), 1, "{:?}", cx.diagnostics);
    assert_eq!(cx.diagnostics[0].code, "E_VERIFY_BUDGET");
}

#[test]
fn wave35_match_contract() {
    let src = "enum Res { Ok(i64), Err(i64) }
        fn make(x:i64)->Res ens match ret { Res::Ok(v) => v >= 0, Res::Err(e) => e < 0 } {
            if x >= 0 { ret Res::Ok(x); } ret Res::Err(x);
        }";
    let errors = lowered_errors(src);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!lowered_errors(&src.replace("e < 0", "e >= 0")).is_empty());
    let require = "enum Res { Ok(i64), Err(i64) }
        fn read(x:Res)->i64 req match x { Res::Ok(v)=> v>=0, Res::Err(e)=> e<0 }
        ens ret>=0 { match x { Res::Ok(y)=> {ret y;}, Res::Err(e)=> {ret 0;} } }";
    let errors = lowered_errors(require);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn wave35_slice_payload() {
    ok("enum Wrap { S(Slice<i64>) }
        fn f(view s:Slice<i64>)->i64 req s.len >= 1 {
            let w = Wrap::S(s); match w { Wrap::S(t) => { ret t[0]; } }
        }");
}

#[test]
fn wave35_capture() {
    let src = "fn run<F:Fn(i64)->i64>(cb:F)->i64 { ret cb(1); }
        fn f(view s:Slice<i64>)->i64 req s.len >= 1 { ret run(|i| s[0] +% i); }";
    let errors = lowered_errors(src);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!lowered_errors(&src.replace(">= 1", ">= 0")).is_empty());
    let field = "struct Holder { data:Slice<i64> }
        fn run<F:Fn(i64)->i64>(cb:F)->i64 { ret cb(1); }
        fn outer(view s:Holder)->i64 req s.data.len == 4 { ret run(|i| s.data[3] +% i); }";
    let errors = lowered_errors(field);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!lowered_errors(&field.replace("[3]", "[4]")).is_empty());
}

#[test]
fn wave35_pure_constant() {
    ok("fn three()->i64 { ret 3; } fn f()->i64 ens ret == 0 { ret three()-3; }");
}

#[test]
fn wave35_view_guard() {
    ok(
        "fn ready(view s:Slice<i64>, i:i64)->bool eff { mem } { ret i < s.len; }
        fn run(view s:Slice<i64>) eff { mem } { let i=0; while ready(s,i) { break; } }",
    );
}

#[test]
fn wave35_match_guard() {
    let src = "enum Opt { Some(i64), None }
        fn is_small(x:i64)->bool { ret x < 10; }
        fn f(o:Opt)->i64 ens ret < 10 { match o {
            Opt::Some(a) if is_small(a) => { ret a; }, _ => { ret 0; }
        } }";
    let errors = lowered_errors(src);
    assert!(errors.is_empty(), "{errors:?}");
    let bad = lowered_errors(&src.replace("ret < 10", "ret < 9"));
    assert!(
        !bad.is_empty() && !format!("{bad:?}").contains("word_local_payload_"),
        "{bad:?}"
    );
}

#[test]
fn wave36_guarded_helper_in_match() {
    let src = "enum Reply { Ok(i64), Err(i64) }
        fn cost(x:i64)->i64 req 0 <= x && x <= 100 { ret x * 2; }
        fn quote(n:i64)->Reply req -10 <= n && n <= 100
        ens match ret { Reply::Ok(v) => 0 <= n && v == cost(n), Reply::Err(_) => n < 0 } {
            if n < 0 { ret Reply::Err(n); } ret Reply::Ok(n * 2);
        }";
    let errors = lowered_errors(src);
    assert!(errors.is_empty(), "{errors:?}");
    let bad = lowered_errors(&src.replace("Ok(n * 2)", "Ok(n * 3)"));
    assert!(bad.iter().any(|d| d.code == "E_POSTCOND_FAIL"), "{bad:?}");
    let unsafe_call = lowered_errors(&src.replace("n < 0 }", "cost(n) < 0 }"));
    assert!(!unsafe_call.is_empty());
}

#[test]
fn wave36_local_slice_capture() {
    for binding in [
        "let s = slice.from_array(a, 0, 4);",
        "let u = slice.from_array(a, 0, 4); let s = slice.sub(u, 1, 3);",
        "let u = slice.from_array(a, 0, 4); let s = slice.subslice(u, 1, 3);",
        "let u = slice.from_array(a, 0, 4); let s = u;",
    ] {
        let src = format!("fn f()->i64 {{let a=[10,20,30,40]; {binding} let g = |i:i64| -> i64 {{ret s[1] +% i;}}; ret g(1);}}");
        let errors = lowered_errors(&src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let bad = lowered_errors(&src.replace("s[1]", "s[4]"));
        assert!(bad.iter().any(|d| d.code == "E_SLICE_BOUNDS"), "{bad:?}");
    }
    let literal = r#"fn f()->u8 {let s:Slice<u8> = "ab"; let g = || -> u8 {ret s[1];}; ret g();}"#;
    let errors = lowered_errors(literal);
    assert!(errors.is_empty(), "{errors:?}");
    let reassigned = literal.replace("let g", r#"s=""; let g"#);
    let bad = lowered_errors(&reassigned);
    assert!(bad.iter().any(|d| d.code == "E_SLICE_BOUNDS"), "{bad:?}");
}

#[test]
fn wave36_shared_capture_uses_weakest_caller() {
    let src = "fn strong(view s:Slice<i64>)->i64 req s.len >= 2 {
        let g = || -> i64 {ret s[1];}; ret g();
    }";
    let mut program = word_mono::elaborate_program(&parse(src)).unwrap();
    let mut weak = program
        .functions
        .iter()
        .find(|f| f.name == "strong")
        .unwrap()
        .clone();
    weak.name = "weak".into();
    weak.requires.clear();
    program.functions.push(weak);
    let mut verifier = Verifier::new(&program);
    assert!(verifier.frozen.capture_lengths.is_empty());
    let errors = verifier.verify_uncached().diagnostics;
    assert!(
        errors.iter().any(|d| d.code == "E_SLICE_BOUNDS"),
        "{errors:?}"
    );
}

#[test]
fn wave37_captures() {
    for src in [
        "fn good()->i64 {let n=2; let f=|x:i64| 42/n; ret f(1);}",
        "fn good(n:i64)->i64 req n > 0 {let f=|x:i64| 42/n; ret f(1);}",
        "fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {ret f(x);} fn good(n:i64)->i64 req n != 0 {let f=|x:i64| 42/n; ret apply(f,1);}",
        "fn good(base:i64)->i64 req 0 <= base && base <= 100 {let f=move |x:i64| -> i64 {if 0<=x && x<=100 {ret x*base;} ret 0;}; ret f(1);}",
        "fn good(n:i64)->i64 {if n==0 {ret 0;} else {let f=|x:i64| 42/n; ret f(1);}}",
        "fn good(view xs:Slice<i64>)->i64 {let n=xs.len; let f=|k:i64| -> i64 {if 0 <= k && k < n {ret xs[k];} ret 0;}; ret f(0);}",
        "fn good(n:i64)->i64 {if n>0 {let f=|x:i64| 42/n; ret f(1);} ret 0;}",
        "fn good(n:i64)->i64 {if n==0 {ret 0;} let f=|x:i64| 42/n; ret f(1);}",
        "fn good()->i64 {let b=true; let f=|x:i64| -> i64 { assert(b); ret x; }; ret f(1);}",
    ] {
        let errors=lowered_errors(src);
        assert!(errors.is_empty(),"{src}: {errors:?}");
    }
}

#[test]
fn wave37_shared_captures() {
    for (src,code) in [
        ("fn strong(n:i64)->i64 req n>0 {let f=|x:i64| 42/n; ret f(1);}","E_DIV_BY_ZERO"),
        ("fn apply<F:Fn(i64)->i64>(f:F,x:i64)->i64 {ret f(x);} fn strong(n:i64)->i64 req n>0 {let f=|x:i64| 42/n; ret apply(f,1);}","E_DIV_BY_ZERO"),
        ("fn strong(n:i64)->i64 req 0<=n && n<=100 {let f=move |x:i64| 2*n; ret f(1);}","E_INT_OVERFLOW"),
        ("fn strong(view xs:Slice<i64>,n:i64)->i64 req n==xs.len {let f=|k:i64| -> i64 {if 0<=k && k<n {ret xs[k];} ret 0;}; ret f(0);}","E_SLICE_BOUNDS"),
    ] {
        let mut program = word_mono::elaborate_program(&parse(src)).unwrap();
        let errors = Verifier::new(&program).verify_uncached().diagnostics;
        assert!(errors.is_empty(),"{src}: {errors:?}");
        let mut weak = program.functions.iter().find(|f|f.name=="strong").unwrap().clone();
        weak.name="weak".into();
        weak.requires.clear();
        program.functions.push(weak);
        let mut verifier=Verifier::new(&program);
        assert!(verifier.frozen.capture_lengths.is_empty(),"{src}");
        let errors=verifier.verify_uncached().diagnostics;
        assert!(errors.iter().any(|d|d.code==code),"{src}: {errors:?}");
    }
    for (src, code) in [
        (
            "fn f()->i64 {let n=0; let g=|x:i64| 42/n; ret g(1);}",
            "E_DIV_BY_ZERO",
        ),
        (
            "fn f(n:i64)->i64 req n>0 {n=0; let g=|x:i64| 42/n; ret g(1);}",
            "E_DIV_BY_ZERO",
        ),
        (
            "fn f(n:i64)->i64 {if n>0 {ret 0;} let g=|x:i64| 42/n; ret g(1);}",
            "E_DIV_BY_ZERO",
        ),
        (
            "fn f()->i64 {let b=false; let g=|x:i64| -> i64 {assert(b);ret x;};ret g(1);}",
            "E_ASSERT_FAIL",
        ),
    ] {
        let errors = lowered_errors(src);
        assert!(errors.iter().any(|d| d.code == code), "{src}: {errors:?}");
    }
}

#[test]
fn wave37_fee() {
    let src = "fn cap() -> i64 { ret 1000000; }
fn fee(x: i64) -> i64 { ret x / 100; }
ghost fn solvent(b: i64) -> bool { ret 0 <= b && b <= cap(); }
struct Account { id: i64, balance: i64 }
enum Res { Ok(i64), Err(i64) }
fn quote(balance: i64, amount: i64) -> Res
    req solvent(balance) && 0 <= amount && amount <= cap()
    ens match ret {
        Res::Ok(rest) => rest == balance - amount - fee(amount) && rest >= 0,
        Res::Err(short) => short > 0
    }
{
    let need = amount + amount / 100;
    if need > balance { ret Res::Err(need - balance); }
    ret Res::Ok(balance - need);
}
fn withdraw(inout a: Account, amount: i64) -> bool
    req solvent(a.balance) && 0 <= amount && amount <= cap()
    ens solvent(a.balance)
    ens ret ==> a.balance == old(a.balance) - amount - fee(amount)
    ens !ret ==> a.balance == old(a.balance)
{
    let q = quote(a.balance, amount);
    match q {
        Res::Ok(rest) => { a.balance = rest; ret true; },
        Res::Err(_) => { ret false; }
    };
}";
    let errors = lowered_errors(src);
    assert!(errors.is_empty(), "{errors:?}");
    let bad = lowered_errors(&src.replace(
        "old(a.balance) - amount - fee(amount)",
        "old(a.balance) - amount",
    ));
    assert!(bad.iter().any(|d| d.code == "E_POSTCOND_FAIL"), "{bad:?}");
}

#[test]
fn wave37_offset() {
    let src = "fn f()->i64 {let xs=[5,6,7,8]; let sl=slice.from_array(xs,1,3);
    assert(sl[2]==8); assert(forall i in 0..sl.len => sl[i]>=5); ret sl[2];}";
    ok(src);
    rejects(&src.replace("==8", "==7"), "E_ASSERT_FAIL");
    rejects(&src.replace(">=5", ">=7"), "E_ASSERT_FAIL");
    let inline = "fn check(view xs:Slice<i64>) req forall i in 0..xs.len => xs[i]>=6 {}
        fn f() {let xs=[5,6,7,8]; check(slice.from_array(xs,1,3));}";
    ok(inline);
    rejects(&inline.replace(">=6", ">=7"), "E_PRECOND_FAIL");
}

#[test]
fn wave37_extrema() {
    let src = "fn f(a:i64,b:i64)->i64 req min(a,b)>=0 ens ret==max(a,b) && ret>=0 {
        assert(min(a,b)<=a && b<=max(a,b)); if a>b {ret a;} ret b;
    }";
    ok(src);
    rejects(&src.replace("ret==max", "ret==min"), "E_POSTCOND_FAIL");
    ok("fn f(n:i64) req 0<=n && n<=10 {let i=0; while i<n inv 0<=i && i<=max(0,n) dec n-i {i=i+1;} }");
}

#[test]
fn wave37_payload_arithmetic() {
    for value in ["n / 7", "n % 7", "n * n"] {
        let src = format!(
            "enum R {{ Yes(i64), No }}
            fn pick(n:i64)->R req 0<=n && n<=100
            ens match ret {{ R::Yes(y)=>y=={value}, R::No=>true }} {{
                if n==0 {{ret R::No;}} ret R::Yes({value});
            }}
            fn caller(n:i64) req 0<=n && n<=100 {{
                let r=pick(n);
                match r {{R::Yes(y)=>{{assert(y=={value});}},R::No=>{{}}}};
            }}"
        );
        let errors = lowered_errors(&src);
        assert!(errors.is_empty(), "{src}: {errors:?}");
        let bad = lowered_errors(&src.replace("assert(y==", "assert(y!="));
        assert!(bad.iter().any(|d| d.code == "E_ASSERT_FAIL"), "{bad:?}");
    }
}

#[test]
fn wave37_symbolic_offset() {
    let src = "fn f(view xs:[i64;4], off:i64) req 0<=off && off<3 {
        let sl=slice.from_array(xs,off,2);
        assert(sl[1]==xs[off+1]);
    }";
    ok(src);
    rejects(&src.replace("off+1", "off"), "E_ASSERT_FAIL");
    rejects(
        "fn f() {let xs=[5,6,7,8]; let sl=slice.from_array(xs,1,3); xs[3]=0; assert(sl[2]==8);}",
        "E_ALIAS_CONFLICT",
    );
    rejects(
        "fn f() eff {mem} {let xs=[5,6,7,8]; let sl=slice.from_array(xs,1,3); sl[2]=0; assert(sl[2]==8);}",
        "E_ASSERT_FAIL",
    );
}
