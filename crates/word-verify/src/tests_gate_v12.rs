use crate::Verifier;
use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

const RAW: &str = "eff { mem, raw_mem }";

fn verify_src(src: &str) -> Vec<crate::Diagnostic> {
    let tokens = tokenize(src).expect("tokenize");
    let prog = Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let mono = word_mono::monomorphize_program(&prog)
        .unwrap_or_else(|e| panic!("mono/surface failed: {e}\n{src}"));
    let dir = std::env::temp_dir().join(format!("word_v12_verify_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    Verifier::new(&mono)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn assert_ok(src: &str) {
    let diags = verify_src(src);
    assert!(
        diags.is_empty(),
        "expected proof OK, got:\n{diags:#?}\nsource:\n{src}"
    );
}

fn assert_rejects(src: &str, code: &str) {
    let diags = verify_src(src);
    assert!(
        diags.iter().any(|d| d.code == code),
        "expected {code}, got:\n{diags:#?}\nsource:\n{src}"
    );
}

fn raw(src: &str) -> String {
    let decls = "struct B { ptr: i64, cap: i64 }\nstruct Item { name: i64, id: i64 }\nstruct D { p: i64 }\ndrop D(self) RAW { mem.free(self.p, 16); }\nstruct G { p: i64, cap: i64 }\ndrop G(self) RAW { if self.cap > 0 { mem.free(self.p, 16); } }\nstruct W { d: D, id: i64 }\nenum O { S(D), N }\nfn kill(p: i64) -> i64 RAW { mem.free(p, 16); ret 0; }\nfn id(p: i64) -> i64 { ret p; }\nfn eat(own d: D) -> i64 RAW { ret 0; }\nfn peek(view d: D) -> i64 { ret d.p; }\n";
    format!("{decls}{src}").replace("RAW", RAW)
}

fn main_body(body: &str) -> String {
    raw(&format!("fn main() -> i64 RAW {{ {body} ret 0; }}"))
}

#[test]
fn a_freed_value_stays_freed_through_every_copy() {
    for body in [
        "let b = B { ptr: mem.alloc(16), cap: 16 }; mem.free(b.ptr, 16); mem.free(b.ptr, 16);",
        "let p = mem.alloc(16); let q = p + 0; mem.free(p, 16); mem.free(q, 16);",
        "let p = mem.alloc(16); let q = id(p); mem.free(p, 16); mem.free(q, 16);",
        "let p = mem.alloc(16); let a: [i64; 1] = [p]; mem.free(a[0], 16); mem.free(p, 16);",
        "let p = mem.alloc(16); let q = (p as u64) as i64; mem.free(p, 16); mem.free(q, 16);",
        "let p = mem.alloc(16); let b = B { ptr: p, cap: 0 }; let c = b; mem.free(c.ptr, 16); mem.free(b.ptr, 16);",
        "let p = mem.alloc(16); let q = if p > 5 { p } else { 0 }; mem.free(p, 16); mem.free(q, 16);",
        "let p = mem.alloc(16); let b = B { ptr: p, cap: 0 }; mem.free(p, 16); let x = mem.load_i64(b.ptr, 0);",
        "let b = B { ptr: mem.alloc(16), cap: 0 }; let z = kill(b.ptr); let y = kill(b.ptr);",
        "let p = mem.alloc(16); let q = mem.alloc(16); mem.store_i64(q, 0, p); let r = mem.load_i64(q, 0); mem.free(p, 16); mem.free(r, 16);",
        "let p = mem.alloc(16); let a: [i64; 2] = [0, 0]; a[1] = p; let i: i64 = 0; while i < 1 inv i >= 0 dec 1 - i { mem.free(a[1], 16); i = i + 1; } mem.free(p, 16);",
        "let a: [i64; 2] = [mem.alloc(16), mem.alloc(16)]; let i: i64 = 0; while i < 2 inv i >= 0 dec 2 - i { mem.free(a[i], 16); i = i + 1; } mem.free(a[0], 16);",
    ] {
        assert_rejects(&main_body(body), "E_USE_AFTER_FREE");
    }
}

#[test]
fn a_drop_frees_the_pointers_its_value_holds() {
    for body in [
        "let d = D { p: mem.alloc(16) }; let e = D { p: d.p };",
        "let d = D { p: mem.alloc(16) }; mem.free(d.p, 16);",
        "let d = D { p: mem.alloc(16) }; let q = d.p; let z = eat(d); mem.free(q, 16);",
        "let w = W { d: D { p: mem.alloc(16) }, id: 1 }; mem.free(w.d.p, 16);",
        "let p = mem.alloc(16); if p > 5 { let d = D { p: p }; } mem.free(p, 16);",
        "let p = mem.alloc(16); let d = D { p: p }; d = D { p: mem.alloc(16) }; mem.free(p, 16);",
        "let p = mem.alloc(16); let o = O::S(D { p: p }); let e = D { p: p };",
        "let p = mem.alloc(16); let g = G { p: p, cap: 1 }; mem.free(p, 16);",
        "let p = mem.alloc(16); let a: [D; 2] = [D { p: p }, D { p: p }];",
    ] {
        assert_rejects(&main_body(body), "E_USE_AFTER_FREE");
    }
    let make = "fn mk(p: i64) -> D { ret D { p: p }; }\nfn gone(p: i64) -> i64 RAW { let d = mk(p); ret 0; }\n";
    assert_rejects(
        &raw(&format!(
            "{make}fn f(p: i64) -> i64 RAW {{ let z = gone(p); let y = gone(p); ret 0; }}"
        )),
        "E_USE_AFTER_FREE",
    );
}

#[test]
fn nested_enum_returns_keep_owned_payloads_separate_from_offsets() {
    let cases = "enum Reply { Value(O), At(i64) }
        fn parse(p: i64, offset: i64) -> Reply {
            if offset < 0 { ret Reply::At(offset); }
            ret Reply::Value(O::S(D { p: p }));
        }
        fn discard(own result: Reply) RAW {}
        fn caller(p: i64, offset: i64) RAW {
            discard(parse(p, offset));
            mem.free(offset, 16);
        }";
    assert_ok(&raw(cases));
    assert_rejects(
        &raw(&cases.replace("mem.free(offset,", "mem.free(p,")),
        "E_USE_AFTER_FREE",
    );
    let consume = "enum Result<T, E> { Ok(T), Err(E) }
        fn read(p: i64, n: i64) -> Result<D, i64> {
            if n < 0 { ret Result::Err(n); }
            ret Result::Ok(D { p: p });
        }
        fn forward(p: i64, n: i64) -> Result<D, i64> RAW {
            let d = read(p, n)?;
            ret Result::Ok(d);
        }
        fn caller(p: i64, n: i64) RAW {
            let result = forward(p, n);
            match result { Result::Ok(d) => {} Result::Err(at) => {} }
            mem.free(p, 16);
        }";
    assert_rejects(&raw(consume), "E_USE_AFTER_FREE");
}

#[test]
fn a_callee_reports_what_it_frees_stores_and_returns() {
    for src in [
        "fn put(inout b: B, p: i64) -> i64 { b.ptr = p; ret 0; }\nfn f() -> i64 RAW { let p = mem.alloc(16); let b = B { ptr: 0, cap: 1 }; let z = put(b, p); let y = kill(b.ptr); mem.free(p, 16); ret 0; }",
        "fn grow(inout b: B, inout c: B) -> i64 RAW { mem.free(b.ptr, 16); b.ptr = c.ptr; ret 0; }\nfn f() -> i64 RAW { let b = B { ptr: mem.alloc(16), cap: 1 }; let c = B { ptr: mem.alloc(16), cap: 1 }; let z = grow(b, c); mem.free(b.ptr, 16); mem.free(c.ptr, 16); ret 0; }",
        "fn grow(inout b: B) -> i64 RAW { let q = b.ptr; mem.free(b.ptr, 16); b.ptr = q; ret 0; }\nfn f() -> i64 RAW { let b = B { ptr: mem.alloc(16), cap: 1 }; let z = grow(b); mem.free(b.ptr, 16); ret 0; }",
        "fn undo(inout d: D) -> i64 RAW { mem.free(d.p, 16); ret 0; }\nfn f() -> i64 RAW { let d = D { p: mem.alloc(16) }; let z = undo(d); ret 0; }",
        "fn wrap(p: i64) -> B { ret B { ptr: p, cap: 1 }; }\nfn f() -> i64 RAW { let p = mem.alloc(16); let b = wrap(p); mem.free(b.ptr, 16); mem.free(p, 16); ret 0; }",
        "fn read(p: i64) -> i64 RAW { ret mem.load_i64(p, 0); }\nfn f() -> i64 RAW { let p = mem.alloc(16); let q = p + 0; mem.free(p, 16); ret read(q); }",
        "fn put(q: i64, p: i64) -> i64 RAW { mem.store_i64(q, 0, p); ret 0; }\nfn f() -> i64 RAW { let p = mem.alloc(16); let q = mem.alloc(16); let z = put(q, p); let r = mem.load_i64(q, 0); mem.free(r, 16); mem.free(p, 16); ret 0; }",
        "fn inner(q: i64) -> i64 RAW { mem.free(mem.load_i64(q, 0), 16); ret 0; }\nfn f() -> i64 RAW { let p = mem.alloc(16); let q = mem.alloc(16); mem.store_i64(q, 0, p); let z = inner(q); mem.free(p, 16); ret 0; }",
        "fn inner(q: i64) -> i64 RAW { mem.free(mem.load_i64(q, 0), 16); ret 0; }\nfn f(q: i64) -> i64 RAW { let z = inner(q); let y = inner(q); ret 0; }",
        "fn a(p: i64, n: i64) -> i64 req n >= 0 dec n RAW { if n > 0 { ret a(p, n - 1); } mem.free(p, 16); ret 0; }\nfn f() -> i64 RAW { let p = mem.alloc(16); let b = B { ptr: p, cap: 1 }; let z = a(b.ptr, 3); mem.free(p, 16); ret 0; }",
    ] {
        assert_rejects(&raw(src), "E_USE_AFTER_FREE");
    }
}

#[test]
fn valid_ownership_patterns_stay_accepted() {
    for body in [
        "let b = B { ptr: mem.alloc(16), cap: 16 }; mem.free(b.ptr, 16); b.ptr = mem.alloc(16); mem.free(b.ptr, 16);",
        "let p = mem.alloc(16); if p > 5 { mem.free(p, 16); p = mem.alloc(16); } mem.free(p, 16);",
        "let a: [i64; 2] = [mem.alloc(16), mem.alloc(16)]; mem.free(a[0], 16); mem.free(a[1], 16);",
        "let a: [i64; 2] = [mem.alloc(16), mem.alloc(16)]; let i: i64 = 0; while i < 2 inv i >= 0 dec 2 - i { mem.free(a[i], 16); i = i + 1; }",
        "let i: i64 = 0; while i < 4 inv i >= 0 dec 4 - i { let p = mem.alloc(16); mem.free(p, 16); i = i + 1; }",
        "let d = D { p: mem.alloc(16) }; let e = d;",
        "let d = D { p: mem.alloc(16) }; let z = eat(d); d = D { p: mem.alloc(16) };",
        "let d = D { p: mem.alloc(16) }; let q = peek(d); let r = peek(d);",
        "let o = O::S(D { p: mem.alloc(16) }); match o { O::S(x) => { let y = x; } O::N => { } }",
        "let o = O::S(D { p: mem.alloc(16) }); let e = o;",
        "let g = G { p: mem.alloc(16), cap: 1 }; if g.cap > 0 { mem.free(g.p, 16); g.cap = 0; }",
        "let w = W { d: D { p: mem.alloc(16) }, id: 7 }; let v = W { d: D { p: mem.alloc(16) }, id: w.id };",
        "let head = mem.alloc(16); mem.store_i64(head, 0, 0); let p = head; let n: i64 = 5; while n > 0 && p != 0 inv n >= 0 dec n { let cur = p; p = mem.load_i64(cur, 0); mem.free(cur, 16); n = n - 1; }",
        "let p = mem.alloc(16); let q = mem.alloc(16); mem.store_i64(p, 0, q); mem.free(mem.load_i64(p, 0), 16); mem.free(p, 16);",
    ] {
        assert_ok(&main_body(body));
    }
    for src in [
        "fn use_item(own i: Item) -> i64 RAW { let d = D { p: mem.alloc(16) }; ret i.id; }\nfn f(n: i64) -> i64 RAW { let i = Item { name: 1, id: n }; let j = Item { name: 2, id: n }; let a = use_item(i); let b = use_item(j); ret a; }",
        "struct K { d: D, id: i64 }\nfn take(own k: K) -> i64 RAW { ret k.id; }\nfn f(n: i64) -> i64 RAW { let a = take(K { d: D { p: mem.alloc(16) }, id: n }); let b = take(K { d: D { p: mem.alloc(16) }, id: n }); mem.free(n, 16); ret a; }",
        "fn grow(inout b: B) -> i64 RAW { let q = mem.alloc(32); mem.move_bytes(q, 0, b.ptr, 0, 16); mem.free(b.ptr, 16); b.ptr = q; ret 0; }\nfn f() -> i64 RAW { let b = B { ptr: mem.alloc(16), cap: 1 }; let y = grow(b); let z = grow(b); mem.free(b.ptr, 16); ret 0; }",
        "fn inner(q: i64) -> i64 RAW { mem.free(mem.load_i64(q, 0), 16); ret 0; }\nfn put(q: i64) -> i64 RAW { mem.store_i64(q, 0, mem.alloc(16)); ret 0; }\nfn f(q: i64) -> i64 RAW { let z = inner(q); let x = put(q); let y = inner(q); ret 0; }",
        "fn maybe(inout b: B, n: i64) -> i64 RAW { if n <= b.cap { ret 0; } mem.free(b.ptr, 16); b.ptr = mem.alloc(16); b.cap = n; ret 0; }\nfn f() -> i64 RAW { let b = B { ptr: mem.alloc(16), cap: 1 }; let y = maybe(b, 2); let z = maybe(b, 3); mem.free(b.ptr, 16); ret 0; }",
    ] {
        assert_ok(&raw(src));
    }
}

#[test]
fn a_reference_count_shares_ownership_at_run_time() {
    let rc = "struct R { p: i64 }\ndrop R(self) eff { mem, raw_mem, sync } { let n = atomic.fetch_add(self.p, 0, 0 - 1); if n == 1 { mem.free(self.p, 16); } }\n";
    assert_ok(&format!("{rc}fn f() eff {{ mem, raw_mem, sync }} {{ let p = mem.alloc(16); let r = R {{ p: p }}; let s = R {{ p: r.p }}; }}"));
    assert_rejects(&format!("{rc}fn f(q: i64) eff {{ mem, raw_mem, sync }} {{ let n = atomic.fetch_add(q, 0, 0 - 1); if n == 1 {{ mem.free(q, 16); let r = q + 0; mem.free(r, 16); }} }}"), "E_USE_AFTER_FREE");
}

#[test]
fn borrowed_owners_survive_balanced_reference_counts_only() {
    let src = r#"
struct Owner { cell: i64 }
drop Owner(self) eff { mem, raw_mem, sync } {
    let n = atomic.fetch_add(self.cell, 8, -1);
    if n == 1 { mem.free(self.cell, 16); }
}
fn retain(view x: Owner) -> Owner eff { mem, raw_mem, sync } {
    let prev = atomic.fetch_add(x.cell, 8, 1);
    ret Owner { cell: x.cell };
}
fn observe(view x: Owner) -> i64 eff { mem, raw_mem, sync } {
    let other = retain(x);
    ret atomic.fetch_add(other.cell, 0, 1);
}
fn repeated(view x: Owner) eff { mem, raw_mem, sync } {
    let a = observe(x);
    let b = observe(x);
}
"#;
    assert_ok(src);
    assert_ok(&src.replace("n == 1", "1 == n").replace("8, -1", "8, 0 - 1"));
    let after_retain = |stmt: &str| {
        src.replace(
            "let other = retain(x);",
            &format!("let other = retain(x); {stmt}"),
        )
    };
    assert_ok(&after_retain("atomic.store(x.cell, 0, 0);"));
    for invalid in [
        after_retain("atomic.store(x.cell, 8, 1);"),
        format!("{} fn adjust(view x: Owner) eff {{ mem, raw_mem, sync }} {{ atomic.store(x.cell, 8, 1); }}", after_retain("adjust(x);")),
        format!("{} fn adjust(view x: Owner) eff {{ mem, raw_mem, sync }} {{ let n = atomic.fetch_add(x.cell, 8, -1); }}", after_retain("adjust(x);")),
        src.replace("let prev = atomic.fetch_add(x.cell, 8, 1);", ""),
        src.replace("x.cell, 8, 1", "x.cell, 0, 1"),
        src.replace("n == 1", "n == 2"),
        src.replace("if n == 1", "if true"),
        src.replace(
            "let prev = atomic.fetch_add(x.cell, 8, 1);",
            "if atomic.load(x.cell, 0) > 0 { let prev = atomic.fetch_add(x.cell, 8, 1); }",
        ),
        src.replace(
            "let other = retain(x);",
            "let other = retain(x); let extra = Owner { cell: x.cell };",
        ),
    ] {
        assert_rejects(&invalid, "E_USE_AFTER_FREE");
    }
}

#[test]
fn a_drop_type_dag_is_walked_once_per_type() {
    let mut src =
        String::from("struct T0 { p: i64 }\ndrop T0(self) RAW { mem.free(self.p, 16); }\n");
    for i in 1..=40 {
        src.push_str(&format!("struct T{i} {{ a: T{0}, b: T{0} }}\n", i - 1));
    }
    let start = std::time::Instant::now();
    assert_ok(&raw(&format!(
        "{src}fn f(own t: T40) -> i64 RAW {{ ret 0; }}"
    )));
    assert!(start.elapsed().as_secs() < 20);
}

pub(crate) const LIT1_VECTORS: &[(&str, &str, i64)] = &[
    ("i8", "1 << 6", 64),
    ("i8", "3 << 5 >> 1", 48),
    ("i8", "254 >> 3", 31),
    ("i8", "184 % 100", 84),
    ("i8", "-7 % 3 + 5", 4),
    ("i8", "508 / 4", 127),
    ("i8", "-7 / 2 + 9", 6),
    ("i8", "-(3 - 10)", 7),
    ("i8", "-5 + 12", 7),
    ("i8", "min(128, 9)", 9),
    ("i8", "max(-300, 12)", 12),
    ("i8", "max(3, 5) - 1", 4),
    ("i8", "sat_sub(136, 127)", 9),
    ("i8", "sat_sub(3, 10)", 0),
    ("i8", "wrapping_add(134, -127)", 7),
    ("i8", "wrapping_sub(5, 3)", 2),
    ("i8", "wrapping_mul(-6, -7)", 42),
    ("i8", "(128 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("i8", "129 - 1 - 118", 10),
    ("i8", "-1 << 3", -8),
    ("i8", "-7 % 3", -1),
    ("i8", "-7 / 2", -3),
    ("i8", "-9 >> 0", -9),
    ("i8", "-9 >> 63", -1),
    ("i8", "min(-4, 300)", -4),
    ("i8", "wrapping_sub(3, 5)", -2),
    ("i8", "wrapping_mul(-3, 4)", -12),
    ("i8", "127 + 1 - 1", 127),
    ("u8", "1 << 6", 64),
    ("u8", "3 << 5 >> 1", 48),
    ("u8", "510 >> 3", 63),
    ("u8", "312 % 100", 12),
    ("u8", "-7 % 3 + 5", 4),
    ("u8", "1020 / 4", 255),
    ("u8", "-7 / 2 + 9", 6),
    ("u8", "-(3 - 10)", 7),
    ("u8", "-5 + 12", 7),
    ("u8", "min(256, 9)", 9),
    ("u8", "max(-300, 12)", 12),
    ("u8", "max(3, 5) - 1", 4),
    ("u8", "sat_sub(264, 255)", 9),
    ("u8", "sat_sub(3, 10)", 0),
    ("u8", "wrapping_add(262, -255)", 7),
    ("u8", "wrapping_sub(5, 3)", 2),
    ("u8", "wrapping_mul(-6, -7)", 42),
    ("u8", "(256 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("u8", "257 - 1 - 246", 10),
    ("u8", "255 + 1 - 1", 255),
    ("i16", "1 << 6", 64),
    ("i16", "3 << 5 >> 1", 48),
    ("i16", "65534 >> 3", 8191),
    ("i16", "32824 % 100", 24),
    ("i16", "-7 % 3 + 5", 4),
    ("i16", "131068 / 4", 32767),
    ("i16", "-7 / 2 + 9", 6),
    ("i16", "-(3 - 10)", 7),
    ("i16", "-5 + 12", 7),
    ("i16", "min(32768, 9)", 9),
    ("i16", "max(-300, 12)", 12),
    ("i16", "max(3, 5) - 1", 4),
    ("i16", "sat_sub(32776, 32767)", 9),
    ("i16", "sat_sub(3, 10)", 0),
    ("i16", "wrapping_add(32774, -32767)", 7),
    ("i16", "wrapping_sub(5, 3)", 2),
    ("i16", "wrapping_mul(-6, -7)", 42),
    ("i16", "(32768 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("i16", "32769 - 1 - 32758", 10),
    ("i16", "-1 << 3", -8),
    ("i16", "-7 % 3", -1),
    ("i16", "-7 / 2", -3),
    ("i16", "-9 >> 0", -9),
    ("i16", "-9 >> 63", -1),
    ("i16", "min(-4, 300)", -4),
    ("i16", "wrapping_sub(3, 5)", -2),
    ("i16", "wrapping_mul(-3, 4)", -12),
    ("i16", "32767 + 1 - 1", 32767),
    ("u16", "1 << 6", 64),
    ("u16", "3 << 5 >> 1", 48),
    ("u16", "131070 >> 3", 16383),
    ("u16", "65592 % 100", 92),
    ("u16", "-7 % 3 + 5", 4),
    ("u16", "262140 / 4", 65535),
    ("u16", "-7 / 2 + 9", 6),
    ("u16", "-(3 - 10)", 7),
    ("u16", "-5 + 12", 7),
    ("u16", "min(65536, 9)", 9),
    ("u16", "max(-300, 12)", 12),
    ("u16", "max(3, 5) - 1", 4),
    ("u16", "sat_sub(65544, 65535)", 9),
    ("u16", "sat_sub(3, 10)", 0),
    ("u16", "wrapping_add(65542, -65535)", 7),
    ("u16", "wrapping_sub(5, 3)", 2),
    ("u16", "wrapping_mul(-6, -7)", 42),
    ("u16", "(65536 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("u16", "65537 - 1 - 65526", 10),
    ("u16", "65535 + 1 - 1", 65535),
    ("i32", "1 << 6", 64),
    ("i32", "3 << 5 >> 1", 48),
    ("i32", "4294967294 >> 3", 536870911),
    ("i32", "2147483704 % 100", 4),
    ("i32", "-7 % 3 + 5", 4),
    ("i32", "8589934588 / 4", 2147483647),
    ("i32", "-7 / 2 + 9", 6),
    ("i32", "-(3 - 10)", 7),
    ("i32", "-5 + 12", 7),
    ("i32", "min(2147483648, 9)", 9),
    ("i32", "max(-300, 12)", 12),
    ("i32", "max(3, 5) - 1", 4),
    ("i32", "sat_sub(2147483656, 2147483647)", 9),
    ("i32", "sat_sub(3, 10)", 0),
    ("i32", "wrapping_add(2147483654, -2147483647)", 7),
    ("i32", "wrapping_sub(5, 3)", 2),
    ("i32", "wrapping_mul(-6, -7)", 42),
    ("i32", "(2147483648 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("i32", "2147483649 - 1 - 2147483638", 10),
    ("i32", "-1 << 3", -8),
    ("i32", "-7 % 3", -1),
    ("i32", "-7 / 2", -3),
    ("i32", "-9 >> 0", -9),
    ("i32", "-9 >> 63", -1),
    ("i32", "min(-4, 300)", -4),
    ("i32", "wrapping_sub(3, 5)", -2),
    ("i32", "wrapping_mul(-3, 4)", -12),
    ("i32", "2147483647 + 1 - 1", 2147483647),
    ("u32", "1 << 6", 64),
    ("u32", "3 << 5 >> 1", 48),
    ("u32", "8589934590 >> 3", 1073741823),
    ("u32", "4294967352 % 100", 52),
    ("u32", "-7 % 3 + 5", 4),
    ("u32", "17179869180 / 4", 4294967295),
    ("u32", "-7 / 2 + 9", 6),
    ("u32", "-(3 - 10)", 7),
    ("u32", "-5 + 12", 7),
    ("u32", "min(4294967296, 9)", 9),
    ("u32", "max(-300, 12)", 12),
    ("u32", "max(3, 5) - 1", 4),
    ("u32", "sat_sub(4294967304, 4294967295)", 9),
    ("u32", "sat_sub(3, 10)", 0),
    ("u32", "wrapping_add(4294967302, -4294967295)", 7),
    ("u32", "wrapping_sub(5, 3)", 2),
    ("u32", "wrapping_mul(-6, -7)", 42),
    ("u32", "(4294967296 & 15) + (6 | 1) + (6 ^ 3)", 12),
    ("u32", "4294967297 - 1 - 4294967286", 10),
    ("u32", "4294967295 + 1 - 1", 4294967295),
    ("u64", "1 << 6", 64),
    ("u64", "3 << 5 >> 1", 48),
    ("u64", "2199023255552 >> 3", 274877906944),
    ("u64", "1099511627833 % 100", 33),
    ("u64", "-7 % 3 + 5", 4),
    ("u64", "4398046511104 / 4", 1099511627776),
    ("u64", "-7 / 2 + 9", 6),
    ("u64", "-(3 - 10)", 7),
    ("u64", "-5 + 12", 7),
    ("u64", "min(1099511627777, 9)", 9),
    ("u64", "max(-300, 12)", 12),
    ("u64", "max(3, 5) - 1", 4),
    ("u64", "sat_sub(1099511627785, 1099511627776)", 9),
    ("u64", "sat_sub(3, 10)", 0),
    ("u64", "wrapping_add(1099511627783, -1099511627776)", 7),
    ("u64", "wrapping_sub(5, 3)", 2),
    ("u64", "wrapping_mul(-6, -7)", 42),
    ("u64", "(1099511627777 & 15) + (6 | 1) + (6 ^ 3)", 13),
    ("u64", "1099511627778 - 1 - 1099511627767", 10),
    ("u64", "9223372036854775806 + 1", 9223372036854775807),
    ("i64", "1 << 6", 64),
    ("i64", "3 << 5 >> 1", 48),
    ("i64", "2199023255552 >> 3", 274877906944),
    ("i64", "1099511627833 % 100", 33),
    ("i64", "-7 % 3 + 5", 4),
    ("i64", "4398046511104 / 4", 1099511627776),
    ("i64", "-7 / 2 + 9", 6),
    ("i64", "-(3 - 10)", 7),
    ("i64", "-5 + 12", 7),
    ("i64", "min(1099511627777, 9)", 9),
    ("i64", "max(-300, 12)", 12),
    ("i64", "max(3, 5) - 1", 4),
    ("i64", "sat_sub(1099511627785, 1099511627776)", 9),
    ("i64", "sat_sub(3, 10)", 0),
    ("i64", "wrapping_add(1099511627783, -1099511627776)", 7),
    ("i64", "wrapping_sub(5, 3)", 2),
    ("i64", "wrapping_mul(-6, -7)", 42),
    ("i64", "(1099511627777 & 15) + (6 | 1) + (6 ^ 3)", 13),
    ("i64", "1099511627778 - 1 - 1099511627767", 10),
    ("i64", "-1 << 3", -8),
    ("i64", "-7 % 3", -1),
    ("i64", "-7 / 2", -3),
    ("i64", "-9 >> 0", -9),
    ("i64", "-9 >> 63", -1),
    ("i64", "min(-4, 300)", -4),
    ("i64", "wrapping_sub(3, 5)", -2),
    ("i64", "wrapping_mul(-3, 4)", -12),
    ("i64", "9223372036854775806 + 1", 9223372036854775807),
];

#[test]
fn a_literal_expression_denotes_one_constant_in_every_position() {
    for (ty, source, value) in LIT1_VECTORS {
        let program = |v: i64| {
            [
                format!("fn f() -> i64 ens ret == {v} {{ let x: {ty} = {source}; ret x as i64; }}"),
                format!("fn g(x: {ty}) -> i64 req x == {v} {{ ret 0; }}\nfn f() -> i64 {{ ret g({source}); }}"),
                format!("struct S {{ v: {ty} }}\nfn f() -> i64 ens ret == {v} {{ let s = S {{ v: {source} }}; ret s.v as i64; }}"),
                format!("fn f() -> {ty} ens ret == {v} {{ ret {source}; }}"),
            ]
        };
        for src in program(*value) {
            assert_ok(&src);
        }
        let wrong = if *value == 0 { 1 } else { value - 1 };
        for src in program(wrong) {
            assert!(!verify_src(&src).is_empty(), "wrong value accepted:\n{src}");
        }
    }
}

#[test]
fn a_literal_that_does_not_fit_its_context_is_rejected() {
    for (ty, source) in [
        ("u8", "1 << 8"),
        ("i8", "1 << 7"),
        ("u32", "1 - 2"),
        ("u16", "65535 + 1"),
        ("i16", "-(32768 + 1)"),
        ("i32", "-4294967297 >> 1"),
        ("u64", "wrapping_sub(3, 5)"),
        ("i8", "max(3, 200)"),
        ("u8", "sat_sub(300, 1)"),
        ("u32", "-7 % 3"),
        ("i32", "1 << 63"),
    ] {
        assert_rejects(
            &format!("fn f() -> i64 {{ let x: {ty} = {source}; ret 0; }}"),
            "E_INT_OVERFLOW",
        );
        assert_rejects(
            &format!("struct S {{ v: {ty} }}\nfn f() -> S {{ ret S {{ v: {source} }}; }}"),
            "E_INT_OVERFLOW",
        );
    }
    for source in ["1 << 64", "1 >> -1"] {
        assert_rejects(
            &format!("fn f() -> i64 {{ ret {source}; }}"),
            "E_SHIFT_OVERFLOW",
        );
    }
    assert_rejects("fn f() -> i64 { ret 7 / (3 - 3); }", "E_DIV_BY_ZERO");
}

#[test]
fn typed_operands_give_a_literal_its_representation() {
    assert_ok("fn f(x: u32) -> u32 req x < 10 ens ret == x + 48 { ret x + (3 << 4); }");
    assert_ok("fn f(x: i16) -> i16 req x > 3 && x < 100 ens ret == x - 3 { ret x + -(9 / 3); }");
    assert_ok("fn f(x: u16) -> u16 ens ret <= 64 { ret min(x, 1 << 6); }");
    assert_rejects(
        "fn f(x: u16) -> u16 { ret min(x, 1 << 16); }",
        "E_INT_OVERFLOW",
    );
    assert_rejects(
        "fn f(x: i32) -> i32 { ret x & (1 << 40); }",
        "E_INT_OVERFLOW",
    );
}

const ARRAYS: &str = "struct S { v: [i32; 2] }\nstruct N { r: [[i32; 2]; 1] }\nfn wide(a: [i64; 2]) -> [i64; 2] { ret a; }\nfn narrow(a: [i32; 2]) -> i64 { ret 0; }\n";

#[test]
fn a_typed_array_flows_only_into_its_own_element_type() {
    for body in [
        "let r: [i32; 2] = wide([4, 5]);",
        "let r: [i32; 2] = [1, 2]; r = wide([4, 5]);",
        "let r = narrow(wide([4, 5]));",
        "let s = S { v: wide([4, 5]) };",
        "let s = S { v: [1, 2] }; s.v = wide([4, 5]);",
        "let r: [[i32; 2]; 1] = [wide([4, 5])];",
        "let r: [[i32; 2]; 1] = [[1, 2]]; r[0] = wide([4, 5]);",
        "let n = N { r: [wide([4, 5])] };",
        "let b: [i64; 2] = [1, 2]; let r: [i32; 2] = if true { b } else { [1, 2] };",
        "let b: [u8; 2] = [1, 2]; let r = narrow(b);",
    ] {
        assert_rejects(
            &format!("{ARRAYS}fn f() -> i64 {{ {body} ret 0; }}"),
            "E_TYPE_MISMATCH",
        );
    }
    assert_rejects(
        &format!("{ARRAYS}fn f() -> [i32; 2] {{ ret wide([4, 5]); }}"),
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn an_array_literal_takes_the_type_its_context_needs() {
    for body in [
        "let r: [i32; 2] = [4, 5]; let q = narrow(r); let p = narrow([6, 7]);",
        "let s = S { v: [1, 2] }; s.v = [3, 4];",
        "let n = N { r: [[1, 2]] }; n.r = [[3, 4]];",
        "let r: [[u8; 2]; 2] = [[1, 255], [3; 2]]; r[1] = [4, 5];",
        "let r: [i64; 2] = wide([1 << 40, -3]);",
    ] {
        assert_ok(&format!("{ARRAYS}fn f() -> i64 {{ {body} ret 0; }}"));
    }
    assert_rejects(
        &format!("{ARRAYS}fn f() -> i64 {{ let r: [[u8; 2]; 1] = [[1, 256]]; ret 0; }}"),
        "E_INT_OVERFLOW",
    );
}

#[test]
fn an_untyped_array_literal_joins_its_typed_elements() {
    let f = |body: &str| {
        format!("{ARRAYS}fn f(a: i32, b: i64, c: u8, d: u64) -> i64 {{ {body} ret 0; }}")
    };
    for body in [
        "let r = [a, b]; let q = wide(r);",
        "let r = [1, a]; let q = narrow(r);",
        "let r = [1, 2]; let q = wide(r);",
        "let r = [[a, 1], [b, 2]]; let q = wide(r[1]);",
        "let r = [[1, 2], [a, 4]]; let q = narrow(r[0]);",
        "let r = [[7; 2], [c, 255]]; let q: [u8; 2] = r[0];",
    ] {
        assert_ok(&f(body));
    }
    assert_rejects(&f("let r = [a, b]; let q = narrow(r);"), "E_TYPE_MISMATCH");
    assert_rejects(&f("let r = [a, d];"), "E_TYPE_MISMATCH");
    assert_rejects(&f("let r = [[1, 256], [c, 4]];"), "E_INT_OVERFLOW");
}

#[test]
fn f32_constants_fold_in_f32() {
    let consts = "const A: f32 = 0.7;\nconst B: f32 = 10.0;\nconst N: i64 = (A * B) as i64;\nconst C: f32 = 0.1;\nconst M: i64 = ((C + C + C) * 10.0) as i64;\nconst W: f64 = 0.7;\nconst V: i64 = (W * 10.0) as i64;\n";
    assert_ok(&format!("{consts}fn f() -> i64 ens ret == 7 {{ ret N; }}"));
    assert_ok(&format!("{consts}type Idx = i64 {{ v < N }}\nfn g(i: Idx) -> i64 {{ ret i; }}\nfn f() -> i64 {{ ret g(6); }}"));
    let sum = (0.1f32 + 0.1 + 0.1) * 10.0;
    assert_ok(&format!(
        "{consts}fn f() -> i64 ens ret == {} {{ ret M; }}",
        sum as i64
    ));
    assert_ok(&format!(
        "{consts}fn f() -> i64 ens ret == {} {{ ret V; }}",
        (0.7f64 * 10.0) as i64
    ));
}

fn diamonds(count: usize, leaf: &str) -> String {
    let mut src: String = (0..count)
        .map(|i| format!("struct S{i} {{ a: S{n}, b: S{n} }}\n", n = i + 1))
        .collect();
    src.push_str(&format!("struct S{count} {{ {leaf} }}\n"));
    src
}

#[test]
fn type_dags_are_assumed_once_per_definition() {
    for leaf in ["v: i64", "v: [u8; 4]"] {
        let types = diamonds(40, leaf);
        assert_ok(&format!("{types}fn id(s: S0) -> S0 {{ ret s; }}\nfn f(s: S0) -> i64 {{ let t = id(s); let u = t; ret 0; }}"));
    }
}

#[test]
fn a_struct_default_is_verified_once_per_definition() {
    let add = "fn add(a: i64, b: i64) -> i64 { ret wrapping_add(a, b); }\n";
    let chain: String = (0..40)
        .map(|i| {
            format!(
                "struct S{i} {{ v: i64 = add(S{n} {{ }}.v, S{n} {{ }}.v) }}\n",
                n = i + 1
            )
        })
        .collect();
    assert_ok(&format!(
        "{add}{chain}struct S40 {{ v: i64 = 1 }}\nfn f() -> i64 {{ ret 0; }}"
    ));
    let bad = "struct S { v: i64 = 1 / 0, w: i64 = 4 }\nfn f() -> i64 { let a = S { }; let b = S { }; ret 0; }";
    assert_eq!(
        verify_src(bad)
            .iter()
            .filter(|d| d.code == "E_DIV_BY_ZERO")
            .count(),
        1
    );
}

#[test]
fn every_use_of_a_default_knows_its_facts() {
    let src = "fn three() -> i64 ens ret == 3 { ret 3; }\nfn any() -> i64 ens ret >= 0 { ret 1; }\nstruct S { w: i64 = three(), z: i64 = any() }\nstruct T { s: S = S { }, k: i64 = 5 }\n";
    assert_ok(&format!(
        "{src}fn f() -> i64 ens ret == 8 {{ let a = T {{ }}; ret a.s.w + a.k; }}"
    ));
    assert_ok(&format!("{src}fn f() -> i64 ens ret == 6 {{ let a = S {{ }}; let b = S {{ z: 1 }}; ret a.w + b.w; }}"));
    assert_ok(&format!(
        "{src}fn f() -> i64 ens ret >= 0 {{ let a = S {{ }}; ret a.z; }}"
    ));
    assert_rejects(&format!("{src}fn f() -> i64 ens ret == 0 {{ let a = S {{ }}; let b = S {{ }}; if a.z == b.z {{ ret 0; }} ret 1; }}"), "E_POSTCOND_FAIL");
}

#[test]
fn an_operator_chain_costs_linear_work() {
    for op in ["|", "&", "^"] {
        let chain = vec!["x"; 401].join(&format!(" {op} "));
        assert_ok(&format!(
            "fn f(x: i64) -> i64 req x == 0 ens ret >= 0 {{ let r: i64 = {chain}; ret r; }}"
        ));
    }
    assert_ok(&format!(
        "fn f(x: i64) -> i64 req x == 0 ens ret == 0 {{ ret {}; }}",
        vec!["x"; 201].join(" + ")
    ));
    assert_ok(&format!(
        "fn f(x: i64) -> i64 req x == 0 ens ret == 0 {{ ret x{}; }}",
        " << 1".repeat(201)
    ));
    assert_ok(&format!(
        "fn f(x: i64) -> i64 req x > 0 ens ret >= 0 {{ ret x{}; }}",
        " >> 1".repeat(101)
    ));
}

fn nested(depth: usize, leaf: &str, wrap: impl Fn(&str) -> String) -> String {
    (0..depth).fold(leaf.to_string(), |inner, _| wrap(&inner))
}

#[test]
fn the_deepest_programs_the_parser_accepts_are_verified() {
    let parses = |src: &str| {
        Parser::new(tokenize(src).expect("tokenize"))
            .parse_program()
            .is_ok()
    };
    let id = "fn id(a: i64) -> i64 { ret a; }\n";
    let value = |e: String| {
        format!("{id}struct P {{ v: i64 }}\nenum O {{ S(i64), N }}\nfn f(x: i64, b: bool, o: O) -> i64 {{ ret {e}; }}")
    };
    let truth = |e: String| format!("fn f(b: bool, c: bool) -> bool {{ ret {e}; }}");
    let body = |s: String| {
        format!("enum O {{ S(i64), N }}\nfn f(b: bool, o: O) -> i64 eff {{ diverge }} {{ let r: i64 = 0; {s} ret r; }}")
    };
    let shapes: Vec<Box<dyn Fn(usize) -> String>> = vec![
        Box::new(move |n| value(nested(n, "x", |e| format!("id({e})")))),
        Box::new(move |n| value(nested(n, "x", |e| format!("wrapping_add({e}, 1)")))),
        Box::new(move |n| value(nested(n, "x", |e| format!("(1 ^ {e})")))),
        Box::new(move |n| value(nested(n, "x", |e| format!("if b {{ {e} }} else {{ 1 }}")))),
        Box::new(move |n| {
            value(nested(n, "x", |e| {
                format!("match o {{ O::S(k) => {{ {e} }} O::N => {{ 1 }} }}")
            }))
        }),
        Box::new(move |n| value(nested(n, "x", |e| format!("[{e}][0]")))),
        Box::new(move |n| value(nested(n, "x", |e| format!("P {{ v: {e} }}.v")))),
        Box::new(move |n| truth(nested(n, "b", |e| format!("(c && {e})")))),
        Box::new(move |n| truth(nested(n, "b", |e| format!("!({e})")))),
        Box::new(move |n| body(nested(n, "r = 1;", |s| format!("if b {{ {s} }}")))),
        Box::new(move |n| body(nested(n, "r = 1;", |s| format!("while b {{ {s} break; }}")))),
        Box::new(move |n| {
            body(nested(n, "r = 1;", |s| {
                format!("match o {{ O::S(k) => {{ {s} }} O::N => {{ r = 2; }} }}")
            }))
        }),
    ];
    for shape in shapes {
        let deepest = (1..=64)
            .rev()
            .find(|n| parses(&shape(*n)))
            .expect("a depth that parses");
        assert!(deepest >= 12, "{}", shape(deepest));
        assert_ok(&shape(deepest));
    }
    let index = |n: usize| {
        format!(
            "fn f(a: [i64; 1]) -> i64 {{ ret {}; }}",
            nested(n, "0", |e| format!("a[{e}]"))
        )
    };
    let deepest = (1..=64)
        .rev()
        .find(|n| parses(&index(*n)))
        .expect("a depth that parses");
    assert_rejects(&index(deepest), "E_BOUNDS_UNPROVEN");
}

#[test]
fn facts_far_apart_still_meet_in_a_proof() {
    let noise: String = (0..200).map(|i| format!("let n{i}: i64 = {i}; ")).collect();
    let head = "enum O { S(i64), N }\nfn pick(a: i64) -> O { ret O::S(a); }\n";
    assert_ok(&format!("{head}fn f(p: i64, x: i64, y: i64) -> i64 req x == y + 1 ens ret == 1 {{ {noise} ret x - y; }}"));
    assert_ok(&format!("{head}fn need(o: O) -> i64 req o == O::S(4) {{ ret 0; }}\nfn f(p: i64, o: O) -> i64 {{ let q = o; {noise} if o == O::S(4) {{ ret need(q); }} ret 0; }}"));
    assert_rejects(&format!("{head}fn f(p: i64, x: i64, y: i64) -> i64 req x > y ens ret == 1 {{ {noise} ret x - y; }}"), "E_PROOF_UNKNOWN");
}

#[test]
fn sequential_branches_do_not_copy_the_whole_state() {
    let src = format!(
        "fn f() -> i64 {{ let s: i64 = 0; for i in 0..=3 inv s == 0 {{ {} }} ret s; }}",
        "if i == 9 { break; } ".repeat(1200)
    );
    assert_ok(&src);
}

#[test]
fn diagnostics_speak_in_source_names() {
    let sources = [
        "fn f(n: i64) -> i64 { let s: i64 = 0; for i in 0..=n { s = s + i; } ret s; }",
        "fn f(n: i64) -> i64 { let s: i64 = 0; for i in 0..n inv s == i { s = s + 2; } ret s; }",
        "fn f(n: i64) -> i64 { let s: i64 = 1; for i in 0..=n inv s == 0 { if i == 3 { break; } } ret s; }",
        "fn g(a: i64) -> i64 { ret a; }\nfn f(n: i64) -> i64 { ret g(1) + (if n > 3 { g(n) } else { g(2) }) + 1; }",
        "fn f(a: [i64; 4], n: i64) -> i64 { let s: i64 = 0; for i in 0..n { s = a[i]; } ret s; }",
    ];
    for src in sources {
        let diags = verify_src(src);
        assert!(!diags.is_empty(), "{src}");
        for d in &diags {
            let witness: Vec<&String> = d.counterexample.iter().flat_map(|w| w.keys()).collect();
            let shown = format!(
                "{} {:?} {:?} {:?} {:?} {}",
                d.message, d.violated_contract, witness, d.known, d.missing, d.repair_hint
            );
            assert!(!shown.contains("__"), "{shown}");
            assert!(!shown.contains("before `while`"), "{shown}");
        }
    }
    let range = verify_src(sources[4]);
    assert!(
        range.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"),
        "{range:#?}"
    );
}
