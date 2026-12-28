use crate::{Diagnostic, Verifier};
use word_ast::ast::*;
use word_hash::ProofCache;
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

fn parse(src: &str) -> Program {
    let tokens = tokenize(src).expect("tokenize");
    Parser::new(tokens)
        .parse_program()
        .unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

fn run(program: &Program) -> Vec<Diagnostic> {
    let dir = std::env::temp_dir().join(format!("word_verify_p3b_unused_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let program = word_mono::monomorphize_program(program).expect("mono");
    Verifier::new(&program)
        .verify_program(&mut cache, false)
        .diagnostics
}

fn summary(d: &[Diagnostic]) -> Vec<(&'static str, &str, usize, &str)> {
    d.iter()
        .map(|x| (x.code, x.function.as_str(), x.line, x.message.as_str()))
        .collect()
}

fn check_ok(program: &Program, src: &str) {
    let d = run(program);
    assert!(
        d.is_empty(),
        "expected a proof for:\n{}\ngot {:#?}",
        src,
        summary(&d)
    );
}

fn check_rejects(program: &Program, src: &str, code: &str) {
    let d = run(program);
    assert!(
        d.iter().any(|x| x.code == code),
        "expected {} for:\n{}\ngot {:#?}",
        code,
        src,
        summary(&d)
    );
}

fn ok(src: &str) {
    check_ok(&parse(src), src);
}

fn rejects(src: &str, code: &str) {
    check_rejects(&parse(src), src, code);
}

#[test]
fn old_struct_equality_uses_entry_fields_across_calls() {
    ok(r#"
        struct Pair { x: i64, y: bool }
        struct State { data: Pair }
        fn keep(inout p: Pair) ens p == old(p) {}
        fn relay(inout state: State) ens old(state.data) == state.data {
            keep(state.data);
        }
        fn flip(inout p: Pair) ens p != old(p) { p.y = !p.y; }
    "#);
    ok(r#"
        struct Cell { x: i64 }
        iface Keep { fn keep(inout self) -> i64 ens self == old(self); }
        impl Keep for Cell {
            fn keep(inout self) -> i64 ens old(self) == self { ret 0; }
        }
    "#);
    rejects(
        "struct P { x: i64 } fn f(inout p: P) ens p == old(p) { p.x = 1; }",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "struct P { x: i64 } fn f(inout p: P) ens p != old(p) {}",
        "E_POSTCOND_FAIL",
    );
    rejects(
        "struct P { x: i64 } fn f(inout p: P) ens old(p) + 1 == 2 {}",
        "E_OLD_POSITION",
    );
}

const CONTAINERS: &str = r#"
pub opaque struct RawBuf<T> { ptr: i64, cap: i64, init: i64 }
inv init >= 0 && init <= cap && cap <= 268435456

drop RawBuf<T>(self) eff { mem, raw_mem } {
    let stride = mem.size_of::<T>();
    let i = self.init;
    while i > 0 inv i >= 0 && i <= self.init dec i {
        i = i - 1;
        let element = mem.take::<T>(self.ptr, i * stride);
    }
    if self.cap > 0 { mem.free(self.ptr, self.cap * stride); }
}

pub fn rawbuf_new<T>() -> RawBuf<T> ens ret.init == 0 && ret.cap == 0 {
    ret RawBuf { ptr: 0, cap: 0, init: 0 };
}

pub fn rawbuf_reserve<T>(inout b: RawBuf<T>, need: i64)
    ens b.cap >= need && b.init == old(b.init) && b.cap >= old(b.cap)
    eff { mem, raw_mem }
{
    if need <= b.cap { ret; }
    let stride = mem.size_of::<T>();
    let max = 268435456 / stride;
    if need > max { rt.trap(); }
    let grown = b.cap * 2;
    if grown < need { grown = need; }
    if grown > max { grown = max; }
    let fresh = mem.alloc(grown * stride);
    if b.init > 0 { mem.move_bytes(fresh, 0, b.ptr, 0, b.init * stride); }
    if b.cap > 0 { mem.free(b.ptr, b.cap * stride); }
    b.ptr = fresh;
    b.cap = grown;
}

pub fn rawbuf_push<T>(inout b: RawBuf<T>, own v: T)
    ens b.init == old(b.init) + 1
    eff { mem, raw_mem }
{
    rawbuf_reserve(b, b.init + 1);
    mem.put::<T>(b.ptr, b.init * mem.size_of::<T>(), v);
    b.init = b.init + 1;
}

pub fn rawbuf_pop<T>(inout b: RawBuf<T>) -> T
    req b.init > 0
    ens b.init == old(b.init) - 1 && b.cap == old(b.cap)
    eff { mem, raw_mem }
{
    b.init = b.init - 1;
    ret mem.take::<T>(b.ptr, b.init * mem.size_of::<T>());
}

pub fn rawbuf_get<T>(view b: RawBuf<T>, i: i64) -> T
    req i >= 0 && i < b.init
    eff { mem, raw_mem }
{
    ret mem.copy::<T>(b.ptr, i * mem.size_of::<T>());
}

pub fn rawbuf_at<T>(view b: RawBuf<T>, i: i64) -> view T
    req i >= 0 && i < b.init
    eff { mem, raw_mem }
{
    ret mem.place::<T>(b.ptr, i * mem.size_of::<T>());
}

pub fn rawbuf_at_mut<T>(inout b: RawBuf<T>, i: i64) -> inout T
    req i >= 0 && i < b.init
    eff { mem, raw_mem }
{
    ret mem.place::<T>(b.ptr, i * mem.size_of::<T>());
}

pub fn rawbuf_slice<T>(view b: RawBuf<T>, from: i64, len: i64) -> Slice<T>
    req from >= 0 && len >= 0 && from <= b.init && len <= b.init - from
    ens ret.len == len
    eff { mem, raw_mem }
{
    ret mem.slice::<T>(b.ptr, from * mem.size_of::<T>(), len);
}

pub opaque struct Vec<T> { buf: RawBuf<T> }
model len: i64 = buf.init

pub fn vec_new<T>() -> Vec<T> ens ret.buf.init == 0 {
    ret Vec { buf: rawbuf_new::<T>() };
}

pub fn vec_len<T>(view v: Vec<T>) -> i64 ens ret == v.buf.init {
    ret v.buf.init;
}

pub fn vec_push<T>(inout v: Vec<T>, own x: T)
    ens v.buf.init == old(v.buf.init) + 1
    eff { mem, raw_mem }
{
    rawbuf_push(v.buf, x);
}

pub fn vec_pop_last<T>(inout v: Vec<T>) -> T
    req v.buf.init > 0
    ens v.buf.init == old(v.buf.init) - 1
    eff { mem, raw_mem }
{
    ret rawbuf_pop(v.buf);
}

pub fn vec_get<T>(view v: Vec<T>, i: i64) -> T
    req i >= 0 && i < v.buf.init
    eff { mem, raw_mem }
{
    ret rawbuf_get(v.buf, i);
}

pub fn vec_at<T>(view v: Vec<T>, i: i64) -> view T
    req i >= 0 && i < v.buf.init
    eff { mem, raw_mem }
{
    ret rawbuf_at(v.buf, i);
}

pub fn vec_at_mut<T>(inout v: Vec<T>, i: i64) -> inout T
    req i >= 0 && i < v.buf.init
    eff { mem, raw_mem }
{
    ret rawbuf_at_mut(v.buf, i);
}

pub fn vec_as_slice<T>(view v: Vec<T>) -> Slice<T>
    ens ret.len == v.buf.init
    eff { mem, raw_mem }
{
    ret rawbuf_slice(v.buf, 0, v.buf.init);
}
"#;

const HELPERS: &str = r#"
struct Item { a: i64, b: i64 }
fn bump(inout x: Item) { x.a = 1; }
fn peek(view x: Item) -> i64 { ret x.a }
fn two(inout x: Item, view y: Item) {}
fn swap_items(inout x: Item, inout y: Item) {}
fn mix(inout x: Item, n: i64) {}
fn mix_first(n: i64, inout x: Item) {}
fn item() -> Item { ret Item { a: 1, b: 2 } }
"#;

fn containers(app: &str) -> (Program, String) {
    let lib_lines = CONTAINERS.lines().count();
    let src = format!("{CONTAINERS}\n{HELPERS}\n{app}");
    let mut p = parse(&src);
    let owner = |line: usize| if line <= lib_lines { "coll" } else { "app" }.to_string();
    for s in &mut p.structs {
        s.crate_name = owner(s.span.line);
    }
    for f in &mut p.functions {
        f.crate_name = owner(f.span.line);
        f.is_pub = true;
    }
    for d in &mut p.drops {
        d.crate_name = owner(d.span.line);
    }
    (p, app.to_string())
}

const FX: &str = "eff { mem, raw_mem }";

fn app_ok(app: &str) {
    let (p, src) = containers(app);
    check_ok(&p, &src);
}

fn app_rejects(app: &str, code: &str) {
    let (p, src) = containers(app);
    check_rejects(&p, &src, code);
}

fn in_main(body: &str) -> String {
    format!("fn use_vec() {FX} {{ let v = vec_new::<Item>(); vec_push(v, item()); let w = vec_new::<Item>(); vec_push(w, item()); {body} }}")
}

#[test]
fn containers_verify_from_another_crate() {
    app_ok("fn nothing() {}");
    app_ok(&format!(
        "fn use_vec() -> i64 {FX} {{
            let v = vec_new::<i64>();
            vec_push(v, 1);
            vec_push(v, 2);
            let x = vec_get(v, 1);
            let y = vec_get(v, vec_len(v) - 1);
            let z = vec_pop_last(v);
            ret vec_get(v, 0)
        }}"
    ));
    app_ok(&format!(
        "fn total(view v: Vec<i64>) -> i64 {FX} {{
            let i = 0;
            let last = 0;
            while i < vec_len(v) {{ last = vec_get(v, i); i = i + 1; }}
            ret last
        }}
        fn use_it() {FX} {{ let v = vec_new::<i64>(); vec_push(v, 1); let t = total(v); }}"
    ));
    app_ok(&format!(
        "fn walk(inout v: Vec<Item>) {FX} {{
            let i = 0;
            while i < vec_len(v) inv i >= 0 dec vec_len(v) - i {{
                bump(vec_at_mut(v, i));
                let seen = peek(vec_at(v, i)) ;
                let a = vec_at(v, i).a;
                i = i + 1;
            }}
        }}
        fn touch(inout v: Vec<Item>, i: i64) req i >= 0 {FX} {{
            let n = vec_len(v);
            if i < n {{ bump(vec_at_mut(v, i)); let g = peek(vec_at(v, i)); }}
        }}"
    ));
    app_ok(&in_main("swap_items(vec_at_mut(v, 0), vec_at_mut(w, 0)); let s = peek(vec_at(v, 0)); let r = peek(vec_at(w, 0));"));
    app_ok(&in_main("two(vec_at_mut(v, 0), vec_at(w, 0)); mix(vec_at_mut(v, 0), vec_at(w, 0).a); mix(vec_at_mut(v, vec_len(v) - 1), 2);"));
    app_ok(&format!(
        "fn count(view s: Slice<i64>) -> i64 {{ ret slice.len(s) }}
        fn items(view v: Vec<i64>) -> Slice<i64> {FX} {{ ret vec_as_slice(v) }}
        fn use_it() -> i64 {FX} {{ let v = vec_new::<i64>(); vec_push(v, 3); let a = count(items(v)); ret count(vec_as_slice(v)) }}"
    ));
    app_ok(&format!(
        "fn nested() {FX} {{
            let v = vec_new::<Vec<i64>>();
            vec_push(v, vec_new::<i64>());
            vec_push(vec_at_mut(v, 0), 4);
            let n = vec_len(vec_at(v, 0));
        }}"
    ));
}

#[test]
fn projections_are_scoped_and_cannot_be_stored_in_containers() {
    app_ok(&in_main("let x = vec_at(v, 0); let n = peek(x);"));
    app_rejects(
        &in_main("let x = vec_at(v, 0); vec_push(v, item()); let n = peek(x);"),
        "E_ALIAS_CONFLICT",
    );
    let cases = [
        "let x = 0; x = vec_at(v, 0).a; let y = item(); y = vec_at(v, 0);",
        "let y = item(); vec_push(v, vec_at(w, 0));",
        "vec_at(v, 0);",
        "match vec_at(v, 0) { _ => {} }",
        "let y = [vec_at(v, 0)];",
        "let y = mem.place::<i64>(0, 0);",
        "bump(vec_at(v, 0));",
        "mix(vec_at_mut(v, 0), vec_at(w, 0));",
    ];
    for body in cases {
        app_rejects(&in_main(body), "E_STACK_ESCAPE");
    }
    app_rejects(
        &format!(
            "struct Hold {{ i: Item }} {}",
            in_main("let h = Hold { i: vec_at(v, 0) };")
        ),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!(
            "enum E {{ K(Item), N }} {}",
            in_main("let h = E::K(vec_at(v, 0));")
        ),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!(
            "fn set(inout x: i64) {{ x = 3 }} {}",
            in_main("set(vec_at_mut(v, 0).a);")
        ),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!("fn f(view v: Vec<Item>) -> Item {FX} {{ ret vec_at(v, 0) }}"),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!("fn f() {FX} {{ let x = peek(vec_at(vec_new::<Item>(), 0)); }}"),
        "E_STACK_ESCAPE",
    );
}

#[test]
fn projection_definitions_only_borrow_from_borrowed_parameters() {
    let bad = [
        "fn p(own v: Vec<Item>) -> view Item eff { mem, raw_mem } req v.len > 0 { ret vec_at(v, 0) }",
        "fn p() -> view Item eff { mem, raw_mem } { let v = vec_new::<Item>(); vec_push(v, item()); ret vec_at(v, 0) }",
        "struct P { x: i64 } fn p(s: P) -> view i64 { ret s.x }",
        "struct P { x: i64 } fn p(view s: P) -> view i64 { let t = P { x: 1 }; ret t.x }",
        "struct P { x: i64 } fn p(view s: P) -> view i64 { let s = P { x: 1 }; ret s.x }",
        "struct P { x: i64 } fn p(view s: P) -> inout i64 { ret s.x }",
        "struct P { x: i64{0..8} } fn p(inout s: P) -> inout i64 { ret s.x }",
        "struct P { x: u8 } fn p(view s: P) -> view i64 { ret s.x }",
        "struct P { x: i64 } fn mk() -> P { ret P { x: 1 } } fn p(view s: P) -> view i64 { ret mk().x }",
        "fn p(view v: Vec<Item>) -> inout Item eff { mem, raw_mem } req v.len > 0 { ret vec_at_mut(v, 0) }",
        "fn p(n: i64) -> view i64 eff { mem, raw_mem } { let q = mem.alloc(8); ret mem.place::<i64>(q, 0) }",
        "fn p(view s: Slice<u8>) -> view Slice<u8> { ret s }",
    ];
    for src in bad {
        app_rejects(src, "E_STACK_ESCAPE");
    }
    app_rejects(
        "struct P { x: i64 } fn p(inout s: P) -> view i64 { s.x = 2; ret s.x }",
        "E_VIEW_MUTATE",
    );
    app_rejects(
        "fn p(inout v: Vec<Item>) -> inout Item eff { mem, raw_mem } req v.len > 0 { let x = vec_pop_last(v); vec_push(v, x); ret vec_at_mut(v, 0) }",
        "E_VIEW_MUTATE",
    );
    app_ok(&format!(
        "struct P {{ x: i64, q: i64 }}
        fn field(view s: P) -> view i64 {{ ret s.x }}
        fn field_mut(inout s: P) -> inout i64 {{ ret s.x }}
        fn first(view v: Vec<Item>) -> view Item req v.len > 0 {FX} {{ ret vec_at(v, 0) }}
        fn first_mut(inout v: Vec<Item>) -> inout Item req v.len > 0 {FX} {{ ret vec_at_mut(v, 0) }}
        fn show(view n: i64) {{}}
        fn use_it() {FX} {{ let s = P {{ x: 1, q: 2 }}; show(field(s)); let v = vec_new::<Item>(); vec_push(v, item()); bump(first_mut(v)); let a = peek(first(v)); }}"
    ));
}

#[test]
fn projections_of_one_container_do_not_alias() {
    let cases = [
        "swap_items(vec_at_mut(v, 0), vec_at_mut(v, 0));",
        "two(vec_at_mut(v, 0), vec_at(v, 0));",
        "mix(vec_at_mut(v, 0), vec_pop_last(v).a);",
        "mix_first(vec_pop_last(v).a, vec_at_mut(v, 0));",
    ];
    for body in cases {
        app_rejects(&in_main(body), "E_ALIAS_CONFLICT");
    }
    app_rejects(
        &format!(
            "fn g(view x: Item, own v: Vec<Item>) {{}} {}",
            in_main("g(vec_at(v, 0), v);")
        ),
        "E_ALIAS_CONFLICT",
    );
    app_rejects(
        &format!(
            "fn g(view x: Item, inout v: Vec<Item>) {{}} {}",
            in_main("g(vec_at(v, 0), v);")
        ),
        "E_ALIAS_CONFLICT",
    );
    app_rejects(
        &format!(
            "fn g(inout x: Item, view v: Vec<Item>) {{}} {}",
            in_main("g(vec_at_mut(v, 0), v);")
        ),
        "E_ALIAS_CONFLICT",
    );
    app_rejects(
        &format!(
            "fn push_one(inout v: Vec<Item>) -> i64 {FX} {{ vec_push(v, item()); ret 0 }} fn g(view x: Item, n: i64) {{}} {}",
            in_main("g(vec_at(v, 0), push_one(v));")
        ),
        "E_ALIAS_CONFLICT",
    );
    app_rejects(
        &format!(
            "fn g(view s: Slice<Item>, inout x: Item) {{}} {}",
            in_main("g(vec_as_slice(v), vec_at_mut(v, 0));")
        ),
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn projection_preconditions_and_element_facts() {
    app_rejects(
        &format!("fn f(view v: Vec<Item>) {FX} {{ let x = peek(vec_at(v, 0)); }}"),
        "E_PRECOND_FAIL",
    );
    app_rejects(
        &format!("fn f(view v: Vec<i64>, i: i64) -> i64 {FX} {{ if i < vec_len(v) {{ ret vec_get(v, i) }} ret 0 }}"),
        "E_PRECOND_FAIL",
    );
    app_rejects(
        &format!("fn f(inout v: Vec<i64>) {FX} {{ if vec_len(v) > 0 {{ let a = vec_pop_last(v); let b = vec_pop_last(v); }} }}"),
        "E_PRECOND_FAIL",
    );
    app_rejects(
        &format!(
            "fn f(view v: Vec<Item>) -> i64 req v.len > 0 {FX} {{ ret 100 / vec_at(v, 0).a }}"
        ),
        "E_DIV_BY_ZERO",
    );
    app_ok(&format!("fn get(view s: Slice<i64>) {{}} fn f() {FX} {{ let v = vec_new::<i64>(); let s = vec_as_slice(v); get(s); }}"));
    app_rejects(
        &format!(
            "fn f() {FX} {{ let v = vec_new::<i64>(); let s = vec_as_slice(v); vec_push(v, 2); slice.len(s); }}"
        ),
        "E_ALIAS_CONFLICT",
    );
    app_rejects(
        &format!("fn f(own v: Vec<i64>) -> Slice<i64> {FX} {{ ret vec_as_slice(v) }}"),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!("fn f() -> Slice<i64> {FX} {{ let v = vec_new::<i64>(); ret vec_as_slice(v) }}"),
        "E_STACK_ESCAPE",
    );
    app_rejects(
        &format!("fn put(inout s: Slice<i64>) {{ }} fn f(view v: Vec<i64>) {FX} {{ put(vec_as_slice(v)) }}"),
        "E_VIEW_MUTATE",
    );
    app_rejects(
        &format!(
            "fn put(inout s: Slice<i64>) {{ }} fn get(view v: Vec<i64>) -> Slice<i64> {FX} {{ ret vec_as_slice(v) }} fn f(inout v: Vec<i64>) {FX} {{ put(get(v)) }}"
        ),
        "E_VIEW_MUTATE",
    );
}

const RANGE: &str = "opaque struct Range { lo: i64, hi: i64 } inv lo >= 0 && lo <= hi && hi <= 100";

#[test]
fn type_invariants_are_proven_eagerly() {
    let bad = [
        "fn f() { let r = Range { lo: 2, hi: 1 } }",
        "fn f(n: i64) { let r = Range { lo: 0, hi: n } }",
        "fn f(inout r: Range) { r.hi = 101 }",
        "fn f(inout r: Range) { r.hi = 0; r.lo = 0 }",
        "fn f(inout r: Range) { r.lo = 0; r.hi = 0; r.lo = 1; r.hi = 1 }",
        "fn z(inout x: i64) { x = 500 } fn f(inout r: Range) { z(r.hi) }",
        "fn z(inout x: i64) ens x == 500 { x = 500 } fn f(inout r: Range) { z(r.hi); r.hi = 1; r.lo = 0 }",
        "fn z(inout x: i64) { x = 500 } fn f() { let r = Range { lo: 0, hi: 1 }; z(r.lo) }",
        "fn f(inout r: Range, c: bool) { if c { r.lo = 50 } }",
        "fn f(inout r: Range) { let i = 0; while i < 3 inv i >= 0 dec 3 - i { r.lo = r.lo + 1; i = i + 1 } }",
        "fn f(inout r: Range) { r.lo = r.hi + 1; ret; }",
        "opaque struct W { r: Range, n: i64 } inv n <= r.lo fn f(inout w: W) req w.n == 0 { w.n = w.r.lo; w.r = Range { lo: 0, hi: 0 }; w.n = 1 }",
        "opaque struct W { r: Range, n: i64 } inv n <= r.lo fn z(inout r: Range) { r.lo = 0 } fn f(inout w: W) { z(w.r) }",
        "opaque struct W { r: Range, n: i64 } inv n <= r.lo fn z(inout x: i64) { x = 0 } fn f(inout w: W) { z(w.r.lo) }",
        "struct W { r: Range } fn z(inout x: i64) { x = 0 - 1 } fn f(inout w: W) { z(w.r.lo) }",
        "enum E { K(Range), N } fn f(e: E) { match e { E::K(r) => { r.lo = 0 - 1 }, E::N => {} } }",
    ];
    for body in bad {
        rejects(&format!("{RANGE} {body}"), "E_TYPE_INV");
    }
    let good = [
        "fn f() -> i64 { let r = Range { lo: 1, hi: 2 }; ret 100 / (r.hi + 1) }",
        "fn f(view r: Range) -> i64 ens ret >= 0 && ret <= 100 { ret r.hi - r.lo }",
        "fn f(inout r: Range) { r.lo = 0; r.hi = 100; r.lo = 100 }",
        "fn z(inout x: i64) ens x == 100 { x = 100 } fn f(inout r: Range) { z(r.hi) }",
        "fn z(inout r: Range) { r.lo = 0 } fn f(inout r: Range) -> i64 ens ret >= 0 { z(r); ret r.hi - r.lo }",
        "fn f(inout r: Range) -> i64 ens ret >= 0 { let i = 0; while i < 3 inv i >= 0 dec 3 - i { if r.lo < r.hi { r.lo = r.lo + 1 } i = i + 1 } ret r.hi - r.lo }",
        "fn f(inout r: Range, c: bool) -> i64 ens ret >= 0 { if c { r.lo = 0 } else { r.lo = r.hi } ret r.hi - r.lo }",
        "fn mk() -> Range { ret Range { lo: 3, hi: 4 } } fn f() -> i64 ens ret >= 0 { let r = mk(); ret r.hi - r.lo }",
        "enum E { K(Range), N } fn f(e: E) -> i64 ens ret >= 0 { match e { E::K(r) => { ret r.hi - r.lo }, E::N => {} } ret 0 }",
        "struct W { r: Range } fn f(w: W) -> i64 ens ret >= 0 { ret w.r.hi - w.r.lo }",
        "fn f(view s: Slice<Range>) -> i64 req s.len > 0 { let r = s[0]; ret 100 / (r.hi - r.lo + 1) }",
    ];
    for body in good {
        ok(&format!("{RANGE} {body}"));
    }
}

#[test]
fn invariant_edges_fail_closed() {
    rejects(
        "opaque struct S { a: i64, b: i64 } inv a * b >= 0 fn f() {}",
        "E_CONTRACT_UNDECIDABLE",
    );
    rejects(
        "opaque struct S { a: i64 } inv other >= 0 fn f() {}",
        "E_CONTRACT_UNDECIDABLE",
    );
    rejects(
        &format!("{RANGE} extern \"C\" {{ fn get() -> Range; }} fn f() {{}}"),
        "E_TYPE_INV",
    );
    ok("opaque struct S { on: bool, n: i64 } inv !on || n > 0 fn f(s: S) -> i64 { if s.on == true { ret 10 / s.n } ret 0 }");
    rejects("opaque struct S { on: bool, n: i64 } inv !on || n > 0 fn f() { let s = S { on: true, n: 0 } }", "E_TYPE_INV");
    rejects("const LIMIT: i64 = 4; opaque struct S { n: i64 } inv n <= LIMIT fn f() { let LIMIT = 100; let s = S { n: LIMIT } }", "E_TYPE_INV");
}

#[test]
fn contract_calls_expand_only_pure_definitions() {
    let len = "struct V { n: i64 } fn len(view v: V) -> i64 ens ret == v.n { ret v.n }";
    ok(&format!("{len} fn f(view v: V, i: i64) -> i64 req i >= 0 {{ if i < len(v) {{ ret len(v) - i }} ret 0 }}"));
    rejects(
        &format!("{len} fn shrink(inout v: V) {{ v.n = 0 }} fn f(inout v: V) req v.n == 5 {{ let i = 0; while i < len(v) inv i == 0 dec 5 - i {{ shrink(v); i = i + 1 }} }}"),
        "E_LOOP_INV_PRESERVE",
    );
    rejects(
        "fn a() -> i64 ens ret == a() { ret 1 }",
        "E_CONTRACT_UNDECIDABLE",
    );
    rejects(
        "fn half(x: i64) -> i64 req x > 0 ens ret == x { ret x } fn f(x: i64) req x > half(0) {}",
        "E_CONTRACT_UNDECIDABLE",
    );
}

fn threads(body: &str) -> String {
    format!("fn work(x: i64) -> i64 {{ ret x }} {body}")
}

const TFX: &str = "eff { thread, mem }";

#[test]
fn borrowed_handle_calls_preserve_a_live_owner() {
    let file = "fn pass(own f: File@Open) -> File@Open { ret f; }";
    let socket = "fn pass(own s: TcpStream@Open) -> TcpStream@Open { ret s; }";
    rejects(
        &format!(
            "{file} fn f(own h: File@Open) -> i64 eff {{ fs }} {{ ret fs.seek(pass(h), 0, 0); }}"
        ),
        "E_RESOURCE_LEAK",
    );
    for op in ["poll_readable", "set_read_timeout", "set_write_timeout"] {
        rejects(
            &format!("{socket} fn f(own h: TcpStream@Open) -> i64 eff {{ net }} {{ ret net.{op}(pass(h), 0); }}"),
            "E_RESOURCE_LEAK",
        );
    }
    rejects(
        "fn see(view r: FileResult) {} fn f() eff { fs } { see(fs.open(\"data\", 0, 0)); }",
        "E_RESOURCE_LEAK",
    );
    ok(&format!("{file} fn f(own h: File@Open) -> i64 eff {{ fs }} {{ let moved = pass(h); let pos = fs.seek(moved, 0, 0); ret fs.close(moved); }}"));
    ok(&format!(
        "{socket} fn f(own h: TcpStream@Open) -> i64 eff {{ net }} {{ ret net.close(pass(h)); }}"
    ));
}

#[test]
fn linear_inout_does_not_transfer_ownership() {
    rejects(
        "fn f(inout h: File@Open) -> i64 eff { fs } { ret fs.close(h); }",
        "E_VIEW_MOVE",
    );
    rejects(
        "fn f(inout h: Thread@Running) -> Thread@Running { ret h; }",
        "E_RETURN_VIEW",
    );
    rejects(
        "fn f(inout h: Thread@Running) -> i64 eff { thread } { let t = h; ret thread.join(t); }",
        "E_VIEW_MOVE",
    );
    rejects(
        "struct Job { t: Thread@Running } drop Job(self) eff { thread } { let n = thread.join(self.t); } fn f(inout h: Thread@Running) -> Job { ret Job { t: h }; }",
        "E_VIEW_MOVE",
    );
}

#[test]
fn threads_are_joined_exactly_once() {
    ok(&threads(&format!(
        "fn f() -> i64 {TFX} {{ let t = thread.spawn(work, 1); ret thread.join(t) }}"
    )));
    ok(&threads(&format!(
        "fn f() {TFX} {{ let a = thread.spawn(work, 1); let b = a; let x = thread.join(b); }}"
    )));
    ok(&threads(&format!("fn f(c: bool) {TFX} {{ let t = thread.spawn(work, 1); if c {{ let x = thread.join(t); }} else {{ let y = thread.join(t); }} }}")));
    ok(&threads(&format!("fn done(own t: Thread@Running) -> i64 eff {{ thread }} {{ ret thread.join(t) }} fn f() {TFX} {{ let x = done(thread.spawn(work, 1)); }}")));
    let leaks = [
        "let t = thread.spawn(work, 1);",
        "thread.spawn(work, 1);",
        "let t = thread.spawn(work, 1); if c { let x = thread.join(t); ret; }",
        "let t = thread.spawn(work, 1); t = thread.spawn(work, 2); let x = thread.join(t);",
        "let t = thread.spawn(work, 1); let t = thread.spawn(work, 2); let x = thread.join(t);",
        "let i = 0; while i < 3 inv i >= 0 dec 3 - i { let t = thread.spawn(work, i); i = i + 1 }",
        "if c { let t = thread.spawn(work, 1); }",
    ];
    for body in leaks {
        rejects(
            &threads(&format!("fn f(c: bool) {TFX} {{ {body} }}")),
            "E_RESOURCE_LEAK",
        );
    }
    rejects(
        &threads(&format!(
            "fn peek(view t: Thread@Running) {{}} fn f() {TFX} {{ peek(thread.spawn(work, 1)) }}"
        )),
        "E_RESOURCE_LEAK",
    );
    rejects(
        &threads(&format!(
            "fn f() {TFX} {{ let a = [thread.spawn(work, 1)]; }}"
        )),
        "E_RESOURCE_LEAK",
    );
    rejects(&threads(&format!("struct H {{ t: Thread@Running }} fn f() {TFX} {{ let h = H {{ t: thread.spawn(work, 1) }}; }}")), "E_RESOURCE_LEAK");
    rejects(&threads(&format!("enum E {{ T(Thread@Running), N }} fn f() {TFX} {{ let h = E::T(thread.spawn(work, 1)); }}")), "E_UNSUPPORTED_DROP");
    rejects(
        &threads(&format!("fn f() {TFX} {{ let t = thread.spawn(work, 1); let a = thread.join(t); let b = thread.join(t); }}")),
        "E_USE_AFTER_CONSUME",
    );
    rejects(
        &threads(&format!("fn f() {TFX} {{ let t = thread.spawn(work, 1); let i = 0; while i < 2 inv i >= 0 dec 2 - i {{ let a = thread.join(t); i = i + 1 }} }}")),
        "E_LINEAR_LOOP_VIOLATION",
    );
    rejects(
        &threads("fn f(view t: Thread@Running) eff { thread } { let x = thread.join(t); }"),
        "E_VIEW_MOVE",
    );
    rejects(
        &threads("fn f(inout t: Thread@Running) eff { thread } { let x = thread.join(t); }"),
        "E_VIEW_MOVE",
    );
    rejects(
        &threads(&format!(
            "fn f() {TFX} {{ let t = thread.spawn(work, 1); consume t; }}"
        )),
        "E_HANDLE_RAW_CONSUME",
    );
    rejects(
        "fn f() eff { thread } { let t = new Thread@Running; let x = thread.join(t); }",
        "E_HANDLE_FORGERY",
    );
    rejects(
        "resource Thread [Running] fn f() {}",
        "E_RESOURCE_DUPLICATE",
    );
}

#[test]
fn threads_never_receive_borrows() {
    let cases = [
        "fn w(own s: Slice<u8>) -> i64 { ret 0 } fn f(s: Slice<u8>) eff { thread, mem } { let t = thread.spawn(w, s); let x = thread.join(t); }",
        "struct H { s: Slice<u8> } fn w(own h: H) -> i64 { ret 0 } fn f(own h: H) eff { thread, mem } { let t = thread.spawn(w, h); let x = thread.join(t); }",
        "struct H { s: Slice<u8> } struct G { h: [H; 2] } fn w(own g: G) -> i64 { ret 0 } fn f(own g: G) eff { thread, mem } { let t = thread.spawn(w, g); let x = thread.join(t); }",
        "enum E { S(Slice<u8>), N } fn w(own e: E) -> i64 { ret 0 } fn f() eff { thread, mem } { let t = thread.spawn(w, E::N); let x = thread.join(t); }",
        "struct P<T> { p: i64 } fn w(own h: P<Slice<u8>>) -> i64 { ret 0 } fn f(own h: P<Slice<u8>>) eff { thread, mem } { let t = thread.spawn(w, h); let x = thread.join(t); }",
        "struct H<T> { v: T } fn w(own h: H<Slice<u8>>) -> i64 { ret 0 } fn f(own h: H<Slice<u8>>) eff { thread, mem } { let t = thread.spawn(w, h); let x = thread.join(t); }",
        "struct P { n: i64 } fn w(own p: P) -> i64 { ret p.n } fn f(view p: P) eff { thread, mem } { let t = thread.spawn(w, p); let x = thread.join(t); }",
        "struct P { n: i64 } fn w(own p: P) -> i64 { ret p.n } fn f(inout p: P) eff { thread, mem } { let t = thread.spawn(w, p); let x = thread.join(t); }",
    ];
    for src in cases {
        rejects(src, "E_THREAD_BORROW");
    }
    app_rejects(
        &format!(
            "fn wk(own x: Item) -> i64 {{ ret x.a }} {}",
            in_main("let t = thread.spawn(wk, vec_at(v, 0));")
                .replace("raw_mem", "raw_mem, thread")
        ),
        "E_THREAD_BORROW",
    );
}

#[test]
fn spawned_functions_keep_their_contract() {
    let fx = TFX;
    rejects(&format!("fn w(x: i64) -> i64 req x > 0 {{ ret x }} fn f() {fx} {{ let t = thread.spawn(w, 0); let y = thread.join(t); }}"), "E_PRECOND_FAIL");
    rejects(&format!("fn w(x: i64) -> i64 eff {{ raw_mem, mem }} {{ ret x }} fn f() {fx} {{ let t = thread.spawn(w, 0); let y = thread.join(t); }}"), "E_EFFECT_DENIED");
    rejects(&format!("fn w(x: i64, y: i64) -> i64 {{ ret x }} fn f() {fx} {{ let t = thread.spawn(w, 0); let y = thread.join(t); }}"), "E_THREAD_TARGET");
    rejects(
        &format!("fn w(x: i64) -> i64 {fx} {{ let t = thread.spawn(w, x); ret thread.join(t) }}"),
        "E_RECURSION_NON_TOTAL",
    );
    rejects(
        &threads("fn f() { let t = thread.spawn(work, 0); let y = thread.join(t); }"),
        "E_EFFECT_DENIED",
    );
    rejects(&format!("fn w(x: i64) -> i64 ens ret > x && ret < x {{ rt.trap(); }} fn f(n: i64) {fx} {{ let t = thread.spawn(w, 0); let y = thread.join(t); let z = 1 / n; }}"), "E_DIV_BY_ZERO");
}

#[test]
fn spawn_requires_diverge_only_for_a_diverging_worker() {
    let launch = |fx: &str| {
        format!(
            "fn launch(p: i64) -> i64 {fx} {{ let t = thread.spawn(work, p); ret thread.join(t) }}"
        )
    };
    let allowed = launch("eff { thread, mem, diverge }");
    let sync = "eff { thread, mem, sync, raw_mem }";
    let wake = "fn work(p: i64) -> i64 eff { mem, sync, raw_mem } { sync.wake_one(p, 0); ret p }";
    ok(&format!("{wake} {}", launch(sync)));
    let wait =
        "fn park(p: i64) -> i64 eff { mem, sync, raw_mem, diverge } { sync.wait(p, 0, 1); ret p }
                fn work(p: i64) -> i64 eff { mem, sync, raw_mem, diverge } { ret park(p) }";
    for (worker, caller, missing) in [
        (
            "fn work(x: i64) -> i64 eff { diverge } { ret x }",
            &allowed,
            TFX,
        ),
        (
            wait,
            &launch("eff { thread, mem, sync, raw_mem, diverge }"),
            sync,
        ),
    ] {
        ok(&format!("{worker} {caller}"));
        for fx in [missing, ""] {
            let d = run(&parse(&format!("{worker} {}", launch(fx))));
            let denied: Vec<_> = d
                .iter()
                .filter(|x| {
                    x.code == "E_EFFECT_DENIED"
                        && x.function == "launch"
                        && x.violated_contract.as_deref() == Some("eff { diverge }")
                })
                .collect();
            assert_eq!(denied.len(), 1, "{:?}", summary(&d));
            assert!(denied[0].message.contains("thread.spawn"));
            assert!(!d.iter().any(|x| x.code == "E_THREAD_TARGET"));
        }
    }
    rejects(
        &format!("fn work(view x: i64) -> i64 eff {{ diverge }} {{ ret x }} {allowed}"),
        "E_THREAD_TARGET",
    );
    rejects(
        &format!("fn work(x: i64) -> i64 eff {{ diverge, raw_mem }} {{ ret x }} {allowed}"),
        "E_EFFECT_DENIED",
    );
}

#[test]
fn a_spawn_edge_cannot_hide_recursion() {
    let launch =
        format!("fn launch(x: i64) -> i64 {TFX} {{ ret thread.join(thread.spawn(work, x)) }}");
    for worker in [
        format!("fn work(x: i64) -> i64 {TFX} {{ ret launch(x) }}"),
        format!(
            "struct Job {{ result: i64 = launch(1) }}
                 fn work(x: i64) -> i64 {TFX} {{ let job = Job {{}}; ret job.result }}"
        ),
    ] {
        rejects(&format!("{launch} {worker}"), "E_RECURSION_NON_TOTAL");
    }
}

#[test]
fn borrows_through_projections_cannot_outlive_their_owner() {
    let shared = "struct S { n: i64 } drop S(self) {} struct B { a: S, b: i64 } drop B(self) {}
        fn text(view s: S) -> Slice<u8> { ret slice.from_str(\"a\") }
        fn at(view b: B) -> view S { ret b.a }";
    ok(&format!(
        "{shared} fn f(own b: B) {{ let x = text(at(b)); }}"
    ));
    rejects(
        &format!("{shared} fn f(own b: B) -> Slice<u8> {{ let x = text(at(b)); ret x }}"),
        "E_STACK_ESCAPE",
    );
    rejects(
        &format!("{shared} fn f(own b: B) -> Slice<u8> {{ ret text(at(b)) }}"),
        "E_STACK_ESCAPE",
    );
    ok(&format!(
        "{shared} fn f(view b: B) -> Slice<u8> {{ ret text(at(b)) }}"
    ));
    rejects(
        &format!("{shared} fn g(view s: S, own b: B) {{}} fn f(own b: B) {{ g(at(b), b) }}"),
        "E_ALIAS_CONFLICT",
    );
    rejects(
        &format!("{shared} fn g(inout s: S) {{}} fn f(view b: B) {{ g(at(b)) }}"),
        "E_STACK_ESCAPE",
    );

    let owned = "struct S { n: i64 } drop S(self) {}
        fn text(view s: S) -> Slice<u8> { ret slice.from_str(\"a\") }
        fn use_both(x: Slice<u8>, n: i64) {}
        fn eat(own s: S) -> i64 { ret 0 }";
    rejects(
        &format!("{owned} fn f(own s: S) {{ use_both(text(s), eat(s)) }}"),
        "E_ALIAS_CONFLICT",
    );
    rejects(
        &format!("{owned} fn f(own s: S) {{ use_both(slice.sub(text(s), 0, 0), eat(s)) }}"),
        "E_ALIAS_CONFLICT",
    );
}

#[test]
fn slices_borrowed_through_view_are_read_only_behind_any_wrapper() {
    let base = "struct V { n: i64 } drop V(self) {}
        struct H { s: Slice<i64> }
        enum E { S(Slice<i64>), N }
        fn all(view v: V) -> Slice<i64> eff { mem, raw_mem } { ret mem.slice::<i64>(v.n, 0, 4) }
        fn hold(view v: V) -> H eff { mem, raw_mem } { ret H { s: all(v) } }
        fn en(view v: V) -> E eff { mem, raw_mem } { ret E::S(all(v)) }
        fn id(s: Slice<i64>) -> Slice<i64> { ret s }
        fn wr(s: Slice<i64>) {}
        fn wrh(h: H) {}
        fn wre(e: E) {}";
    for body in [
        "wr(all(v))",
        "wrh(hold(v))",
        "wre(en(v))",
        "wr(id(all(v)))",
        "slice.set(all(v), 0, 1)",
    ] {
        rejects(
            &format!("{base} fn f(own v: V) eff {{ mem, raw_mem }} {{ {body} }}"),
            "E_VIEW_MUTATE",
        );
    }
}

#[test]
fn rebinding_a_struct_from_itself_adds_no_false_facts() {
    let v = "struct V { a: i64, b: i64 }";
    rejects(&format!("{v} fn f() {{ let x = V {{ a: 1, b: 2 }}; x = V {{ a: x.a + 1, b: 0 }}; let z = 1 / 0; }}"), "E_DIV_BY_ZERO");
    rejects(&format!("{v} fn f() -> i64 ens ret == 2 {{ let x = V {{ a: 1, b: 2 }}; x = V {{ a: x.b, b: x.a }}; ret x.b }}"), "E_POSTCOND_FAIL");
    ok(&format!("{v} fn f() -> i64 ens ret == 1 {{ let x = V {{ a: 1, b: 2 }}; x = V {{ a: x.b, b: x.a }}; ret x.b }}"));
    rejects(
        "struct V { n: i64 } struct W { v: V } fn f() { let w = W { v: V { n: 1 } }; w.v = V { n: w.v.n + 1 }; let z = 1 / 0; }",
        "E_DIV_BY_ZERO",
    );
}

#[test]
fn shadowed_bindings_in_branches_do_not_leak_facts() {
    let q = "struct Q { a: i64 }";
    let bodies = [
        "if c == 0 { let r = Q { a: 100 }; }",
        "match c { 0 => { let r = Q { a: 100 }; }, _ => {} }",
        "let t = match c { 0 => { let r = Q { a: 100 }; 1 }, _ => 2 };",
        "let i = 0; while i < c inv i >= 0 dec c - i { let r = Q { a: 100 }; i = i + 1; }",
    ];
    for body in bodies {
        rejects(
            &format!("{q} fn f(c: i64) {{ let r = Q {{ a: 1 }}; {body} if c == 0 {{ let z = 10 / (r.a - 1); }} }}"),
            "E_DIV_BY_ZERO",
        );
        ok(&format!(
            "{q} fn f(c: i64) {{ let r = Q {{ a: 1 }}; {body} let z = 10 / r.a; }}"
        ));
    }
}

#[test]
fn generic_instances_are_held_to_their_template_invariants() {
    app_rejects(
        &format!("fn f() {FX} {{ let b = broken::<i64>(); }} fn broken<T>() -> RawBuf<T> {{ let b = rawbuf_new::<T>(); ret b }} {}",
            "fn g() { let r = Range { lo: 1, hi: 0 }; } opaque struct Range { lo: i64, hi: i64 } inv lo <= hi"),
        "E_TYPE_INV",
    );
    let broken = CONTAINERS.replace(
        "mem.put::<T>(b.ptr, b.init * mem.size_of::<T>(), v);\n    b.init = b.init + 1;",
        "mem.put::<T>(b.ptr, b.init * mem.size_of::<T>(), v);\n    b.init = b.init + 2;",
    );
    assert_ne!(broken, CONTAINERS);
    let src = format!("{broken} fn f() {FX} {{ let v = vec_new::<i64>(); vec_push(v, 1); }}");
    rejects(&src, "E_TYPE_INV");
}

#[test]
fn zeroed_or_uninitialised_opaque_values_cannot_be_made() {
    let r = "opaque struct R { lo: i64 } inv lo == 5";
    for body in [
        "fn f() { let a: [R; 2] = []; }",
        "fn f() { let a: [R; 3] = [R { lo: 5 }]; }",
        "struct H { a: [R; 2] } fn f() { let h = H { a: [] }; }",
        "struct H { a: [R; 2] } fn f() { let h = H { a: [R { lo: 5 }; 1] }; }",
        "fn g(a: [R; 2]) {} fn f() { g([]) }",
        "fn f() -> [R; 2] { ret [] }",
    ] {
        rejects(&format!("{r} {body}"), "E_TYPE_MISMATCH");
    }
    rejects(
        "opaque struct R { lo: i64 = 5 } inv lo == 0 fn f() { let s = R { }; }",
        "E_TYPE_INV",
    );
    rejects(
        &format!("{r} fn z(inout x: i64) {{ x = 0 }} fn f(inout a: [R; 2]) {{ z(a[0].lo) }}"),
        "E_TYPE_INV",
    );
}

#[test]
fn threads_are_rejected_on_targets_without_them() {
    let src = threads(&format!(
        "fn f() {TFX} {{ let t = thread.spawn(work, 1); let x = thread.join(t); }}"
    ));
    let dir = std::env::temp_dir().join(format!("word_verify_p3b_wasm_{}", std::process::id()));
    let mut cache = ProofCache::load(&dir.to_string_lossy());
    let program = parse(&src);
    let d = Verifier::new_for_target(&program, "wasm32")
        .verify_program(&mut cache, false)
        .diagnostics;
    assert!(
        d.iter().any(|x| x.code == "E_TARGET_UNSUPPORTED"),
        "{:?}",
        summary(&d)
    );
}

#[test]
fn preconditions_may_call_pure_definitions() {
    let base = "struct P { n: i64 } fn len(view p: P) -> i64 ens ret == p.n { ret p.n }
        fn need(view p: P, i: i64) req i >= 0 && i < len(p) {}";
    ok(&format!(
        "{base} fn f(view q: P) req q.n > 3 {{ need(q, 3) }}"
    ));
    rejects(
        &format!("{base} fn f(view q: P) req q.n > 3 {{ need(q, 4) }}"),
        "E_PRECOND_FAIL",
    );
}

#[test]
fn loop_models_use_the_proved_postcondition_of_a_mutable_call() {
    app_ok(&format!("fn fill() -> i64 {FX} ens ret == 8 {{ let v = vec_new::<i64>(); let i = 0; while i < 8 {{ vec_push(v, i); i = i + 1 }} ret vec_len(v) }}"));
    app_rejects(&format!("fn fill() -> i64 {FX} ens ret == 8 {{ let v = vec_new::<i64>(); let i = 0; while i < 8 {{ if i > 1 {{ vec_push(v, i) }} i = i + 1 }} ret vec_len(v) }}"),"E_POSTCOND_FAIL");
}

#[test]
fn inferred_countdown_projects_an_opaque_field_through_a_public_model() {
    let (program, src) = containers(&format!(
        "fn drain(inout v: Vec<i64>) {FX} ens v.len == 0 {{ while v.buf.init > 0 {{ let item = vec_pop_last(v) }} }} fn use_it() {FX} {{ let v = vec_new::<i64>(); drain(v) }}"
    ));
    check_ok(&program, &src);
}

#[test]
fn phase_b_tuple_payload_writeback() {
    ok("enum E { Pair(i64, i64), Empty } fn bump(inout e: E) { match inout e { E::Pair(x,y) => { x = 8; y = 7; } E::Empty => { e = E::Pair(1,2); } } }");
}

#[test]
fn thread_wait_borrows_a_live_place_and_preserves_the_join_obligation() {
    ok(&threads(&format!(
        "fn f() -> i64 {TFX} {{ let t = thread.spawn(work, 1); let x = thread.wait(t); ret thread.join(t); }}"
    )));
    for (body, code) in [
        ("ret thread.wait(thread.spawn(work, 1));", "E_RESOURCE_LEAK"),
        (
            "let t = thread.spawn(work, 1); ret thread.wait(t);",
            "E_RESOURCE_LEAK",
        ),
        (
            "let t = thread.spawn(work, 1); let x = thread.join(t); ret thread.wait(t);",
            "E_USE_AFTER_CONSUME",
        ),
        ("let x = 1; ret thread.wait(x);", "E_TYPE_MISMATCH"),
    ] {
        rejects(&threads(&format!("fn f() -> i64 {TFX} {{ {body} }}")), code);
    }
    rejects(
        "fn f(view t: Thread@Running) -> i64 { ret thread.wait(t); }",
        "E_EFFECT_DENIED",
    );
}
