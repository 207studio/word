use super::*;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use word_ast::ast::*;
use word_parse::parser::Parser;

use crate::contract::fn_body_hash;
use crate::expr::hash_expr;
use crate::hasher::DomainHasher;
use crate::refs::{collect_expr_refs, SymbolRefs};

fn parse(src: &str) -> Program {
    word_parse::lexer::tokenize(src)
        .and_then(|tokens| Parser::new(tokens).parse_program())
        .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
}

fn unit(src: &str) -> String {
    let prog = parse(src);
    let f = prog
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    proof_unit_hash(f, &prog)
}

fn abi(src: &str) -> String {
    crate_abi_hash("", &parse(src), &BTreeMap::new(), None)
}

fn contract(src: &str) -> String {
    contract_hash(&parse(src).functions[0])
}

fn assert_all_distinct(hashes: &[String]) {
    let set: BTreeSet<&String> = hashes.iter().collect();
    assert_eq!(set.len(), hashes.len(), "{hashes:?}");
}

#[test]
fn persistent_range_hashes_use_semantic_sites_and_full_precision() {
    let key = |subject, location, upper, upper_closed| {
        let mut f = parse("fn f(x: u64) {}").functions.remove(0);
        let span = Span::with_file(location, 1, 1);
        let range = RangeSpec {
            lower: Expr {
                kind: ExprKind::Int(0),
                span,
            },
            upper: Expr {
                kind: ExprKind::SpecInt(BoundLit(upper)),
                span,
            },
            upper_closed,
            subject,
            origin: word_ast::NodeKey {
                source_item: (location, location),
                lexical_child_path: vec![location],
                expansion_role: word_ast::ExpansionRole::Written,
            },
        };
        f.params[0].refinement = Some(range.into_predicate(span));
        contract_hash(&f)
    };
    let max = i128::from(u64::MAX);
    let param = Subject::Param(());
    assert_eq!(key(param, 1, max, true), key(param, 42, max, true));
    assert_all_distinct(&[
        key(param, 1, max, true),
        key(param, 1, max, false),
        key(param, 1, max - 1, true),
        key(param, 1, -1, true),
        key(Subject::AliasParam, 1, max, true),
        key(Subject::Binding(()), 1, max, true),
        key(Subject::Return(()), 1, max, true),
    ]);
}

#[test]
fn range_site_pairing_and_subject_identity_reach_contract_hashes() {
    let mut f = parse("fn f(x: i64{0..10}) {}").functions.remove(0);
    let original = contract_hash(&f);
    let replace_upper_subject = |f: &mut FnDecl, kind| {
        let root = f.params[0].refinement.as_mut().unwrap();
        let ExprKind::BinOp(BinOp::And, _, upper) = &mut root.kind else {
            unreachable!()
        };
        let ExprKind::BinOp(BinOp::Lt, subject, _) = &mut upper.kind else {
            unreachable!()
        };
        subject.kind = kind;
        contract_hash(f)
    };
    let spec = f.params[0]
        .refinement
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap();
    let mut origin = spec.origin;
    origin.lexical_child_path.push(1);
    let other = ExprKind::RefSubject(
        RangeSite {
            subject: spec.subject,
            origin,
        }
        .into(),
    );
    assert_all_distinct(&[
        original,
        replace_upper_subject(&mut f, other),
        replace_upper_subject(&mut f, ExprKind::Var("v".into())),
    ]);
}

#[test]
fn alias_range_hashes_keep_both_terms_and_ignore_source_positions() {
    let source = "type Limit = i64{0..=12}; pub fn main(x: Limit{2..10}) -> i64 { ret x }";
    for hash in [contract, unit, abi] {
        let original = hash(source);
        assert_eq!(original, hash(&source.replace('{', "\n    { ")));
        assert_all_distinct(&[
            original,
            hash(&source.replace("0..=12", "1..=12")),
            hash(&source.replace("2..10", "2..=10")),
            hash(&source.replace("2..10", "2..9")),
            hash(&source.replace("0..=12", "0 <= v && v <= 12")),
        ]);
    }
}

#[test]
fn range_bounds_resolve_before_subject_binding_even_in_conjunctions() {
    let source = |name: &str, bound: &str| {
        format!(
        "type Valid = i64{{v >= 0}}; pub fn main({name}: i64, m: i64, x: Valid{{0..{bound}}}) -> i64{{0..{bound}}} {{
            let i: i64{{0..{bound}}} = x; ret i
        }}"
    )
    };
    for hash in [contract, unit, abi] {
        let original = hash(&source("v", "v"));
        assert_eq!(original, hash(&source("n", "n")));
        assert_ne!(original, hash(&source("v", "m")));
    }
    assert_ne!(
        unit("fn main() { let i: i64{0..10} = 1; i = -1; }"),
        unit("fn main() { let i: i64{0 <= v && v < 10} = 1; i = -1; }"),
    );
    assert_ne!(
        unit("const LIMIT: i64 = 3; fn main() { let i: i64{0..LIMIT} = 1; }"),
        unit("const LIMIT: i64 = 4; fn main() { let i: i64{0..LIMIT} = 1; }"),
    );
}

#[test]
fn ownership_and_numeric_types_are_distinct() {
    let mut hashes = vec![
        contract("fn f(x: i64) { }"),
        contract("fn f(own x: i64) { }"),
        contract("fn f(view x: i64) { }"),
        contract("fn f(inout x: i64) { }"),
    ];
    for ty in [
        "u8", "i8", "i16", "i32", "u16", "u32", "u64", "usize", "f32", "f64",
    ] {
        hashes.push(contract(&format!("fn f(x: {ty}) {{ }}")));
    }
    assert_all_distinct(&hashes);
}

#[test]
fn generic_signature_parts_are_distinct() {
    assert_all_distinct(&[
        contract("fn f<T>(x: T) -> T { ret x; }"),
        contract("fn f<U>(x: U) -> U { ret x; }"),
        contract("fn f<T, U>(x: T) -> T { ret x; }"),
        contract("struct T { a: i64 } fn f(x: T) -> T { ret x; }"),
        contract("struct Pair<A, B> { a: A, b: B } fn f(x: Pair<i64, u8>) { }"),
        contract("struct Pair<A, B> { a: A, b: B } fn f(x: Pair<u8, i64>) { }"),
    ]);
    let base = parse("fn f() { }").functions.remove(0);
    let mut mono = base.clone();
    mono.mono_origin = Some("g".to_string());
    let mut exported = base.clone();
    exported.is_extern_c = true;
    assert_all_distinct(&[
        contract_hash(&base),
        contract_hash(&mono),
        contract_hash(&exported),
    ]);
}

#[test]
fn float_bits_casts_and_type_args_change_unit_hash() {
    let body = |e: &str| {
        unit(&format!(
            "struct P<T> {{ a: T }} enum E<T> {{ V(T) }} fn g<T>(x: T) -> T {{ ret x; }} \
                 fn main() {{ let a = {e}; }}"
        ))
    };
    assert_all_distinct(&[
        body("1.0"),
        body("1.5"),
        body("1"),
        body("1 as i32"),
        body("1 as u32"),
        body("g(1)"),
        body("g::<i64>(1)"),
        body("g::<u8>(1)"),
        body("P { a: 1 }"),
        body("P::<i64> { a: 1 }"),
        body("E::V(1)"),
        body("E::<i64>::V(1)"),
    ]);
}

#[test]
fn extern_signature_and_effects_change_caller_hash() {
    let src = |sig: &str| {
        format!("extern \"C\" fn c{sig}; fn main() eff {{ ffi }} {{ let a = 1; c(a); }}")
    };
    assert_all_distinct(&[
        unit(&src("(x: i64)")),
        unit(&src("(x: i32)")),
        unit(&src("(x: i64) -> i32")),
        unit(&src("(x: i64) eff { io }")),
        unit(&src("(x: i64) req x > 0")),
        unit(&src("(x: i64) req x >= 0")),
        unit(&src("(x: i64) -> i32 ens ret > 0")),
        unit(&src("(x: i64) -> i32 ens ret >= 0")),
        unit("fn main() eff { ffi } { let a = 1; c(a); }"),
    ]);
    assert_eq!(unit(&src("(x: i64)")), unit(&src("(renamed: i64)")));
    assert_eq!(
        unit(&src("(x: i64) -> i64 req x > 0 ens ret == x")),
        unit(&src("(n: i64) -> i64 ens ret == n req n > 0"))
    );
}

#[test]
fn extern_param_type_fields_change_caller_hash() {
    let src = |field: &str| {
        format!(
            "struct S {{ a: {field} }} extern \"C\" fn c(view s: S); \
                 fn main() eff {{ ffi }} {{ c(x); }}"
        )
    };
    assert_ne!(unit(&src("i64")), unit(&src("i32")));
}

#[test]
fn drop_decl_and_transitive_fields_change_unit_hash() {
    let src = |inner: &str, drop: &str| {
        format!(
            "struct Inner {{ a: {inner} }} struct Outer {{ i: Inner }} {drop} \
                 fn make() -> Outer {{ ret make(); }} fn main() {{ let o = make(); }}"
        )
    };
    let drop = "drop Inner(s) { let k = s.a; }";
    assert_all_distinct(&[
        unit(&src("i64", "")),
        unit(&src("i64", drop)),
        unit(&src("u8", drop)),
        unit(&src("i64", "drop Inner(s) eff { io } { let k = s.a; }")),
        unit(&src("i64", "drop Inner(s) { let k = s.a; let j = k; }")),
    ]);
    assert_eq!(
        unit(&src("i64", drop)),
        unit(&src("i64", "drop Inner(me) { let z = me.a; }"))
    );
    assert_eq!(
        unit(&src("i64", drop)),
        unit(&src(
            "i64",
            &format!("{drop} struct Z {{ q: i64 }} drop Z(z) {{ }}")
        ))
    );
}

#[test]
fn drop_body_dependencies_change_unit_hash() {
    let src = |sig: &str, field: &str| {
        format!(
            "struct Log {{ n: {field} }} struct R {{ a: i64 }} \
                 extern \"C\" fn release{sig}; \
                 drop R(s) eff {{ ffi }} {{ let l = Log {{ n: 1 }}; release(s.a); }} \
                 fn main() {{ let r = R {{ a: 1 }}; }}"
        )
    };
    assert_all_distinct(&[
        unit(&src("(x: i64)", "i64")),
        unit(&src("(x: i32)", "i64")),
        unit(&src("(x: i64)", "u8")),
    ]);
}

#[test]
fn enum_payload_of_mentioned_type_changes_unit_hash() {
    let src = |payload: &str| {
        format!("enum E {{ V({payload}) }} struct W {{ e: E }} fn main(view w: W) {{ }}")
    };
    assert_ne!(unit(&src("i64")), unit(&src("u64")));
}

#[test]
fn abi_covers_pub_externs_and_generic_bodies() {
    assert_all_distinct(&[
        abi("pub extern \"C\" fn c(x: i64);"),
        abi("pub extern \"C\" fn c(x: i32);"),
        abi("pub extern \"C\" fn c(x: i64) eff { io };"),
        abi(""),
    ]);
    let generic = |body: &str, helper: &str| {
        abi(&format!(
            "fn h<T>(x: T) -> T {{ {helper} }} pub fn g<T>(x: T) -> T {{ {body} }}"
        ))
    };
    let base = generic("ret h(x);", "ret x;");
    assert_ne!(base, generic("let y = x; ret h(y);", "ret x;"));
    assert_ne!(base, generic("ret h(x);", "let y = x; ret y;"));
    assert_eq!(
        abi("pub fn f(x: i64) -> i64 { ret x; }"),
        abi("pub fn f(x: i64) -> i64 { let y = x; ret y; }")
    );
}

#[test]
fn abi_covers_drops_of_pub_types() {
    let concrete = |eff: &str, body: &str| {
        abi(&format!(
            "pub struct S {{ a: i64 }} drop S(s) {eff} {{ {body} }}"
        ))
    };
    assert_ne!(concrete("", ""), abi("pub struct S { a: i64 }"));
    assert_ne!(concrete("", ""), concrete("eff { io }", ""));
    assert_eq!(concrete("", ""), concrete("", "let k = s.a;"));

    let generic = |body: &str| {
        abi(&format!(
            "pub struct S<T> {{ a: T }} drop S<T>(s) {{ {body} }}"
        ))
    };
    assert_ne!(generic(""), generic("let k = s.a;"));
    assert_eq!(generic("let k = s.a;"), {
        abi("pub struct S<T> { a: T } drop S<T>(me) { let z = me.a; }")
    });
}

#[test]
fn collect_fn_callees_sees_through_casts() {
    let prog = parse("fn main() { let a = g(1) as i32; }");
    assert_eq!(
        collect_fn_callees(&prog.functions[0]),
        vec!["g".to_string()]
    );
}

fn with_ret(src: &str, ownership: Ownership) -> Program {
    let mut prog = parse(src);
    prog.functions[0].ret_ownership = ownership;
    prog
}

fn main_unit(prog: &Program) -> String {
    let f = prog
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    proof_unit_hash(f, prog)
}

#[test]
fn opacity_and_invariants_change_unit_and_abi_hashes() {
    let decls = [
        "pub struct S { a: i64, b: i64 }",
        "pub opaque struct S { a: i64, b: i64 }",
        "pub opaque struct S { a: i64, b: i64 } inv a >= 0",
        "pub opaque struct S { a: i64, b: i64 } inv a >= 1",
        "pub opaque struct S { a: i64, b: i64 } inv b >= 0",
        "pub opaque struct S { a: i64, b: i64 } inv a >= 0 inv a <= b",
    ];
    let user = "fn main(view s: S) { let x = s.a; }";
    let units: Vec<String> = decls.iter().map(|d| unit(&format!("{d} {user}"))).collect();
    assert_all_distinct(&units);
    let abis: Vec<String> = decls.iter().map(|d| abi(d)).collect();
    assert_all_distinct(&abis);
    assert_eq!(abi(decls[2]), abi(decls[2]));
}

#[test]
fn invariants_of_nested_private_structs_reach_dependents() {
    let src = |inv: &str| {
        format!(
            "opaque struct Inner {{ n: i64 }} inv {inv} \
                 pub struct Outer {{ i: Inner }} \
                 pub fn get(view o: Outer) -> i64 {{ ret o.i.n; }} \
                 fn main(view o: Outer) {{ let x = get(o); }}"
        )
    };
    assert_ne!(unit(&src("n >= 0")), unit(&src("n >= 1")));
    assert_ne!(abi(&src("n >= 0")), abi(&src("n >= 1")));
}

#[test]
fn ret_ownership_changes_contract_abi_and_caller_hashes() {
    let src = "struct S { a: i64 } \
                   pub fn at(view s: S) -> i64 { ret s.a; } \
                   fn main(view s: S) { let x = at(s); }";
    let progs = [Ownership::Copy, Ownership::View, Ownership::Inout].map(|o| with_ret(src, o));
    assert_all_distinct(&progs.each_ref().map(|p| contract_hash(&p.functions[0])));
    assert_all_distinct(&progs.each_ref().map(main_unit));
    assert_all_distinct(
        &progs
            .each_ref()
            .map(|p| crate_abi_hash("", p, &BTreeMap::new(), None)),
    );
}

#[test]
fn mem_intrinsic_type_args_change_hashes() {
    let sized = |ty: &str| unit(&format!("fn main() {{ let n = mem.size_of::<{ty}>(); }}"));
    assert_all_distinct(&[sized("i64"), sized("i32"), sized("u8")]);

    let templ = |ty: &str| {
        abi(&format!(
            "pub fn f<T>(v: i64) -> i64 {{ ret mem.size_of::<{ty}>(); }}"
        ))
    };
    assert_ne!(templ("i64"), templ("i32"));

    let nested = |inv: &str| {
        unit(&format!(
            "opaque struct S {{ a: i64 }} inv {inv} \
                 fn main() {{ let n = mem.size_of::<S>(); }}"
        ))
    };
    assert_ne!(nested("a >= 0"), nested("a >= 1"));
}

#[test]
fn thread_spawn_depends_on_the_spawned_function_contract() {
    let src = |req: &str, body: &str, call: &str| {
        format!(
            "fn work(a: i64) -> i64 req {req} {{ ret {body}; }} \
                 fn main() eff {{ thread, mem }} {{ let t = {call}; }}"
        )
    };
    let spawn = "thread.spawn(work, 1)";
    let prog = parse(&src("a >= 0", "a", spawn));
    let main = prog.functions.iter().find(|f| f.name == "main").unwrap();
    assert_eq!(
        collect_fn_callees(main),
        vec!["thread.spawn".to_string(), "work".to_string()]
    );
    assert_ne!(
        unit(&src("a >= 0", "a", spawn)),
        unit(&src("a >= 1", "a", spawn))
    );
    assert_eq!(
        unit(&src("a >= 0", "a", spawn)),
        unit(&src("a >= 0", "a + 0", spawn))
    );
    assert_ne!(
        unit(&src("a >= 0", "a", spawn)),
        unit(&src("a >= 0", "0", spawn))
    );

    let plain = "other(work)";
    assert_eq!(
        unit(&src("a >= 0", "a", plain)),
        unit(&src("a >= 1", "a", plain))
    );
}

#[test]
fn thread_spawn_records_a_qualified_target() {
    let prog = parse("fn main() eff { thread, mem } { let t = thread.spawn(m::work, 1); }");
    assert_eq!(
        collect_fn_callees(&prog.functions[0]),
        vec!["m::work".to_string(), "thread.spawn".to_string()]
    );
}

#[test]
fn phase3_builtins_are_recognised_exactly() {
    for name in [
        "mem.size_of",
        "mem.take",
        "mem.copy",
        "mem.put",
        "mem.place",
        "mem.slice",
        "mem.move_bytes",
        "rt.trap",
        "atomic.load",
        "atomic.store",
        "atomic.cas",
        "atomic.fetch_add",
        "sync.wait",
        "sync.wake_one",
        "thread.spawn",
        "thread.join",
        "os.exit",
        "os.env",
        "os.env_len",
        "old",
    ] {
        assert!(is_builtin_callee(name), "{name}");
    }
    for name in [
        "rt.halt",
        "atomic.swap",
        "sync.wake_all",
        "thread.kill",
        "olden",
        "thread::spawn",
    ] {
        assert!(!is_builtin_callee(name), "{name}");
    }
}

#[test]
fn program_index_matches_direct_hash_and_distinguishes_data_model() {
    let mut src = String::new();
    for i in 0..200 {
        src.push_str(&format!("fn f{i}(x: i64) -> i64 {{ ret x + {i}; }}\n"));
    }
    let prog = parse(&src);
    let idx = ProgramIndex::new(&prog);
    let deps = BTreeMap::new();
    for f in &prog.functions[..5] {
        assert_eq!(idx.proof_unit_hash(f), proof_unit_hash(f, &prog));
        assert_eq!(
            idx.proof_unit_hash_v2(f, "linux-x64", "cap", &deps),
            proof_unit_hash_v2(f, &prog, "linux-x64", "cap", &deps)
        );
        assert_ne!(
            idx.proof_unit_hash_v2(f, "linux-x64", "cap", &deps),
            idx.proof_unit_hash_v2(f, "wasm32", "cap", &deps)
        );
    }
    assert_eq!(target_data_model("wasm32"), "ptr32");
    assert_eq!(target_data_model("linux-x64"), "ptr64");
}

#[test]
fn iface_bounds_and_impls_invalidate_contract_abi_and_proof_hashes() {
    let bound_src = |bound: &str| {
        format!(
            "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64; }}\n\
                 pub iface Eq {{ fn eq(view self, view o: Self) -> bool; }}\n\
                 pub fn f<T: {bound}>(view x: T) -> i64 {{ ret 0; }}"
        )
    };
    let p_ord = parse(&bound_src("Ord"));
    let p_eq = parse(&bound_src("Eq"));
    assert_ne!(
        contract_hash(&p_ord.functions[0]),
        contract_hash(&p_eq.functions[0])
    );
    assert_ne!(
        crate_abi_hash("", &p_ord, &BTreeMap::new(), None),
        crate_abi_hash("", &p_eq, &BTreeMap::new(), None)
    );
    assert_ne!(
        proof_unit_hash(&p_ord.functions[0], &p_ord),
        proof_unit_hash(&p_eq.functions[0], &p_eq)
    );

    let iface_src = |ens: &str| {
        format!(
            "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64 ens {ens}; }}\n\
                 pub fn main<T: Ord>(view a: T, view b: T) -> i64 {{ ret 0; }}"
        )
    };
    assert_ne!(abi(&iface_src("ret >= -1")), abi(&iface_src("ret >= 0")));
    assert_ne!(unit(&iface_src("ret >= -1")), unit(&iface_src("ret >= 0")));

    let impl_src = |extra: &str| {
        format!(
            "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64; }}\n\
                 {extra}"
        )
    };
    assert_ne!(
        abi(&impl_src("")),
        abi(&impl_src(
            "impl Ord for i64 { fn cmp(view self, view o: i64) -> i64 { ret 0; } }"
        ))
    );
}

#[test]
fn gate_v7_callee_summary_and_ifexpr_local_hash_invalidation() {
    let p_ro1 = parse(
        "fn g(a: Slice<u8>) -> Slice<u8> { ret a; }\n\
             fn main(a: Slice<u8>) -> i64 { let s = g(a); ret s.len; }",
    );
    let p_ro2 = parse(
        "fn g(a: Slice<u8>) -> Slice<u8> { ret \"abcdef\"; }\n\
             fn main(a: Slice<u8>) -> i64 { let s = g(a); ret s.len; }",
    );
    assert_ne!(
        proof_unit_hash(&p_ro1.functions[1], &p_ro1),
        proof_unit_hash(&p_ro2.functions[1], &p_ro2),
        "callee returning rodata must invalidate caller proof hash"
    );

    let p_rec1 = parse(
        "fn g(n: i64) -> i64 { ret 0; }\n\
             fn f(n: i64) -> i64 { ret g(n); }",
    );
    let p_rec2 = parse(
        "fn g(n: i64) -> i64 { ret f(n); }\n\
             fn f(n: i64) -> i64 { ret g(n); }",
    );
    assert_ne!(
        proof_unit_hash(&p_rec1.functions[1], &p_rec1),
        proof_unit_hash(&p_rec2.functions[1], &p_rec2),
        "callee forming mutual recursion SCC must invalidate caller proof hash"
    );

    let p_if1 = Parser::new(
        word_parse::lexer::tokenize(
            "fn f(c: bool) -> i64 { let a = 1; ret if c { let y = 2; y } else { 0 }; }",
        )
        .unwrap(),
    )
    .parse_program_raw()
    .unwrap();
    let p_if2 = Parser::new(
        word_parse::lexer::tokenize(
            "fn f(c: bool) -> i64 { let a = 1; ret if c { let y = 2; a } else { 0 }; }",
        )
        .unwrap(),
    )
    .parse_program_raw()
    .unwrap();
    assert_ne!(
        proof_unit_hash(&p_if1.functions[0], &p_if1),
        proof_unit_hash(&p_if2.functions[0], &p_if2),
        "IfExpr inner local must not collide with outer local $l0"
    );
}

#[test]
fn gate_v8_hir_summary_cache_invalidation() {
    let p_drop1 = parse(
        "struct Buf { ptr: Slice<u8> }\n\
             drop Buf(b) eff { mem } { mem.free(b.ptr); }\n\
             fn mid(p: Slice<u8>) -> i64 eff { mem } { ret p.len; }\n\
             fn caller(p: Slice<u8>) -> i64 eff { mem } { let _ = mid(p); ret p.len; }",
    );
    let p_drop2 = parse(
        "struct Buf { ptr: Slice<u8> }\n\
             drop Buf(b) eff { mem } { mem.free(b.ptr); }\n\
             fn mid(p: Slice<u8>) -> i64 eff { mem } { let b = Buf { ptr: p }; ret 0; }\n\
             fn caller(p: Slice<u8>) -> i64 eff { mem } { let _ = mid(p); ret p.len; }",
    );
    assert_ne!(
        proof_unit_hash(&p_drop1.functions[1], &p_drop1),
        proof_unit_hash(&p_drop2.functions[1], &p_drop2),
        "callee freeing param via Drop must invalidate caller proof hash"
    );

    let p_ro1 = parse(
        "struct Pair { x: Slice<u8>, y: Slice<u8> }\n\
             fn poison(p: Pair) -> i64 { p.x = \"ro\"; ret 0; }\n\
             fn mid(p: Pair) -> i64 { let r = poison(p); ret r; }\n\
             fn caller(p: Pair) -> i64 { let _ = mid(p); ret 0; }",
    );
    let p_ro2 = parse(
        "struct Pair { x: Slice<u8>, y: Slice<u8> }\n\
             fn poison(p: Pair) -> i64 { p.y = \"ro\"; ret 0; }\n\
             fn mid(p: Pair) -> i64 { let r = poison(p); ret r; }\n\
             fn caller(p: Pair) -> i64 { let _ = mid(p); ret 0; }",
    );
    assert_ne!(
        proof_unit_hash(&p_ro1.functions[2], &p_ro1),
        proof_unit_hash(&p_ro2.functions[2], &p_ro2),
        "callee writing RO slice to d.x vs d.y via let-call must produce distinct caller hash"
    );
}

#[test]
fn callee_returned_parameter_reaches_caller_hash_without_mem_calls() {
    let src = |ret: &str| {
        parse(&format!(
            "fn pick(view p: Slice<u8>, view q: Slice<u8>) -> Slice<u8> {{ ret {ret}; }}\n\
                 fn rel(p: Slice<u8>) -> i64 eff {{ mem }} {{ mem.free(p); ret 0; }}\n\
                 fn run(p: Slice<u8>, q: Slice<u8>) -> i64 eff {{ mem }} \
                 {{ let a = rel(p); let b = rel(pick(p, q)); ret a + b; }}"
        ))
    };
    let digest = |p: &Program| {
        let f = p.functions.iter().find(|f| f.name == "run").unwrap();
        proof_unit_hash(f, p)
    };
    assert_ne!(digest(&src("q")), digest(&src("p")));
}

fn node(kind: ExprKind) -> Expr {
    Expr {
        kind,
        span: Span::new(1, 1),
    }
}

fn chain(leaf: &str, left: bool) -> Expr {
    let mut e = node(ExprKind::Var(leaf.to_string()));
    for _ in 0..100_000 {
        let one = Box::new(node(ExprKind::Int(1)));
        let (l, r) = if left {
            (Box::new(e), one)
        } else {
            (one, Box::new(e))
        };
        e = node(ExprKind::BinOp(BinOp::Add, l, r));
    }
    e
}

#[test]
fn deep_expression_chains_hash_on_a_small_stack() {
    for left in [true, false] {
        let programs: Vec<&'static Program> = ["x", "y"]
            .into_iter()
            .map(|leaf| {
                let mut p = parse("fn f(x: i64, y: i64) -> i64 { ret 0; }");
                p.functions[0].body[0].kind = StmtKind::Return(chain(leaf, left));
                &*Box::leak(Box::new(p))
            })
            .collect();
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                let digests: Vec<String> = programs
                    .iter()
                    .map(|p| {
                        let f = &p.functions[0];
                        assert!(collect_fn_callees(f).is_empty());
                        let mut h = DomainHasher::new("T");
                        let mut refs = SymbolRefs::default();
                        let StmtKind::Return(e) = &f.body[0].kind else {
                            unreachable!()
                        };
                        collect_expr_refs(e, &HashMap::new(), &mut refs);
                        assert_eq!(refs.free_vars.len(), 1);
                        hash_expr(&mut h, e, &HashMap::new());
                        fn_body_hash(f, &mut refs);
                        h.finish_hex()
                    })
                    .collect();
                assert_ne!(digests[0], digests[1]);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
fn expression_child_order_reaches_the_digest() {
    let digest = |body: &str| unit(&format!("fn main(a: i64, b: i64) -> i64 {{ ret {body}; }}"));
    assert_all_distinct(&[
        digest("(a + b) + a"),
        digest("a + (b + a)"),
        digest("(b + a) + a"),
        digest("a + (a + b)"),
    ]);
}

#[test]
fn nested_if_expressions_hash_in_linear_time() {
    let stmt = |e: Expr| Stmt {
        kind: StmtKind::Expr(e),
        span: Span::new(1, 1),
    };
    let mut e = node(ExprKind::Int(1));
    for _ in 0..28 {
        e = node(ExprKind::IfExpr {
            cond: Box::new(node(ExprKind::Bool(true))),
            then_body: vec![stmt(e)],
            else_body: vec![stmt(node(ExprKind::Int(0)))],
        });
    }
    let mut refs = SymbolRefs::default();
    collect_expr_refs(&e, &HashMap::new(), &mut refs);
    hash_expr(&mut DomainHasher::new("T"), &e, &HashMap::new());
}

#[test]
fn loop_test_prefix_binds_only_the_condition_and_contributes_callees() {
    let digest = |name: &str, call: &str| {
        let mut p = parse(&format!(
            "fn run() {{ let {name} = {call}(); while {name} {{ break; }} }}"
        ));
        let f = &mut p.functions[0];
        let prefix = f.body.remove(0);
        let StmtKind::While { test_prefix, .. } = &mut f.body[0].kind else {
            panic!()
        };
        test_prefix.push(prefix);
        let mut refs = SymbolRefs::default();
        let hash = fn_body_hash(f, &mut refs);
        assert!(refs.callees.contains(call));
        assert!(!refs.free_vars.contains(name));
        hash
    };
    assert_eq!(digest("a", "next"), digest("b", "next"));
    assert_ne!(digest("a", "next"), digest("a", "other"));
}

#[test]
fn exit_checks_invalidate_old_proofs_without_changing_plain_loop_abi() {
    let source = "pub fn pass<T>(x: T, cond: bool) -> T { while cond { break; } ret x; }";
    let program = parse(source);
    let f = &program.functions[0];
    let body = fn_body_hash(f, &mut SymbolRefs::default());
    assert_eq!(
        body,
        "601f885d43c7ff7567248805d57af59eb60a9c84bd718155ffd49b73ab66d87f"
    );
    assert_eq!(
        abi(source),
        "1f00de08b01b3f8a69040206671aab1a8ab9c1c4ca951c0b0de7e7a9873abf32"
    );
    assert_ne!(
        proof_unit_hash(f, &program),
        "dfacb1cd127e7b66d2e07f01612257c3f55ce8c6afbdd6870b089df0251aa8e5"
    );
}

#[test]
fn closure_contracts_include_ownership_ranges_kind_and_effects() {
    let digest = |bound: &str| {
        let p = parse(&format!("fn apply<F: {bound}>(f: F) -> i64 {{ ret f(1) }}"));
        contract_hash(&p.functions[0])
    };
    let original = digest("Fn(i64{0..10}) -> i64 eff { io, mem }");
    assert_eq!(original, digest("Fn(i64{0..10}) -> i64 eff { mem, io }"));
    for different in [
        "FnMut(i64{0..10}) -> i64 eff { io, mem }",
        "Fn(view i64{0..10}) -> i64 eff { io, mem }",
        "Fn(i64{0..=10}) -> i64 eff { io, mem }",
        "Fn(i64{0..10}) -> i64{0..10} eff { io, mem }",
        "Fn(i64{0..10}) -> i64 eff { io }",
    ] {
        assert_ne!(original, digest(different));
    }
}

#[test]
fn generic_callback_proofs_ignore_locations_but_track_the_body() {
    let keys = |src: &str, file| {
        let p = Parser::new_with_file(
            word_parse::lexer::tokenize_with_file(src, file).unwrap(),
            file,
        )
        .parse_program_raw()
        .unwrap();
        let f = &p.functions[1];
        assert_eq!(word_hir::plan_closures(&p).unwrap().closures.len(), 1);
        [
            proof_unit_hash(f, &p),
            proof_unit_hash_v2(f, &p, "native", "caps", &BTreeMap::new()),
        ]
    };
    let src = "fn apply<T, F: Fn(view T, view T) -> i64>(view xs: [T; 2], f: F) -> i64 {
        ret f(xs[0], xs[1]);
    }
    fn main(view xs: [i64; 2]) -> i64 { ret apply(xs, |a, b| { ret a + b; }); }";
    let original = keys(src, 0);
    let formatted = format!(
        "\n\n// comparator\n{}",
        src.replace("ret a + b", "\n        ret a  +  b")
    );
    assert_eq!(original, keys(&formatted, 42));
    let changed = keys(&src.replace("a + b", "a - b"), 0);
    assert_ne!(original[0], changed[0]);
    assert_ne!(original[1], changed[1]);
}

#[test]
fn closure_hashes_are_lexical_and_span_independent() {
    let digest = |body: &str| {
        let p = parse(&format!(
            "fn id(a: i64) -> i64 {{ret a}} fn main(a: i64, b: i64) -> i64 {{ {body} }}"
        ));
        assert_eq!(collect_fn_callees(&p.functions[1]), ["id"]);
        proof_unit_hash(&p.functions[1], &p)
    };
    let original = digest("let f = |x: i64| id(x & a); ret f(1)");
    assert_eq!(original, digest("\nlet g = |y: i64| id(y & a); ret g(1)"));
    assert_ne!(original, digest("let f = |x: i64| id(x & b); ret f(1)"));
    assert_ne!(
        original,
        digest("let f = move |x: i64| id(x & a); ret f(1)")
    );
    assert_ne!(
        original,
        digest("let f = |x: i64| {ret id(x & a)}; ret f(1)")
    );
}

#[test]
fn field_contracts_store_paths_and_loop_exits_change_hashes() {
    let range = |n, field: &str| {
        format!("const N: i64 = {n}; pub struct Pair {{ a: i64{}, b: i64{} }} fn main(p: Pair) -> i64 {{ ret p.a; }}", if field == "a" { "{0..N}" } else { "" }, if field == "b" { "{0..N}" } else { "" })
    };
    let cases = [
        range(10, "a"),
        range(11, "a"),
        range(10, "b"),
        range(10, ""),
    ];
    assert_all_distinct(&cases.each_ref().map(|s| abi(s)));
    assert_all_distinct(&cases.each_ref().map(|s| unit(s)));
    let store = |field, exit| {
        unit(&format!("struct Pair {{ a: i64, b: i64 }} fn main(inout xs: Slice<Pair>) {{ while true {{ xs[0].{field} = 2; {exit}; }} }}"))
    };
    assert_all_distinct(&[
        store("a", "break"),
        store("a", "continue"),
        store("b", "continue"),
    ]);
    assert!(is_builtin_callee("fmt.float_byte"));
}

#[test]
fn tuples_used_only_in_function_bodies_do_not_become_exports() {
    let before = "pub fn main() -> i64 { ret 42; }";
    let after = "pub fn main() -> i64 { let p = (42, true); ret p.0; }";
    assert_eq!(abi(before), abi(after));
    assert_ne!(unit(before), unit(after));
    assert_ne!(
        abi("pub fn f(x: (i64, bool)) {}"),
        abi("pub fn f(x: (bool, i64)) {}")
    );
}

#[test]
fn proof_hashes_bind_names_and_distinguish_evidence() {
    let q = |s: &str| contract(&format!("fn f(i: i64) req {s} {{}}"));
    let nested = q("forall i in 0..i => exists i in i..=3 => i == 1");
    assert_eq!(nested, q("forall x in 0..i => exists y in x..=3 => y == 1"));
    assert_all_distinct(&[
        nested,
        q("exists i in 0..i => exists i in i..=3 => i == 1"),
        q("forall i in 0..i => exists i in i..3 => i == 1"),
        q("forall x in 0..i => exists y in x..=3 => x == 1"),
        q("forall x in 0..i => exists y in i..=3 => y == 1"),
    ]);
    assert_ne!(contract("lemma fn f() {}"), contract("fn f() {}"));
    let ghost = unit("fn main() { ghost let x: i64 = 1; assert(x > 0); }");
    assert_eq!(
        ghost,
        unit("fn main() { ghost let y: i64 = 1; assert(y > 0); }")
    );
    assert_all_distinct(&[
        ghost,
        unit("fn main() { let x: i64 = 1; assert(x > 0); }"),
        unit("fn main() { ghost let x: i64 = 2; assert(x > 0); }"),
    ]);
}

#[test]
fn ghost_definitions_invalidate_transitive_proofs_and_exports() {
    let source = |value| {
        format!(
            "ghost fn base() -> i64 {{ ret {value}; }}
         pub ghost fn read() -> i64 {{ ret base(); }}
         pub fn main() ens read() == 1 {{}}"
        )
    };
    let inputs = |text: &str| {
        let program = parse(text);
        let hir = word_hir::build_hir(&program);
        ProgramIndex::with_hir(&program, &hir).proof_inputs(
            ProofBody::new(&program.functions[2], None, &hir.defs),
            &BTreeSet::new(),
        )
    };
    let one = source(1);
    let two = source(2);
    let old = inputs(&one);
    let new = inputs(&two);
    assert_eq!(old.body, new.body);
    assert_eq!(old.contract, new.contract);
    assert!(old.calls.contains("base"));
    assert_ne!(old.dependencies, new.dependencies);
    assert_ne!(unit(&one), unit(&two));
    assert_ne!(abi(&one), abi(&two));
    let legacy = |src: &str| {
        let p = parse(src);
        let contracts = BTreeMap::from([("base".to_owned(), contract_hash(&p.functions[0]))]);
        proof_unit_hash(&p.functions[1], &contracts)
    };
    assert_ne!(legacy(&one), legacy(&two));
    assert_all_distinct(&[
        contract("ghost fn f() {}"),
        contract("lemma fn f() {}"),
        contract("fn f() {}"),
    ]);
    let runtime = |value| format!("fn f() -> i64 {{ ret {value}; }} fn main() {{ f(); }}");
    assert_eq!(unit(&runtime(1)), unit(&runtime(2)));
}

#[test]
fn ghost_updates_reference_existing_bindings_and_model_paths() {
    let source = |param, name, target| {
        unit(&format!(
            "struct S {{ ghost a: i64, ghost b: i64 }}
         fn main(inout {param}: S) {{
             ghost let {name}: i64 = 1;
             ghost {target} = {name} + 1;
             assert({name} == 1);
         }}"
        ))
    };
    let local = source("s", "x", "x");
    let field = source("s", "x", "s.a");
    assert_eq!(local, source("p", "y", "y"));
    assert_eq!(field, source("p", "y", "p.a"));
    assert_all_distinct(&[local, field, source("s", "x", "s.b")]);
    let model = "pub struct S {} model a: i64 = 1 fn main(s: S) {}";
    let ghost = model.replace("model", "ghost model");
    assert_ne!(unit(model), unit(&ghost));
    assert_ne!(abi(model), abi(&ghost));
    assert_ne!(unit(&ghost), unit(&ghost.replace("= 1", "= 2")));
    let checks = |value| {
        unit(&format!(
            "fn main() {{ ghost let x: i64 = 0; ghost x = 1; assert(x == {value}); }}"
        ))
    };
    assert_ne!(checks(0), checks(1));
}

#[test]
fn key_projection_changes_proof_and_abi_hashes() {
    let plain =
        "pub struct K { data:Slice<u8> } model units:Seq<u8> = seq_view(data) fn main(k:K) {}";
    let keyed = plain.replace("model units", "model key units");
    assert_ne!(unit(plain), unit(&keyed));
    assert_ne!(abi(plain), abi(&keyed));
}

#[test]
fn collection_intrinsics_keep_runtime_map_get_and_hash_ghost_evidence() {
    for name in [
        "seq_empty",
        "seq_len",
        "seq_get",
        "seq_set",
        "seq_push",
        "seq_pop",
        "seq_swap",
        "seq_view",
        "map_empty",
        "map_has",
        "map_put",
        "map_del",
        "map_len_spec",
        "map_put_if_absent",
        "map_update_at",
        "trusted_model",
        "perm",
    ] {
        assert!(is_builtin_callee(name), "{name}");
    }
    assert!(!is_builtin_callee("map_get"));
    let snapshot = |ty: &str, value: &str| {
        unit(&format!(
        "fn main() {{ ghost let s: Seq<{ty}> = seq_push(seq_empty(), {value}); assert(perm(s, s)); }}"
    ))
    };
    assert_all_distinct(&[
        snapshot("i64", "1"),
        snapshot("u8", "1"),
        snapshot("i64", "2"),
    ]);
    let entry = |index| {
        contract(&format!(
            "fn f(xs: Slice<i64>) ens old(xs[{index}]) == xs[0] {{}}"
        ))
    };
    assert_ne!(entry(0), entry(1));
    assert_ne!(
        contract("fn f(x: i64, y: i64) dec x {}"),
        contract("fn f(x: i64, y: i64) dec y {}")
    );
}

#[test]
fn projection_bodies_and_nested_definitions_are_proof_reads() {
    let reads = |field: &str, value: i64| {
        let program = parse(&format!(
            "struct Pair {{ left: i64, right: i64 }}
             fn project(inout p: Pair) -> inout i64 {{ ret p.{field} }}
             fn base() -> i64 ens ret == {value} {{ ret {value} }}
             fn bound() -> i64 ens ret == base() {{ ret base() }}
             fn main(inout p: Pair) -> i64 {{ let x = project(p); ret bound() }}"
        ));
        let hir = word_hir::build_hir(&program);
        let index = ProgramIndex::with_hir(&program, &hir);
        index.proof_inputs(
            ProofBody::new(&program.functions[3], None, &hir.defs),
            &BTreeSet::new(),
        )
    };
    let original = reads("left", 1);
    let projected = reads("right", 1);
    let nested = reads("left", 2);
    assert_eq!(original.body, projected.body);
    assert_eq!(original.body, nested.body);
    assert!(original.calls.contains("base"));
    assert_all_distinct(&[
        original.dependencies,
        projected.dependencies,
        nested.dependencies,
    ]);
}

#[test]
fn borrowed_fields_inout_patterns_and_nested_writes_change_identity() {
    let src = "pub struct Record { bytes: Slice<u8> }
        pub fn main(view record: Record) -> i64 { ret record.bytes.len; }";
    let borrowed = src.replace("bytes: Slice", "bytes: view Slice");
    assert_ne!(unit(src), unit(&borrowed));
    assert_ne!(abi(src), abi(&borrowed));
    let src = "enum E { A(i64), B }
        fn main(inout slot: E) { match slot { E::A(x) => { } E::B => { } } }";
    assert_ne!(
        unit(src),
        unit(&src.replace("match slot", "match inout slot"))
    );
    let src = "fn main(inout a: [[i64; 2]; 2]) { a[0][1] = 4; }";
    assert_all_distinct(&[
        unit(src),
        unit(&src.replace("[0][1]", "[1][0]")),
        unit(&src.replace("= 4", "= 5")),
    ]);
}

#[test]
fn layout_slots_require_plain_unobserved_copy_structs() {
    let slot = |decl: &str, body: &str, layout| {
        let mut p = parse(&format!(
            "{decl} fn stride__Rec(view x:Rec)->i64 {{ {body} }}
             fn caller__Rec(view x:Rec)->i64 {{ ret stride__Rec(x); }}"
        ));
        for f in &mut p.functions {
            f.mono_origin = Some(f.name.split_once("__").unwrap().0.into());
        }
        let hir = word_hir::build_hir(&p);
        assert!(hir.errors.is_empty(), "{:?}", hir.errors);
        let index = ProgramIndex::with_hir(&p, &hir);
        let info = DropInfo::new(&p);
        let aliases = index.proof_types_with_layout(&hir, &info, &p.functions[1], |_| layout);
        aliases.ty("Rec").to_owned()
    };
    let decl = "struct Rec { x:i64, y:i64 }";
    let size = "ret mem.size_of::<Rec>();";
    let valid = Some((16, 8));
    let key = slot(decl, size, valid);
    assert!(key.starts_with("$opaque_sz16_al8_0"));
    assert_ne!(key, slot(decl, size, Some((8, 8))));
    assert_ne!(key, slot(decl, size, Some((16, 4))));
    for layout in [None, Some((0, 8)), Some((16, 0))] {
        assert_eq!(slot(decl, size, layout), "Rec");
    }
    for guarded in [
        "struct Rec { x:i64, y:i64 } inv x>=0",
        "struct Rec { x:i64{0..100}, y:i64 }",
        "struct Rec { x:i64, y:i64 = 1 }",
        "struct Rec { x:i64, y:i64 } model count:i64 = x",
        "struct Rec { x:i64, y:i64 } drop Rec(self) {}",
        "struct Rec { x:i64, y:[i64;1] }",
    ] {
        assert_eq!(slot(guarded, size, valid), "Rec", "{guarded}");
    }
    for body in [
        "ret x.x + mem.size_of::<Rec>();",
        "let v = Rec { x:0,y:0 }; ret mem.size_of::<Rec>();",
    ] {
        assert_eq!(slot(decl, body, valid), "Rec");
    }
}

#[test]
fn verified_dependencies_include_impl_contracts_externs_and_constants() {
    let source = r#"
        pub const LIMIT:i64 = 1;
        pub struct Data { n:i64 }
        pub iface Read { fn read(view self)->i64 ens ret>=0; }
        impl Read for Data { fn read(view self)->i64 ens ret>=LIMIT { ret self.n; } }
        pub extern "C" fn check(n:i64);
        fn caller(view d:Data) eff {ffi} { check(d.n); }"#;
    let dependencies = |src: &str| {
        let p = parse(src);
        let hir = word_hir::build_hir(&p);
        let f = p.functions.iter().find(|f| f.name == "caller").unwrap();
        let body = ProofBody::new(f, None, &hir.defs);
        let inputs = ProgramIndex::with_hir(&p, &hir).proof_inputs(body, &BTreeSet::new());
        assert!(inputs.complete);
        inputs.dependencies
    };
    let original = dependencies(source);
    for change in [
        source.replace("LIMIT:i64 = 1", "LIMIT:i64 = 2"),
        source.replace("ret>=LIMIT", "ret>LIMIT"),
        source.replace("ret>=0", "ret>0"),
        source.replace("check(n:i64)", "check(n:i32)"),
    ] {
        assert_ne!(original, dependencies(&change), "{change}");
    }
    assert_eq!(
        original,
        dependencies(&format!("{source} pub fn other() {{}}"))
    );
    let nested = "struct Data { n:i64 }
        struct Wrapper { data:Data }
        fn caller(view d:Wrapper)->i64 { ret d.data.n; }";
    let extra = "iface Read { fn read(view self)->i64; }
        impl Read for Data { fn read(view self)->i64 { ret self.n; } }";
    assert_eq!(
        dependencies(nested),
        dependencies(&format!("{nested} {extra}"))
    );
    assert_ne!(
        dependencies(nested),
        dependencies(&nested.replace("n:i64 }", "n:i64, flag:bool }"))
    );
}

#[test]
fn callback_layout_requires_an_erased_edge_and_an_opaque_contract() {
    let slot = |contract: &str, erased: bool| {
        let mut p = parse(&format!(
            "struct Rec {{ x:i64, y:i64 }}
             fn callback(view a:Rec)->i64 {contract} {{ ret a.x; }}
             fn apply__Rec(view a:Rec)->i64 {{ ret callback(a); }}
             fn caller__Rec(view a:Rec)->i64 {{ ret apply__Rec(a); }}"
        ));
        p.functions[0].name = "__closure_1234567890abcdef".into();
        let StmtKind::Return(Expr {
            kind: ExprKind::Call { callee, .. },
            ..
        }) = &mut p.functions[1].body[0].kind
        else {
            panic!()
        };
        *callee = "__closure_1234567890abcdef".into();
        for f in &mut p.functions[1..] {
            f.mono_origin = Some(f.name.split_once("__").unwrap().0.into());
        }
        let hir = word_hir::build_hir(&p);
        assert!(hir.errors.is_empty(), "{:?}", hir.errors);
        let index = ProgramIndex::with_hir(&p, &hir);
        let info = DropInfo::new(&p);
        let aliases = index.proof_types_with_callbacks(
            &hir,
            &info,
            &p.functions[2],
            |_| Some((16, 8)),
            |caller, callee| {
                erased && caller.name == "apply__Rec" && callee.name == p.functions[0].name
            },
        );
        aliases.ty("Rec").to_owned()
    };
    assert!(slot("", true).starts_with("$opaque_sz16_al8_"));
    assert_eq!(slot("", false), "Rec");
    assert_eq!(slot("req a.x >= 0", true), "Rec");
    assert_eq!(slot("ens ret == a.x", true), "Rec");
}

#[test]
fn forwarded_copy_slots_leave_no_signature_or_body_dependencies() {
    let inputs = |captures: bool, strip: bool, value: i64| {
        let (prefix, suffix, args) = if captures {
            (
                "flag:bool, pair:Pair, ",
                ", flag:bool, pair:Pair",
                "flag,pair,",
            )
        } else {
            ("", "", "")
        };
        let mut p = parse(&format!(
            "struct Pair {{ x:i64, y:i64 }}
             fn callback({prefix}x:i64)->i64 {{ ret x; }}
             fn apply(x:i64{suffix})->i64 {{ let y = {value}; ret callback({args}y); }}"
        ));
        let callback = "__closure_1234567890abcdef";
        let apply = "apply__g_1234567890abcdef";
        p.functions[0].name = callback.into();
        p.functions[1].name = apply.into();
        p.functions[1].mono_origin = Some("apply".into());
        let StmtKind::Return(Expr {
            kind: ExprKind::Call { callee, .. },
            ..
        }) = &mut p.functions[1].body[1].kind
        else {
            panic!()
        };
        *callee = callback.into();
        let hir = word_hir::build_hir(&p);
        assert!(hir.errors.is_empty(), "{:?}", hir.errors);
        let index = ProgramIndex::with_hir(&p, &hir);
        let f = &p.functions[1];
        let mut aliases =
            index.proof_types_with_callbacks(&hir, &DropInfo::new(&p), f, |_| None, |_, _| true);
        if strip {
            aliases = aliases
                .with_forwarded_captures([(callback.into(), 0..2), (apply.into(), 1..3)].into());
        }
        let mut body = ProofBody::with_types(f, Some("apply"), &hir.defs, &aliases);
        let typed = hir.fn_by_name("", apply).unwrap();
        body.locals(&typed.locals);
        typed.visit_proof_expressions(|e| body.expression(e));
        let inputs = index.proof_inputs(body, &BTreeSet::new());
        assert!(inputs.complete);
        (inputs.contract, inputs.body, inputs.dependencies)
    };
    let plain = inputs(false, false, 1);
    assert_eq!(plain, inputs(true, true, 1));
    assert_ne!(plain, inputs(true, false, 1));
    assert_ne!(plain, inputs(true, true, 2));
}
