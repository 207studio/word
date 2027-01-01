use word_ast::ast::{ExprKind, FnDecl, Ownership, Program, StmtKind, Type};
use word_parse::lexer::tokenize;
use word_parse::parser::Parser;

use crate::monomorphize_program;

fn parse(src: &str) -> Program {
    Parser::new(tokenize(src).expect("lex"))
        .parse_program()
        .expect("parse")
}

fn check(p: &Program) -> Program {
    let out = monomorphize_program(p).expect("mono");
    assert!(!out.has_generics(), "{:#?}", out);
    let again = monomorphize_program(&out).expect("idempotent");
    assert_eq!(format!("{:?}", again), format!("{:?}", out));
    out
}

fn mono(src: &str) -> Program {
    check(&parse(src))
}

fn fail(src: &str, code: &str) {
    let e = monomorphize_program(&parse(src)).expect_err("must fail");
    assert!(e.contains(code), "{}", e);
    assert!(e.starts_with("line "), "{}", e);
}

fn fn_names(p: &Program) -> Vec<&str> {
    p.functions.iter().map(|f| f.name.as_str()).collect()
}

fn struct_names(p: &Program) -> Vec<&str> {
    p.structs.iter().map(|f| f.name.as_str()).collect()
}

fn enum_names(p: &Program) -> Vec<&str> {
    p.enums.iter().map(|f| f.name.as_str()).collect()
}

fn func<'a>(p: &'a Program, name: &str) -> &'a FnDecl {
    p.functions.iter().find(|f| f.name == name).expect(name)
}

fn dump(p: &Program) -> String {
    format!("{:?}", p)
}

const ID: &str = "fn id<T>(x: T) -> T { ret x; }\n";
const PAIR: &str = "struct Pair<A, B> { a: A, b: B }\n";
const OPT: &str = "enum Option<T> { None, Some(T) }\n";

#[test]
fn closure_specializations_ignore_source_locations() {
    let names = |src: &str, file| {
        let input = Parser::new_with_file(
            word_parse::lexer::tokenize_with_file(src, file).unwrap(),
            file,
        )
        .parse_program_raw()
        .unwrap();
        let out = check(&input);
        ["__closure_", "apply__g_"].map(|prefix| {
            fn_names(&out)
                .into_iter()
                .find(|name| name.starts_with(prefix))
                .unwrap()
                .to_owned()
        })
    };
    for body in [
        "a + b",
        "{ ret a + b; }",
        "match a & 3 { 0..=1 => a + b, _ => 2 }",
    ] {
        let src = format!(
            "fn apply<T, F: Fn(view T, view T) -> i64>(view xs: [T; 2], f: F) -> i64 {{
            ret f(xs[0], xs[1]);
        }}
        fn main(view xs: [i64; 2]) -> i64 {{ ret apply(xs, |a, b| {body}); }}"
        );
        let original = names(&src, 0);
        let formatted = format!(
            "\n\n// comparator\n{}",
            src.replace("ret apply", "    ret apply")
                .replace("a + b", "a  +  b")
        );
        assert_eq!(original, names(&formatted, 42));
        let changed = names(&src.replace("a + b", "a - b"), 0);
        assert_ne!(original[0], changed[0]);
        assert_ne!(original[1], changed[1]);
    }
}

#[test]
fn return_branches_infer_generic_enum_arguments() {
    let src = "enum Result<T, E> { Ok(T), Err(E) }
        enum Option<T> { None, Some(T) }
        fn f(x: i64) -> Result<i64, i64> {
            ret match x { 0 => Result::Ok(1), _ => Result::Err(2) };
        }
        fn g(x: i64) -> Option<i64> {
            ret if x > 0 { Option::Some(x) } else { Option::None };
        }";
    let raw = Parser::new(tokenize(src).unwrap())
        .parse_program_raw()
        .unwrap();
    for input in [raw, parse(src)] {
        let out = check(&input);
        let hir = word_hir::build_hir(&input);
        for f in &hir.fns {
            if let word_hir::HirStmtKind::LetMatch { ty, .. } = &f.body[0].kind {
                assert_eq!(*ty, f.ret_ty);
            }
        }
        assert_eq!(
            func(&out, "f").ret_ty,
            Type::Enum("Result__i64__i64".into())
        );
        assert_eq!(func(&out, "g").ret_ty, Type::Enum("Option__i64".into()));
        word_hir::build_hir(&out).validate_complete().unwrap();
    }
}

#[test]
fn captured_slice_length_uses_the_slice_parameter() {
    let out = mono(
        "fn apply<F: Fn(i64) -> i64>(f: F) -> i64 { ret f(0); }
        fn main(view xs: Slice<i64>) -> i64 {
            let size = |x: i64| xs.len + x;
            ret apply(size);
        }",
    );
    let closure = out
        .functions
        .iter()
        .find(|f| f.name.starts_with("__closure_"))
        .unwrap();
    assert_eq!(closure.params[0].ty, Type::Slice(Box::new(Type::I64)));
    assert_eq!(closure.params[0].name, "xs");
    assert_eq!(closure.params[0].ownership, Ownership::View);
    let body = &func(&out, "main").body;
    let StmtKind::GhostLet {
        name,
        ty: Type::I64,
        value,
        update: false,
    } = &body[0].kind
    else {
        panic!()
    };
    assert_eq!(*name, format!("{}_slot_0", closure.name));
    assert_eq!(value.to_source(), "slice.len(xs)");
    let StmtKind::Return(call) = &body[1].kind else {
        panic!()
    };
    let apply = out
        .functions
        .iter()
        .find(|f| f.name.starts_with("apply__g_"))
        .unwrap();
    assert_eq!(call.to_source(), format!("{}(xs)", apply.name));
    assert_eq!(apply.params[0].ty, closure.params[0].ty);
    assert_eq!(apply.params[0].ownership, Ownership::View);
    assert!(!apply.params[0].name.starts_with("__"));
    let StmtKind::Return(forward) = &apply.body[0].kind else {
        panic!()
    };
    assert_eq!(
        forward.to_source(),
        format!("{}({}, 0)", closure.name, apply.params[0].name)
    );
    let StmtKind::Return(value) = &closure.body[0].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "(xs.len + x)");
    word_hir::build_hir(&out).validate_complete().unwrap();
}

#[test]
fn non_generic_is_returned_unchanged() {
    let p = parse("struct P { x: i64 } fn main() -> i64 { let p = P { x: 1 }; ret p.x; }");
    let out = monomorphize_program(&p).unwrap();
    assert_eq!(dump(&out), dump(&p));
}

#[test]
fn literal_defaults_and_template_dropped() {
    let out = mono(&format!("{ID}fn main() -> i64 {{ ret id(42); }}"));
    assert_eq!(fn_names(&out), ["id__i64", "main"]);
    let f = func(&out, "id__i64");
    assert_eq!(f.ret_ty, Type::I64);
    assert_eq!(f.mono_origin.as_deref(), Some("id"));
    assert!(dump(&out).contains("callee: \"id__i64\""));
}

#[test]
fn explicit_args_expected_type_and_widening() {
    let out = mono(&format!(
        "{ID}fn a(v: u8) -> i64 {{ ret id::<i32>(1) as i64 + id(v); }}
         fn b() -> u16 {{ ret id(7); }}
         fn c() {{ let x: f32 = id(1.5); }}"
    ));
    assert_eq!(
        fn_names(&out),
        ["id__f32", "id__i32", "id__u16", "id__u8", "a", "b", "c"]
    );
}

#[test]
fn nested_calls_and_generic_in_generic() {
    let out = mono(&format!(
        "{ID}fn twice<U>(x: U) -> U {{ ret id(id(x)); }}
         fn main() {{ let a = twice(true); let b = id(id(id(3))); }}"
    ));
    assert_eq!(
        fn_names(&out),
        ["id__bool", "id__i64", "twice__bool", "main"]
    );
}

#[test]
fn expected_type_reaches_through_literal_only_calls() {
    let out = mono(&format!(
        "{ID}fn f(y: u16) {{
             let a: u8 = id(id(5));
             let b = id(id(6)) + y;
         }}"
    ));
    assert_eq!(fn_names(&out), ["id__u16", "id__u8", "f"]);
    let deep = format!("{}1{}", "id(".repeat(40), ")".repeat(40));
    let out = mono(&format!("{ID}fn f() {{ let a = {deep}; }}"));
    assert_eq!(fn_names(&out), ["id__i64", "f"]);
}

#[test]
fn equivalent_argument_spellings_share_an_instance() {
    let mut p = parse(&format!(
        "{ID}enum E {{ A, B }} fn f(a: i64, b: E) {{ id(a); id(b); }}"
    ));
    p.functions[1].crate_name = "dep".into();
    p.enums[0].crate_name = "dep".into();
    p.functions[1].params[0].ty = Type::Struct("dep::E".into());
    let out = check(&p);
    assert_eq!(fn_names(&out), ["id__E", "f"]);
}

#[test]
fn numeric_generic_bodies_specialise() {
    let out = mono(
        "fn max_of<T>(a: T, b: T) -> T { if a > b { ret a; } ret b; }
         fn f(x: u8, y: i32, z: f64) {
             let p = max_of(x, 3);
             let q = max_of(3, x);
             let r = max_of(y, x);
             let s = max_of(z, 2.0);
             let t = max_of(1, 2);
         }",
    );
    assert_eq!(
        fn_names(&out),
        [
            "max_of__f64",
            "max_of__i32",
            "max_of__i64",
            "max_of__u8",
            "f"
        ]
    );
}

#[test]
fn conflicting_arguments_are_rejected() {
    let max = "fn max_of<T>(a: T, b: T) -> T { ret a; }\n";
    fail(
        &format!("{max}fn f(a: u64, b: i64) {{ max_of(a, b); }}"),
        "E_MONO_INFER",
    );
    fail(
        &format!("{max}fn f() {{ max_of(1, 2.0); }}"),
        "E_MONO_INFER",
    );
    fail(
        &format!("{max}fn f(a: bool) {{ max_of(a, 1.5); max_of(true, a); }}"),
        "E_MONO_INFER",
    );
}

#[test]
fn struct_literals_infer_and_nest() {
    let out = mono(&format!(
        "{PAIR}fn f(x: u8) {{
             let p = Pair {{ a: 1, b: x }};
             let q = Pair {{ a: p, b: p.b }};
             let r: Pair<u8, f64> = Pair {{ a: 1, b: 2.0 }};
         }}"
    ));
    assert_eq!(
        struct_names(&out),
        ["Pair__Pair__i64__u8__u8", "Pair__i64__u8", "Pair__u8__f64"]
    );
    let outer = &out.structs[0];
    assert_eq!(outer.fields[0].1, Type::Struct("Pair__i64__u8".into()));
    assert_eq!(outer.mono_origin.as_deref(), Some("Pair"));
    assert_eq!(
        outer.instance_args,
        [Type::Struct("Pair__i64__u8".into()), Type::U8]
    );
    assert!(dump(&out).contains("ty: Struct(\"Pair__u8__f64\")"));
}

#[test]
fn unit_variant_uses_expected_type() {
    let out = mono(&format!(
        "{OPT}struct H {{ o: Option<u8> }}
         fn take(o: Option<bool>) {{}}
         fn f() -> Option<i64> {{
             let a: Option<i32> = Option::None;
             let h = H {{ o: Option::None }};
             take(Option::None);
             ret Option::None;
         }}"
    ));
    assert_eq!(
        enum_names(&out),
        ["Option__bool", "Option__i32", "Option__i64", "Option__u8"]
    );
}

#[test]
fn unit_variant_without_context_fails() {
    fail(
        &format!("{OPT}fn f() {{ let x = Option::None; }}"),
        "E_MONO_INFER",
    );
}

#[test]
fn comparison_with_unit_variant_on_left() {
    let out = mono(&format!(
        "{OPT}fn f(o: Option<u8>) -> bool {{ ret Option::None == o; }}"
    ));
    assert_eq!(enum_names(&out), ["Option__u8"]);
}

#[test]
fn partially_bound_variants_use_other_context() {
    let out = mono(
        "enum Res<T, E> { Ok(T), Err(E) }
         fn f() -> Res<i64, bool> { ret Res::Ok(1); }
         fn g() -> Res<u8, i64> { ret Res::Err(2); }",
    );
    assert_eq!(enum_names(&out), ["Res__i64__bool", "Res__u8__i64"]);
    fail(
        "enum Res<T, E> { Ok(T), Err(E) } fn f() { let x = Res::Ok(1); }",
        "E_MONO_INFER",
    );
}

#[test]
fn match_patterns_and_bindings() {
    let out = mono(&format!(
        "{OPT}{ID}fn f(v: u8) -> u8 {{
             let o = Option::Some(v);
             match o {{
                 Option::Some(x) => {{ ret id(x); }}
                 Option::None => {{ ret 0; }}
             }}
             ret 0;
         }}"
    ));
    assert_eq!(fn_names(&out), ["id__u8", "f"]);
    assert_eq!(enum_names(&out), ["Option__u8"]);
    assert!(!dump(&out).contains("enum_name: \"Option\""));
}

#[test]
fn let_match_arms_share_a_type() {
    let out = mono(&format!(
        "{OPT}{ID}fn f(o: Option<i32>) {{
             let r = match o {{
                 Option::None => Option::None,
                 Option::Some(x) => Option::Some(x),
             }};
             let s = match r {{
                 Option::Some(y) => y,
                 Option::None => 0,
             }};
             id(s);
         }}"
    ));
    assert_eq!(enum_names(&out), ["Option__i32"]);
    assert_eq!(fn_names(&out), ["id__i32", "f"]);
}

#[test]
fn inferred_u8_let_and_index_share_the_same_specialization() {
    let out = mono(&format!(
        "{ID}fn f(s: Slice<u8>) {{ let b = s[0]; id(b); }}
         fn g(s: Slice<u8>) {{ id(s[0]); }}"
    ));
    assert_eq!(fn_names(&out), ["id__u8", "f", "g"]);
}

#[test]
fn argument_forms_are_typed() {
    let out = mono(&format!(
        "{ID}struct S {{ v: u16 }}
         fn f(s: S, a: [u32; 4], x: i64) {{
             id(s.v);
             id(a[1]);
             id(x as i8);
             id(slice.from_str(\"q\"));
             for i in 0..4 {{ id(i == 0); }}
             id(a);
         }}"
    ));
    assert_eq!(
        fn_names(&out),
        [
            "id__arr_u32_4",
            "id__bool",
            "id__i8",
            "id__slice_u8",
            "id__u16",
            "id__u32",
            "f"
        ]
    );
}

#[test]
fn contracts_defaults_consts_and_aliases_are_substituted() {
    let out = mono(
        "struct W<T> { v: T, n: i64 = 3 }
         fn lim<T>(x: T) -> T req x > 0 ens ret == x { let y: T = x as T; ret y; }
         const K: i64 = 4;
         fn f() { let w = W { v: K }; lim(w.v); }",
    );
    assert_eq!(struct_names(&out), ["W__i64"]);
    assert_eq!(fn_names(&out), ["lim__i64", "f"]);
    assert!(dump(&out).contains("Cast("));
}

#[test]
fn generic_drop_is_instantiated_per_type() {
    let out = mono(&format!(
        "struct Boxed<T> {{ v: T }}
         {ID}drop Boxed<T>(self) eff {{ io }} {{ id(self.v); }}
         fn f() {{ let a = Boxed {{ v: true }}; let b = Boxed {{ v: 2 }}; }}"
    ));
    let names: Vec<_> = out.drops.iter().map(|d| d.type_name.as_str()).collect();
    assert_eq!(names, ["Boxed__bool", "Boxed__i64"]);
    assert_eq!(out.drops[0].mono_origin.as_deref(), Some("Boxed"));
    assert_eq!(fn_names(&out), ["id__bool", "id__i64", "f"]);
}

#[test]
fn extern_signatures_are_concretized() {
    let out = mono(&format!(
        "{PAIR}extern \"C\" fn put(view p: Pair<i64, u8>) eff {{ ffi }};"
    ));
    assert_eq!(out.extern_fns[0].name, "put");
    assert_eq!(
        out.extern_fns[0].params[0].ty,
        Type::Struct("Pair__i64__u8".into())
    );
}

#[test]
fn recursive_types_and_functions_terminate() {
    let out = mono(
        "struct Node<T> { v: T, kids: Slice<Node<T>> }
         fn walk<T>(x: T, n: i64) -> T { if n > 0 { ret walk(x, n - 1); } ret x; }
         fn f(n: Node<i64>) { walk(1, 3); }",
    );
    assert_eq!(struct_names(&out), ["Node__i64"]);
    assert_eq!(fn_names(&out), ["walk__i64", "f"]);
}

#[test]
fn divergent_instantiation_is_bounded() {
    let decl = "struct B<T> { v: i64 }\n";
    fail(
        &format!("{decl}fn g<T>(x: B<T>) {{ let y: B<B<T>> = B {{ v: 0 }}; g(y); }} fn f(x: B<i64>) {{ g(x); }}"),
        "E_MONO_RECURSION",
    );
    fail(
        "struct L<T> { n: Slice<L<L<T>>> } fn f(x: L<i64>) {}",
        "E_MONO_RECURSION",
    );
}

#[test]
fn arity_and_unknown_errors() {
    fail(
        &format!("{ID}fn f() {{ id::<i64, u8>(1); }}"),
        "E_MONO_ARITY",
    );
    fail(&format!("{ID}fn f() {{ id(1, 2); }}"), "E_MONO_ARITY");
    fail(&format!("{PAIR}fn f(p: Pair<i64>) {{}}"), "E_MONO_ARITY");
    fail(&format!("{PAIR}fn f(p: Pair) {{}}"), "E_MONO_ARITY");
    fail(
        &format!("{ID}fn g() {{}} fn f() {{ g::<i64>(); }}"),
        "E_MONO_ARITY",
    );
    let mut p = parse(&format!("{ID}fn f(p: i64) {{}}"));
    p.functions[1].params[0].ty = Type::Generic {
        name: "Nope".into(),
        args: vec![Type::I64],
    };
    let e = monomorphize_program(&p).expect_err("unknown");
    assert!(e.contains("E_MONO_UNKNOWN"), "{}", e);
    fail(
        &format!("{ID}fn f() {{ nope::<i64>(); }}"),
        "E_MONO_UNKNOWN",
    );
    fail(
        "fn z<T>() -> i64 { ret 0; } fn f() { z(); }",
        "E_MONO_INFER",
    );
}

#[test]
fn mangled_name_collisions_are_errors() {
    fail(
        &format!("{ID}fn id__i64() {{}} fn f() {{ id(1); }}"),
        "E_MONO_COLLISION",
    );
    fail(
        &format!(
            "{PAIR}struct A {{}} struct A__B {{}} struct B__A {{}}
             fn f(x: Pair<A__B, A>, y: Pair<A, B__A>) {{}}"
        ),
        "E_MONO_COLLISION",
    );
}

#[test]
fn bare_imported_template_on_let_is_resolved() {
    let mut p = parse(&format!(
        "{PAIR}fn f() {{ let p = Pair {{ a: 1, b: true }}; }}"
    ));
    let StmtKind::Let { ty, .. } = &mut p.functions[0].body[0].kind else {
        panic!("let");
    };
    *ty = Type::Struct("Pair".into());
    let out = check(&p);
    let StmtKind::Let { ty, value, .. } = &out.functions[0].body[0].kind else {
        panic!("let");
    };
    assert_eq!(*ty, Type::Struct("Pair__i64__bool".into()));
    assert!(matches!(&value.kind, ExprKind::StructLit { name, .. } if name == "Pair__i64__bool"));
}

#[test]
fn canonical_crate_names_stay_distinct() {
    let mut p = parse("struct Cell<T> { v: T } fn a() { let x = Cell { v: 1 }; }");
    let two = parse("struct Cell<T> { w: T } fn b() { let x = Cell { w: 1 }; }");
    p.structs.extend(two.structs);
    p.functions.extend(two.functions);
    p.structs[0].crate_name = "one".into();
    p.structs[1].crate_name = "two".into();
    p.functions[0].crate_name = "one".into();
    p.functions[1].crate_name = "two".into();
    let out = check(&p);
    assert_eq!(struct_names(&out), ["one::Cell__i64", "two::Cell__i64"]);

    p.functions[0].crate_name = "three".into();
    p.functions[0].params = parse("fn z(c: i64) {}").functions[0].params.clone();
    p.functions[0].params[0].ty = Type::Generic {
        name: "Cell".into(),
        args: vec![Type::I64],
    };
    let e = monomorphize_program(&p).expect_err("ambiguous");
    assert!(e.contains("E_MONO_UNKNOWN"), "{}", e);
}

#[test]
fn qualified_use_keeps_prefix_in_argument_mangling() {
    let mut p = parse(&format!(
        "{ID}struct Foo {{ v: i64 }}
         fn f(a: i64, b: i64) {{ id(a); id(b); }}"
    ));
    p.structs.extend(parse("struct Foo { w: u8 }").structs);
    p.functions[1].params[0].ty = Type::Struct("dep::Foo".into());
    p.functions[1].params[1].ty = Type::Struct("top::Foo".into());
    p.structs[0].crate_name = "dep".into();
    p.structs[1].crate_name = "top".into();
    let out = check(&p);
    assert_eq!(fn_names(&out), ["id__dep__Foo", "id__top__Foo", "f"]);
}

#[test]
fn builtin_result_payload_binds() {
    let out = mono(&format!(
        "{ID}fn f() eff {{ fs }} {{
             match fs.open(\"a\") {{
                 FileResult::Ok(h) => {{}}
                 FileResult::Err(code) => {{ id(code); }}
             }}
         }}"
    ));
    assert_eq!(fn_names(&out), ["id__i64", "f"]);
}

#[test]
fn generic_entry_point_is_rejected() {
    fail("fn main<T>() {}", "E_MONO_UNKNOWN");
}

#[test]
fn mem_intrinsics_keep_substituted_type_args() {
    let out = mono(&format!(
        "{PAIR}fn size<T>() -> i64 {{ ret mem.size_of::<T>(); }}
         fn pair_size<T>() -> i64 {{ ret mem.size_of::<Pair<T, u8>>(); }}
         fn f() {{ size::<u16>(); pair_size::<bool>(); }}"
    ));
    assert_eq!(struct_names(&out), ["Pair__bool__u8"]);
    let text = dump(&out);
    assert!(text.contains("type_args: [U16]"), "{}", text);
    assert!(
        text.contains("type_args: [Struct(\"Pair__bool__u8\")]"),
        "{}",
        text
    );
    assert!(!text.contains("TypeParam"), "{}", text);
}

#[test]
fn mem_intrinsic_results_drive_inference() {
    let out = mono(&format!(
        "{ID}{OPT}fn use_all<T>(p: i64, own v: T) -> T {{
             mem.put::<T>(p, 0, v);
             mem.put::<u16>(p, 8, id(7));
             mem.put::<Option<u8>>(p, 16, Option::None);
             let a = id(mem.take::<T>(p, 0));
             let b = id(mem.copy::<i32>(p, 0));
             let c = id(mem.place::<u32>(p, 0));
             let d = id(mem.slice::<u64>(p, 0, 1));
             let e = id(mem.size_of::<T>());
             ret a;
         }}
         fn f() {{ use_all(0, true); }}"
    ));
    let names = fn_names(&out);
    for want in [
        "id__bool",
        "id__u16",
        "id__i32",
        "id__u32",
        "id__i64",
        "use_all__bool",
    ] {
        assert!(names.contains(&want), "{} {:?}", want, names);
    }
    assert!(
        names.iter().any(|n| n.starts_with("id__slice")),
        "{:?}",
        names
    );
    assert_eq!(enum_names(&out), ["Option__u8"]);
}

#[test]
fn other_intrinsic_results_drive_inference() {
    let out = mono(&format!(
        "{ID}fn work(own n: u16) -> i64 {{ ret 0; }}
         fn main(key: Slice<u8>) {{
             let t = thread.spawn(work, id(3));
             let j = id(thread.join(t));
             let e = id(os.env(key));
             let a = id(atomic.load(0, 0));
         }}"
    ));
    let names = fn_names(&out);
    assert!(names.contains(&"id__u16"), "{:?}", names);
    assert!(names.contains(&"id__i64"), "{:?}", names);
    assert!(names.contains(&"work"), "{:?}", names);
    assert!(
        names.iter().any(|n| n.starts_with("id__slice")),
        "{:?}",
        names
    );
}

#[test]
fn mem_intrinsic_type_args_are_never_inferred() {
    fail(
        &format!("{ID}fn f() {{ id(1); mem.size_of(); }}"),
        "E_MONO_ARITY",
    );
    fail(
        &format!("{ID}fn f() {{ let x: i64 = mem.take(0, 0); id(x); }}"),
        "E_MONO_ARITY",
    );
    fail(
        &format!("{ID}fn f() {{ id(1); mem.size_of::<i64, u8>(); }}"),
        "E_MONO_ARITY",
    );
    fail(
        &format!("{ID}fn f() {{ id(1); mem.alloc::<i64>(8); }}"),
        "E_MONO_ARITY",
    );
    fail(
        &format!("{PAIR}fn f() {{ mem.size_of::<Pair>(); }}"),
        "E_MONO_ARITY",
    );
}

#[test]
fn spawning_a_generic_function_fails_closed() {
    fail(
        &format!("{ID}fn f() {{ let t = thread.spawn(id, 1); }}"),
        "E_MONO_INFER",
    );
}

#[test]
fn opaque_instances_keep_invariants_and_borrow_returns() {
    let out = mono(
        "fn at_most<T>(a: T, b: T) -> bool { ret a <= b; }
         opaque struct Buf<T> { len: i64, cap: i64 }
             inv len >= 0
             inv at_most(len, cap) && cap <= 100 / mem.size_of::<T>()
         opaque struct Plain { n: u8 } inv at_most(n, 9)
         fn peek<T>(view b: Buf<T>) -> view i64 { ret b.len; }
         fn poke(inout b: Buf<u8>, p: i64) -> inout i64 { ret mem.place::<i64>(p, 0); }
         fn f(b: Buf<u16>, p: Plain) { peek(b); }",
    );
    assert_eq!(struct_names(&out), ["Buf__u16", "Buf__u8", "Plain"]);
    assert_eq!(out.structs[0].instance_args, [Type::U16]);
    assert_eq!(out.structs[1].instance_args, [Type::U8]);
    assert!(out.structs[2].instance_args.is_empty());
    for s in &out.structs {
        assert!(s.is_opaque, "{}", s.name);
    }
    let buf = format!("{:?}", out.structs[0].invariants);
    assert_eq!(out.structs[0].invariants.len(), 2);
    assert!(buf.contains("at_most__i64"), "{}", buf);
    assert!(buf.contains("type_args: [U16]"), "{}", buf);
    assert!(format!("{:?}", out.structs[2].invariants).contains("at_most__u8"));
    assert!(fn_names(&out).contains(&"at_most__u8"));
    assert_eq!(func(&out, "peek__u16").ret_ownership, Ownership::View);
    assert_eq!(func(&out, "poke").ret_ownership, Ownership::Inout);
    assert_eq!(func(&out, "f").ret_ownership, Ownership::Copy);
}

#[test]
fn recursive_containers_through_opaque_pointers_terminate() {
    let src = format!(
        "{OPT}opaque struct Box<T> {{ ptr: i64 }}
         opaque struct Vec<T> {{ ptr: i64, n: i64 }}
         struct String {{ bytes: Vec<u8> }}
         struct Node {{ next: Option<Box<Node>>, v: i64 }}
         struct Tree<T> {{ kids: Vec<Tree<T>>, next: Option<Box<Tree<T>>>, v: T }}
         drop Vec<T>(self) eff {{ mem, raw_mem }} {{ let v = mem.take::<T>(self.ptr, 0); }}
         fn size<T>(view b: Box<T>) -> i64 {{ ret mem.size_of::<T>(); }}
         drop Box<T>(self) eff {{ mem, raw_mem }} {{ let v = mem.take::<T>(self.ptr, 0); }}
         fn f(n: Node, t: Tree<u8>, v: Vec<Vec<String>>, b: Box<Node>) {{ size(b); }}"
    );
    let known = ["Node".to_string()].into_iter().collect();
    let tokens = tokenize(&src).expect("lex");
    let parsed = Parser::with_known_types(tokens, Default::default(), known, Default::default())
        .parse_program()
        .expect("parse");
    let out = check(&parsed);
    let names = struct_names(&out);
    for want in [
        "Box__Node",
        "Box__Tree__u8",
        "Vec__u8",
        "Vec__String",
        "Vec__Vec__String",
        "Vec__Tree__u8",
        "Tree__u8",
        "Node",
    ] {
        assert!(names.contains(&want), "{} {:?}", want, names);
    }
    assert!(fn_names(&out).contains(&"size__Node"));
    let dropped: Vec<_> = out.drops.iter().map(|d| d.type_name.as_str()).collect();
    for name in names
        .iter()
        .filter(|n| n.starts_with("Vec__") || n.starts_with("Box__"))
    {
        assert!(dropped.contains(name), "{} {:?}", name, dropped);
    }
}

#[test]
fn gate_v7_mono_regressions() {
    let bare_mismatch =
        parse("struct Pair<A, B> { a: A, b: B }\nfn main() -> i64 { let p: Pair = 42; ret 0; }");
    let err = monomorphize_program(&bare_mismatch).unwrap_err();
    assert!(
        err.contains("E_TYPE_MISMATCH"),
        "bare generic template mismatch must fail: {err}"
    );

    let non_term_copy = parse(
        "struct Bad<T> { x: Bad<Bad<T>> }\n\
         fn dup<T: Copy>(x: T) -> T { ret x; }\n\
         fn main(b: Bad<i64>) -> i64 { let _ = dup::<Bad<i64>>(b); ret 0; }",
    );
    assert!(
        monomorphize_program(&non_term_copy).is_err(),
        "non-terminating Copy check must fail cleanly without stack overflow"
    );

    let computed_const_arr = parse(
        "const A: i64 = 2;\nconst B: i64 = A + 2;\n\
         fn id<T>(x: T) -> T { ret x; }\n\
         fn main() -> i64 { let a: [i64; B] = [1, 2, 3, 4]; let b: [i64; 4] = id(a); ret b[0]; }",
    );
    let mono = check(&computed_const_arr);
    assert!(
        fn_names(&mono).contains(&"id__arr_i64_4"),
        "computed const array length must fold and match literal [i64; 4]: {:?}",
        fn_names(&mono)
    );

    let u8_generic = parse(
        "fn id<T>(x: T) -> T { let y = x; ret y; }\n\
         fn main() -> i64 { let b: u8 = 7; let c: u8 = id(b); ret c as i64; }",
    );
    let mono_u8 = check(&u8_generic);
    assert!(fn_names(&mono_u8).contains(&"id__u8"));

    let trans_branch = parse(
        "resource Lock[Open, Closed]\n\
         fn id<T>(x: T) -> T { ret x; }\n\
         fn f(c: bool) -> i64 {\n\
             let own l: Lock@Open = new Lock@Open;\n\
             if c { transition l -> Closed; consume l; } else { transition l -> Closed; consume l; }\n\
             ret id(0);\n\
         }",
    );
    let _ = check(&trans_branch);
}

#[test]
fn gate_v8_mono_regressions() {
    let dead_branch_res = parse(
        "resource Lock[Open, Closed]\n\
         fn id<T>(x: T) -> T { ret x; }\n\
         fn f(c: bool) -> i64 {\n\
             let own l: Lock@Open = new Lock@Open;\n\
             if c { transition l -> Closed; consume l; ret 0; } else { let _ = id(1); }\n\
             transition l -> Closed;\n\
             consume l;\n\
             ret 1;\n\
         }",
    );
    let _ = check(&dead_branch_res);

    let u8_let_in_generic = parse(
        "fn first<T>(x: T) -> T { let y = x; ret y; }\n\
         fn main() -> i64 { let a: [u8; 2] = [3, 4]; let v: u8 = first(a[0]); ret v as i64; }",
    );
    let mono = check(&u8_let_in_generic);
    let StmtKind::Let { ty, .. } = &func(&mono, "first__u8").body[0].kind else {
        panic!()
    };
    assert_eq!(*ty, Type::U8);

    let mut nested = String::from(
        "enum E { A, B }\nfn id<T>(x: T) -> T { ret x; }\nfn main() -> i64 {\nlet e = E::A;\n",
    );
    for i in 0..16 {
        nested.push_str(&format!("let x{i} = match e {{ E::A => {{ "));
    }
    nested.push_str("id(0)");
    for i in (0..16).rev() {
        nested.push_str(&format!(" }} E::B => {{ 0 }} }}; x{i} "));
    }
    nested.push_str(";\nret 0;\n}");
    let t0 = std::time::Instant::now();
    let _ = check(&parse(&nested));
    assert!(
        t0.elapsed().as_secs() < 2,
        "nested let-match weak inference must not blow up exponentially (took {:?})",
        t0.elapsed()
    );
}

#[test]
fn nested_weak_operands_resolve_once() {
    let (tx, rx) = std::sync::mpsc::channel();
    let worker = std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let expr = (0..30).fold(String::from("c"), |e, _| format!("pick({e}, 1) < x"));
            let src = format!(
                "fn pick<T>(c: bool, a: T) -> T {{ ret a; }}
                 fn f(c: bool, x: i32) -> bool {{ ret {expr}; }}
                 fn main() -> i64 {{ ret 0; }}"
            );
            let out = monomorphize_program(&parse(&src)).expect("mono");
            assert_eq!(fn_names(&out), ["pick__i32", "f", "main"]);
            let StmtKind::Return(expr) = &func(&out, "f").body[0].kind else {
                panic!()
            };
            let mut cur = expr;
            for _ in 0..30 {
                let ExprKind::BinOp(_, left, _) = &cur.kind else {
                    panic!()
                };
                let ExprKind::Call { callee, args, .. } = &left.kind else {
                    panic!()
                };
                assert_eq!(callee, "pick__i32");
                cur = &args[0];
            }
            assert!(matches!(&cur.kind, ExprKind::Var(v) if v == "c"));
            tx.send(()).unwrap();
        })
        .unwrap();
    rx.recv_timeout(std::time::Duration::from_secs(2))
        .expect("nested inference timed out");
    worker.join().unwrap();
}

#[test]
fn discarded_numeric_probes_do_not_register_instances() {
    let out = mono(&format!(
        "{ID}fn id__i64() {{}}
         fn zero<T>() -> T {{ ret 0; }}
         fn flag<T>() -> T {{ ret true; }}
         fn f(x: i32) -> bool {{
             let n = (zero() << 1) + id(2) + x;
             ret id(1) + id(2) < n == flag();
         }}"
    ));
    assert_eq!(
        fn_names(&out),
        ["id__i32", "id__i64", "zero__i32", "flag__bool", "f"]
    );
}

#[test]
fn comparison_chains_on_small_stack() {
    std::thread::Builder::new()
        .stack_size(4 * 1024 * 1024)
        .spawn(|| {
            for ops in [&["=="][..], &["!="], &["<", "<=", ">", ">=", "==", "!="]] {
                let tail: String = ops
                    .iter()
                    .cycle()
                    .take(2000)
                    .map(|op| format!(" {op} true"))
                    .collect();
                let src = format!(
                    "{ID}fn f(c: bool) -> bool {{ ret c{tail}; }}
                     fn main() -> i64 {{ let b = id(true); ret 0; }}"
                );
                let out = monomorphize_program(&parse(&src)).expect("mono");
                assert_eq!(fn_names(&out), ["id__bool", "f", "main"]);
                let StmtKind::Return(expr) = &func(&out, "f").body[0].kind else {
                    panic!()
                };
                let mut cur = expr;
                for i in (0..2000).rev() {
                    let ExprKind::BinOp(op, left, right) = &cur.kind else {
                        panic!()
                    };
                    assert_eq!(op.sym(), ops[i % ops.len()]);
                    assert!(matches!(right.kind, ExprKind::Bool(true)));
                    cur = left;
                }
                assert!(matches!(&cur.kind, ExprKind::Var(v) if v == "c"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

fn within_seconds(limit: u64, work: impl FnOnce() + Send + 'static) {
    let (tx, rx) = std::sync::mpsc::channel();
    let worker = std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            work();
            tx.send(()).unwrap();
        })
        .unwrap();
    match rx.recv_timeout(std::time::Duration::from_secs(limit)) {
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => panic!("exceeded {limit}s"),
        _ => worker.join().unwrap(),
    }
}

fn nest(depth: usize, leaf: &str) -> String {
    (0..depth).fold(leaf.to_string(), |t, _| format!("Box<{t}>"))
}

const TWO_IFACES: &str = "struct Box<T> { v: T }
     pub iface A { fn a(view self) -> i64; }
     pub iface B { fn b(view self) -> i64; }
     impl<T: A + B> A for Box<T> { fn a(view self) -> i64 { ret 1; } }
     impl<T: A + B> B for Box<T> { fn b(view self) -> i64 { ret 1; } }
     impl B for i64 { fn b(view self) -> i64 { ret 1; } }
     fn use_a<T: A>(view x: T) -> i64 { ret 1; }";

#[test]
fn shared_bounds_are_checked_once_per_type() {
    within_seconds(5, || {
        mono(&format!(
            "{TWO_IFACES} impl A for i64 {{ fn a(view self) -> i64 {{ ret 1; }} }}
             fn go(view x: {}) -> i64 {{ ret use_a(x); }}",
            nest(40, "i64")
        ));
    });
    within_seconds(5, || {
        mono(&format!(
            "struct Box<T> {{ v: T }}
             pub iface Q<U> {{ fn q(view self) -> i64; }}
             impl Q<i64> for i64 {{ fn q(view self) -> i64 {{ ret 1; }} }}
             impl Q<u8> for i64 {{ fn q(view self) -> i64 {{ ret 1; }} }}
             impl Q<bool> for i64 {{ fn q(view self) -> i64 {{ ret 1; }} }}
             impl<T: Q<i64> + Q<u8> + Q<bool>> Q<i64> for Box<T> {{ fn q(view self) -> i64 {{ ret 1; }} }}
             impl<T: Q<i64> + Q<u8> + Q<bool>> Q<u8> for Box<T> {{ fn q(view self) -> i64 {{ ret 1; }} }}
             impl<T: Q<i64> + Q<u8> + Q<bool>> Q<bool> for Box<T> {{ fn q(view self) -> i64 {{ ret 1; }} }}
             fn use_q<T: Q<u8>>(view x: T) -> i64 {{ ret 1; }}
             fn go(view x: {}) -> i64 {{ ret use_q(x); }}",
            nest(40, "i64")
        ));
    });
    within_seconds(5, || {
        mono(&format!(
            "{TWO_IFACES} impl A for i64 {{ fn a(view self) -> i64 {{ ret 1; }} }}
             fn go(view x: {}) -> i64 {{ ret x.a(); }}",
            nest(40, "i64")
        ));
    });
}

#[test]
fn shared_bounds_still_report_a_missing_leaf_impl() {
    within_seconds(5, || {
        fail(
            &format!(
                "{TWO_IFACES} fn go(view x: {}) -> i64 {{ ret use_a(x); }}",
                nest(40, "i64")
            ),
            "E_IFACE_NOT_IMPLEMENTED",
        );
    });
}

#[test]
fn copy_bounded_impl_skips_move_only_instances_in_either_order() {
    let base = "struct Owned { n: i64 }
        drop Owned(self) {}
        struct Pair { x: i64, y: bool }
        iface Replicate { fn duplicate(view self) -> Self; }
        fn dup<T: Replicate>(view v: T) -> T { ret v.duplicate(); }
        fn run(view a: Owned, view b: Pair, n: i64) -> Owned {
            let p = dup(b);
            let i = dup(n);
            ret dup(a);
        }";
    let blanket = "impl<T: Copy> Replicate for T { fn duplicate(view self) -> T { ret self; } }";
    let specific = "impl Replicate for Owned {
        fn duplicate(view self) -> Owned { ret Owned { n: self.n }; }
    }";
    fail(&format!("{base} {blanket}"), "E_IFACE_NOT_IMPLEMENTED");
    for (first, second) in [(blanket, specific), (specific, blanket)] {
        let p = mono(&format!("{base} {first} {second}"));
        assert_eq!(func(&p, "dup__Owned").ret_ty, Type::Struct("Owned".into()));
        assert_eq!(func(&p, "dup__Pair").ret_ty, Type::Struct("Pair".into()));
        assert_eq!(func(&p, "dup__i64").ret_ty, Type::I64);
    }
}

#[test]
fn cyclic_bounds_are_rejected() {
    fail(
        "pub iface A { fn a(view self) -> i64; }
         pub iface B { fn b(view self) -> i64; }
         impl<T: B> A for T { fn a(view self) -> i64 { ret 1; } }
         impl<T: A> B for T { fn b(view self) -> i64 { ret 1; } }
         fn use_a<T: A>(view x: T) -> i64 { ret 1; }
         fn go(view x: i64) -> i64 { ret use_a(x); }",
        "E_MONO_RECURSION",
    );
    fail(
        "struct X { v: i64 }
         pub iface Q<T> { fn q(view self) -> i64; }
         impl<T: Q<T>> Q<T> for X { fn q(view self) -> i64 { ret 1; } }
         fn use_q<T: Q<X>>(view x: T) -> i64 { ret 1; }
         fn go(view x: X) -> i64 { ret use_q(x); }",
        "E_MONO_RECURSION",
    );
}

#[test]
fn bound_depth_limit_does_not_depend_on_earlier_checks() {
    let run = |depths: &[usize]| {
        let calls: String = (0..depths.len())
            .map(|i| format!("fn go{i}(view x: i64) -> i64 {{ ret use_a(x); }}"))
            .collect();
        let mut p = parse(&format!(
            "struct Box<T> {{ v: T }}
             pub iface A {{ fn a(view self) -> i64; }}
             impl A for i64 {{ fn a(view self) -> i64 {{ ret 1; }} }}
             impl<T: A> A for Box<T> {{ fn a(view self) -> i64 {{ ret 1; }} }}
             fn use_a<T: A>(view x: T) -> i64 {{ ret 1; }} {calls}"
        ));
        for (i, depth) in depths.iter().enumerate() {
            let f = p
                .functions
                .iter_mut()
                .find(|f| f.name == format!("go{i}"))
                .unwrap();
            f.params[0].ty = (0..*depth).fold(Type::I64, |t, _| Type::Generic {
                name: "Box".into(),
                args: vec![t],
            });
        }
        monomorphize_program(&p).map(|_| ())
    };
    for accepted in [&[64][..], &[10, 64], &[63, 64], &[64, 10]] {
        assert_eq!(run(accepted), Ok(()), "{accepted:?}");
    }
    for rejected in [&[65][..], &[10, 65], &[64, 65]] {
        let err = run(rejected).unwrap_err();
        assert!(err.contains("E_MONO_RECURSION"), "{rejected:?}: {err}");
    }
}

const INTS: [&str; 9] = [
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize",
];

const JOINED: [[&str; 9]; 9] = [
    ["i8", "i16", "i32", "i64", "i64", "i64", "i64", "i64", "i64"],
    [
        "i16", "i16", "i32", "i64", "i16", "i64", "i64", "i64", "i64",
    ],
    [
        "i32", "i32", "i32", "i64", "i32", "i32", "i64", "i64", "i64",
    ],
    [
        "i64", "i64", "i64", "i64", "i64", "i64", "i64", "i64", "i64",
    ],
    [
        "i64", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize",
    ],
    [
        "i64", "i64", "i32", "i64", "u16", "u16", "u32", "u64", "usize",
    ],
    [
        "i64", "i64", "i64", "i64", "u32", "u32", "u32", "u64", "usize",
    ],
    [
        "i64", "i64", "i64", "i64", "u64", "u64", "u64", "u64", "usize",
    ],
    [
        "i64", "i64", "i64", "i64", "usize", "usize", "usize", "u64", "usize",
    ],
];

const JOINING_BUILTINS: [&str; 6] = [
    "min",
    "max",
    "sat_sub",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
];

fn instance_of_id(params: &str, arg: &str) -> String {
    let out = mono(&format!("{ID}fn f({params}) {{ id({arg}); }}"));
    let names = fn_names(&out);
    assert_eq!(names.len(), 2, "{arg}: {names:?}");
    names[0].strip_prefix("id__").unwrap().to_string()
}

#[test]
fn integer_builtins_join_their_operand_types() {
    for (a, row) in INTS.iter().zip(JOINED) {
        for (b, want) in INTS.iter().zip(row) {
            let params = format!("a: {a}, b: {b}");
            for f in JOINING_BUILTINS {
                assert_eq!(
                    instance_of_id(&params, &format!("{f}(a, b)")),
                    want,
                    "{f}({a}, {b})"
                );
            }
            assert_eq!(instance_of_id(&params, "a & b"), want, "{a} & {b}");
        }
    }
}

#[test]
fn integer_builtins_give_literals_the_other_operand_type() {
    for ty in INTS {
        let params = format!("a: {ty}");
        for f in JOINING_BUILTINS {
            for args in ["a, 2", "2, a", "a, 1 + 1", "2 * 3, a"] {
                assert_eq!(
                    instance_of_id(&params, &format!("{f}({args})")),
                    ty,
                    "{f}({args}) with {ty}"
                );
            }
        }
    }
    for f in JOINING_BUILTINS {
        assert_eq!(instance_of_id("", &format!("{f}(2, 3)")), "i64");
        assert_eq!(instance_of_id("a: i32", &format!("{f}(-a, -1)")), "i32");
        assert_eq!(
            instance_of_id("n: i64, a: i32", &format!("{f}(1 << n, a)")),
            "i64"
        );
        assert_eq!(
            instance_of_id(
                "a: i16, b: u16",
                &format!("{f}({f}(a, 1), {f}(b, 1) as i32)")
            ),
            "i32"
        );
    }
}

#[test]
fn integer_builtins_drive_struct_enum_and_let_inference() {
    let out = mono(&format!(
        "{OPT}struct P<A, B> {{ l: A, r: B }}
         fn f(x: i32, y: u16) {{
             let p = P {{ l: wrapping_add(x, 2), r: true }};
             let o = Option::Some(sat_sub(y, 1));
             let m = max(x, y);
             let a = [min(y, 7); 3];
         }}"
    ));
    assert_eq!(struct_names(&out), ["P__i32__bool"]);
    assert_eq!(enum_names(&out), ["Option__u16"]);
    let lets = let_types(func(&out, "f"));
    assert_eq!(lets[2], Type::I32);
    assert_eq!(lets[3], Type::Array(Box::new(Type::U16), 3));
}

#[test]
fn only_undeclared_two_operand_builtins_are_typed() {
    fail(
        &format!("{ID}fn f(a: i32) {{ id(min(a)); }}"),
        "E_MONO_INFER",
    );
    fail(
        &format!("{ID}fn f(a: i32) {{ id(mystery(a, a)); }}"),
        "E_MONO_INFER",
    );
    let out = mono(&format!(
        "{ID}fn min(a: i32, b: i32) -> bool {{ ret a < b; }}
         fn f(a: i32) {{ id(min(a, a)); }}"
    ));
    assert_eq!(fn_names(&out), ["id__bool", "min", "f"]);
}

fn let_types(f: &FnDecl) -> Vec<Type> {
    fn walk(stmts: &[word_ast::ast::Stmt], out: &mut Vec<Type>) {
        for s in stmts {
            match &s.kind {
                StmtKind::Let { ty, .. } => out.push(ty.clone()),
                StmtKind::LetMatch { ty, arms, .. } => {
                    out.push(ty.clone());
                    arms.iter().for_each(|a| walk(&a.body, out));
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => {
                    walk(test_prefix, out);
                    walk(body, out);
                }
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk(then_body, out);
                    walk(else_body, out);
                }
                StmtKind::Match { arms, .. } => arms.iter().for_each(|a| walk(&a.body, out)),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(&f.body, &mut out);
    out
}

#[test]
fn generic_and_plain_bodies_emit_the_same_let_types() {
    let bodies = [
        ("let acc = b; acc = acc + 300;", 1),
        ("let e = sb[0]; id(e);", 1),
        ("let e = slice.get(sb, 0); let n = -e;", 2),
        ("let c = h16 as u8; let d = c + 1;", 2),
        ("let m = min(b, b); let w = wrapping_add(h16, 1);", 2),
        ("let h = h16; let k = h + 1; let a = [b, b];", 3),
        ("let r = [b; 4]; let q = r[1];", 2),
        ("let v = if h16 > 3 { b } else { b }; v = 999;", 1),
        (
            "let o = Option::Some(b); let g = match o { Option::Some(i) => i, Option::None => 0 };",
            2,
        ),
        ("let i = 0; while i < 3 { let t = b; i = i + 1; }", 2),
        ("if h16 > 3 { let t = b; } else { let t = h16; }", 2),
        ("let f = p.r; let j = id(p.r); let u = id(b);", 3),
        (
            "let f = id::<u8>(b); let g = b as u8; let k = P { l: x, r: b }; let q = k.r;",
            4,
        ),
    ];
    for ty in ["u8", "i32", "u16", "i64", "bool"] {
        for (body, count) in bodies {
            let program = |params: &str, x: &str, targs: &str| {
                mono(&format!(
                    "{OPT}{ID}struct P<A, B> {{ l: A, r: B }}
                     fn g{params}(x: {x}, b: u8, h16: u16, sb: Slice<u8>, p: P<{x}, u8>) {{ {body} }}
                     fn main(x: {ty}, b: u8, h16: u16, sb: Slice<u8>, p: P<{ty}, u8>) {{
                         g{targs}(x, b, h16, sb, p);
                     }}"
                ))
            };
            let generic = program("<T>", "T", &format!("::<{ty}>"));
            let plain = program("", ty, "");
            let generic = let_types(func(&generic, &format!("g__{ty}")));
            let plain = let_types(func(&plain, "g"));
            assert!(plain.len() >= count, "{body}: {plain:?}");
            assert_eq!(generic, plain, "T = {ty}: {body}");
        }
    }
}

fn instance_at(ty: &str, body: &str) -> Program {
    mono(&format!(
        "{OPT}{ID}struct P<A, B> {{ l: A, r: B }}
         pub iface Same {{ fn same(view self) -> Self; }}
         pub iface Get<U> {{ fn get(view self) -> U; }}
         impl Same for {ty} {{ fn same(view self) -> {ty} {{ ret self; }} }}
         impl<V: Copy> Get<V> for P<V, u8> {{ fn get(view self) -> V {{ ret self.l; }} }}
         fn two<U>(a: U, b: U) -> U {{ ret a; }}
         fn sink<S>(a: S) {{ }}
         fn g<T: Copy + Same>(x: T, b: u8, c: bool, s: Slice<T>, p: P<T, u8>, o: Option<T>) {{ {body} }}
         fn main(x: {ty}, b: u8, c: bool, s: Slice<{ty}>, p: P<{ty}, u8>, o: Option<{ty}>) {{
             g(x, b, c, s, p, o);
         }}"
    ))
}

fn sinks(program: &Program) -> Vec<String> {
    fn_names(program)
        .iter()
        .filter_map(|n| n.strip_prefix("sink__").map(String::from))
        .collect()
}

#[test]
fn inferred_let_of_a_type_parameter_keeps_the_instance_type() {
    let bodies = [
        "let y = x; sink(y);",
        "let y = x >> 1; sink(y);",
        "let z = x; let y = z; sink(y);",
        "let y = id(x); sink(y);",
        "let y = id::<T>(x); sink(y);",
        "let y = two(b as T, x); sink(y);",
        "let y = p.l; sink(y);",
        "let q = P { l: p, r: b }; let i = q.l; let y = i.l; sink(y);",
        "let q: P<T, u8> = P { l: x, r: b }; let y = q.l; sink(y);",
        "let y = s[0]; sink(y);",
        "let y = slice.get(s, 0); sink(y);",
        "let r = slice.sub(s, 0, 1); let y = slice.get(r, 0); sink(y);",
        "let a = [x, x]; let y = a[1]; sink(y);",
        "let a = [x; 3]; let y = a[1]; sink(y);",
        "let y = if c { x } else { id(x) }; sink(y);",
        "let y = match o { Option::Some(v) => v, Option::None => x }; sink(y);",
        "match o { Option::Some(v) => { let y = v; sink(y); } Option::None => { } }",
        "let y = b as T; sink(y);",
        "let y = mem.take::<T>(0); sink(y);",
        "let y = x.same(); sink(y);",
        "let y = p.get(); sink(y);",
        "let i = 0; while i < 3 { let y = x; sink(y); i = i + 1; }",
    ];
    for ty in ["u8", "i32", "u16", "i64"] {
        for body in bodies {
            assert_eq!(sinks(&instance_at(ty, body)), [ty], "T = {ty}: {body}");
        }
    }
}

#[test]
fn parameter_and_concrete_lets_are_typed_independently() {
    let out = instance_at("u8", "let z = x; let w = b; w = w +% 1;");
    assert_eq!(let_types(func(&out, "g__u8")), [Type::U8, Type::U8]);
    let out = instance_at("u8", "let w = b; let z = x; let l = p.l; let r = p.r;");
    assert_eq!(
        let_types(func(&out, "g__u8")),
        [Type::U8, Type::U8, Type::U8, Type::U8]
    );
    let out = instance_at("u8", "let r = p.r; sink(r);");
    assert_eq!(sinks(&out), ["u8"]);
    let out = instance_at("u8", "let r = id::<u8>(b); sink(r);");
    assert_eq!(sinks(&out), ["u8"]);
    let out = instance_at("u8", "let r = b >> 1; sink(r);");
    assert_eq!(sinks(&out), ["u8"]);
}

#[test]
fn drop_bodies_keep_field_parameter_types() {
    let out = mono(
        "fn sink<S>(a: S) { }
         struct Cell<T> { l: T, r: u8 }
         drop Cell<T>(own self) { let y = self.l; let z = self.r; sink(y); }
         fn main(b: u8) { let own c = Cell { l: b, r: b }; consume c; }",
    );
    assert_eq!(sinks(&out), ["u8"]);
}

#[test]
fn parameter_arithmetic_preserves_width_except_negation_and_left_shift() {
    for value in [
        "x + 1",
        "x & 7",
        "x << 1",
        "-x",
        "min(x, x)",
        "wrapping_add(x, 1)",
        "(x + 1) * 2",
    ] {
        for ty in ["u8", "i32"] {
            let out = mono(&format!(
                "{ID}fn g<T>(x: T) -> T {{ let y = {value}; ret id(y); }}
                 fn main(x: {ty}) {{ g(x); }}"
            ));
            let id = format!("id__{ty}");
            assert!(fn_names(&out).contains(&id.as_str()), "T = {ty}: {value}");
        }
        let out = mono(&format!(
            "{ID}fn g<T>(x: T) {{ id({value}); }} fn main(x: u8) {{ g(x); }}"
        ));
        let id = if matches!(value, "x << 1" | "-x") {
            "id__i64"
        } else {
            "id__u8"
        };
        assert_eq!(fn_names(&out), [id, "g__u8", "main"], "{value}");
    }
}

#[test]
fn shifts_are_weak_only_when_both_operands_are() {
    let out = mono(&format!(
        "{ID}fn f(x: u8) -> i64 {{ ret id(x >> 1) >> 8; }}"
    ));
    assert_eq!(fn_names(&out), ["id__u8", "f"]);
    for (op, byte_result) in [("<<", "i64"), (">>", "u8")] {
        assert_eq!(
            instance_of_id("x: u8, n: i64", &format!("x {op} n")),
            byte_result
        );
        for ty in ["i8", "i16", "i32", "u16", "u32"] {
            let params = format!("x: {ty}, n: i64");
            for arg in [
                format!("2 {op} n"),
                format!("2 {op} x"),
                format!("(1 + 1) {op} n"),
                format!("(2 {op} n) & x"),
                format!("x | (2 {op} n)"),
                format!("max(2 {op} n, x)"),
                format!("-(2 {op} n)"),
            ] {
                assert_eq!(instance_of_id(&params, &arg), "i64", "{arg}: {ty}");
            }
            for arg in [
                format!("x {op} 2"),
                format!("x {op} n"),
                format!("(2 {op} 3) & x"),
                format!("x + (2 {op} 3)"),
                format!("min(2 {op} 3, x)"),
            ] {
                assert_eq!(instance_of_id(&params, &arg), ty, "{arg}: {ty}");
            }
        }
    }
}

#[test]
fn literal_operands_take_the_other_operand_type() {
    for expr in [
        "x + 300",
        "256 + x",
        "wrapping_add(x, 255 + 1)",
        "min(-1, x)",
        "2 - 3 - x",
    ] {
        assert_eq!(instance_of_id("x: u8", expr), "i64", "{expr}");
    }
    for op in ["+", "-", "*", "/", "%", "&", "|", "^"] {
        for ty in INTS {
            for arg in [
                format!("x {op} 2"),
                format!("2 {op} x"),
                format!("(1 + 2) {op} x"),
                format!("3 {op} 2 {op} x"),
                format!("(2 << 1) {op} x"),
            ] {
                assert_eq!(instance_of_id(&format!("x: {ty}"), &arg), ty, "{arg}: {ty}");
            }
        }
    }
}

#[test]
fn narrowed_builtin_and_operator_arguments_infer_the_same_type() {
    for arg in ["min(x, 7)", "x & 7"] {
        let out = mono(&format!(
            "{ID}fn f(x: i64) -> i32 {{ let r: i32 = id({arg}); ret r; }}"
        ));
        assert_eq!(fn_names(&out), ["id__i64", "f"], "{arg}");
    }
}

#[test]
fn specialization_keeps_alias_and_dependent_range_sites() {
    use word_ast::{BinOp, BoundLit, Subject};

    let p = parse(
        "type Whole = u64{0..=18446744073709551615}
         type Positive = Whole{v > 0}
         fn choose<T>(view v: Slice<i64>, n: Positive, i: i64{0..v.len}, tag: T) -> i64{0..v.len} {
             let x: Positive = n;
             let j: i64{0..v.len} = if true { i } else { 0 };
             ret j;
         }
         fn run(view xs: Slice<i64>) { choose(xs, 1, 0, true); choose(xs, 1, 0, 2); }",
    );
    let original = func(&p, "choose");
    let origin = p.type_aliases[0]
        .refinement
        .as_ref()
        .unwrap()
        .range_spec()
        .unwrap()
        .origin;
    let out = check(&p);
    for name in ["choose__bool", "choose__i64"] {
        let f = func(&out, name);
        let StmtKind::Let {
            refinement: Some(local),
            ..
        } = &f.body[0].kind
        else {
            panic!()
        };
        for r in [local, f.params[1].refinement.as_ref().unwrap()] {
            let ExprKind::BinOp(BinOp::And, range, predicate) = &r.kind else {
                panic!()
            };
            let spec = range.range_spec().unwrap();
            assert_eq!(spec.subject, Subject::AliasParam);
            assert_eq!(spec.origin, origin);
            assert!(spec.upper_closed);
            assert!(
                matches!(spec.upper.kind, ExprKind::SpecInt(BoundLit(n)) if n == i128::from(u64::MAX))
            );
            assert_eq!(predicate.to_source(), "(v > 0)");
        }
        let StmtKind::LetMatch {
            refinement: Some(binding),
            ..
        } = &f.body[1].kind
        else {
            panic!()
        };
        let StmtKind::LetMatch {
            refinement: Some(before),
            ..
        } = &original.body[1].kind
        else {
            panic!()
        };
        for (r, source, subject) in [
            (
                &f.params[2].refinement,
                &original.params[2].refinement,
                Subject::Param(()),
            ),
            (
                &f.ret_refinement,
                &original.ret_refinement,
                Subject::Return(()),
            ),
        ] {
            let spec = r.as_ref().unwrap().range_spec().unwrap();
            assert_eq!(
                spec.origin,
                source.as_ref().unwrap().range_spec().unwrap().origin
            );
            assert_eq!(spec.subject, subject);
            assert_eq!(spec.upper.to_source(), "v.len");
        }
        let spec = binding.range_spec().unwrap();
        assert_eq!(spec.subject, Subject::Binding(()));
        assert_eq!(spec.origin, before.range_spec().unwrap().origin);
        assert_eq!(spec.upper.to_source(), "v.len");
    }
}

#[test]
fn hash_and_eq_dispatch_use_the_same_concrete_key() {
    let src = "pub iface Hash { fn hash(view self) -> i64; }
        pub iface Eq { fn eq(view self, view other: Self) -> bool; }
        struct Key { n: i64 }
        impl Hash for Key { fn hash(view self) -> i64 { ret self.n; } }
        fn lookup<K: Hash + Eq>(view stored: K, view key: K) -> bool {
            ret stored.hash() == key.hash() && stored.eq(key);
        }
        fn main(a: Key, b: Key) -> bool { ret lookup(a, b); }";
    fail(src, "E_IFACE_NOT_IMPLEMENTED");
    let program = mono(&format!("{src} impl Eq for Key {{ fn eq(view self, view other: Key) -> bool {{ ret self.n == other.n; }} }}"));
    let hir = word_hir::build_hir(&program);
    hir.validate_structure(&program).unwrap();
    hir.validate_complete().unwrap();
    assert!(fn_names(&program).contains(&"lookup__Key"));
}

#[test]
fn indexed_store_preserves_generic_field_ranges_and_infers_leaf_type() {
    let p = mono(
        "struct Cell<T> { index: u8{0..10}, value:T }
        fn id<T>(x:T)->T { ret x; }
        fn set(inout cells: Slice<Cell<bool>>) { cells[0].index = id(3); }",
    );
    assert!(fn_names(&p).contains(&"id__u8"));
    let hir = word_hir::build_hir(&p);
    hir.validate_structure(&p).unwrap();
    hir.validate_complete().unwrap();
    assert!(hir.structs[0].field_ranges[0].is_some());
}

#[test]
fn proof_specializations_keep_scopes_and_dependencies() {
    let p = mono(
        "fn first<T>(x: T) -> T { ret x; }
         fn last<T>(x: T) -> T { ret x; }
         fn reflexive<T>(x: T) -> bool { ret x == x; }
         fn snapshot<T>(x: T) -> T { ret x; }
         lemma fn remember<T>(x: T) {
             ghost let saved: T = snapshot(x);
             assert(reflexive(saved));
         }
         fn f(i: bool) -> bool
             req forall i in first(0)..=last(2) => reflexive(i)
         {
             remember(i);
             ret reflexive(i);
         }",
    );
    let lemma = func(&p, "remember__bool");
    assert!(lemma.is_lemma);
    let StmtKind::GhostLet { ty, value, .. } = &lemma.body[0].kind else {
        panic!("missing ghost");
    };
    assert_eq!(ty, &Type::Bool);
    assert!(matches!(&value.kind, ExprKind::Call { callee, .. } if callee == "snapshot__bool"));
    let f = func(&p, "f");
    let ExprKind::Quantifier {
        forall,
        binder,
        lower,
        upper,
        inclusive,
        body,
    } = &f.requires[0].kind
    else {
        panic!("missing quantifier");
    };
    assert!(*forall && *inclusive);
    assert_eq!(binder, "i");
    for (expr, expected) in [
        (lower, "first__i64"),
        (upper, "last__i64"),
        (body, "reflexive__i64"),
    ] {
        assert!(matches!(&expr.kind, ExprKind::Call { callee, .. } if callee == expected));
        func(&p, expected);
    }
    assert!(
        matches!(&f.body[1].kind, StmtKind::Return(e) if matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "reflexive__bool"))
    );
    func(&p, "snapshot__bool");
}

#[test]
fn collection_proofs_preserve_logical_calls_and_specialize_runtime_reads() {
    let p = mono(
        "struct Buffer<T> { value: T, ghost entries: Seq<T> = seq_empty() }
         struct Table<V,K> { key: K, value: V, ghost entries: Map<K,V> = map_empty() }
         fn vec_at<T>(view xs: Buffer<T>, i: i64) -> view T { ret xs.value; }
         fn same<T>(v: T) -> bool { ret v == v; }
         lemma fn witness(b: bool) {}
         fn f(view xs: Buffer<bool>, view m: Table<u8, i64>) -> bool
             ens same(old(xs[0]))
         {
             ghost let present: bool = same(map_has(m, 0));
             assert(same(map_value(m, 0)));
             witness(vec_at(xs, 0));
             if vec_at(xs, 0) { ret true; }
             ret false;
         }",
    );
    let f = func(&p, "f");
    assert_eq!(f.ensures[0].to_source(), "same__bool(old(vec_at(xs, 0)))");
    let StmtKind::Expr(call) = &f.body[2].kind else {
        panic!("missing lemma call")
    };
    assert_eq!(call.to_source(), "witness(vec_at(xs, 0))");
    let StmtKind::If { cond, .. } = &f.body[3].kind else {
        panic!("missing condition")
    };
    assert_eq!(cond.to_source(), "vec_at__bool(xs, 0)");
    func(&p, "same__u8");
    func(&p, "same__bool");
}

fn emit(src: &str, roots: &[&str]) -> crate::MonoPlan {
    let program = parse(src);
    let seeds = crate::MonoSeeds {
        functions: roots.iter().map(|s| s.to_string()).collect(),
        ..Default::default()
    };
    crate::plan(&program, &seeds, crate::PlanMode::Emit).unwrap()
}

#[test]
fn emission_queues_plain_and_generic_bodies_independently_of_checking() {
    let plain = "fn plain() -> i64 { ret 2 } pub fn unused() -> i64 { ret 3 } fn main() -> i64 { ret plain() }";
    assert_eq!(fn_names(&emit(plain, &["main"]).program), ["plain", "main"]);
    let src = format!("{ID}fn plain() -> i64 {{ ret id(2) }} pub fn unused() -> bool {{ ret id(true) }} fn main() -> i64 {{ ret plain() }}");
    let checked = mono(&src);
    assert_eq!(
        fn_names(&checked),
        ["id__bool", "id__i64", "plain", "unused", "main"]
    );
    let result = emit(&src, &["main"]);
    assert_eq!(fn_names(&result.program), ["id__i64", "plain", "main"]);
    assert_eq!(result.reason["plain"], "main");
    assert_eq!(result.reason["id__i64"], "plain");
    assert_eq!(
        fn_names(&emit(&src, &["unused", "main"]).program),
        fn_names(&checked)
    );
}

#[test]
fn proof_only_calls_do_not_propagate_until_a_runtime_use() {
    let src = "fn witness(x: i64) -> i64 { ret x } fn check_only(x: i64) -> i64 req witness(x) == x { ret x } fn live() -> i64 { ret witness(1) }";
    assert_eq!(
        fn_names(&emit(src, &["check_only"]).program),
        ["check_only"]
    );
    assert_eq!(
        fn_names(&emit(src, &["check_only", "live"]).program),
        ["witness", "check_only", "live"]
    );
}

#[test]
fn emit_skips_unselected_growth_but_check_reports_its_chain() {
    let src = "struct B<T> { v: i64 } fn grow<T>(x: B<T>) { let y: B<B<T>> = B { v: 0 }; grow(y); } fn bad(x: B<i64>) { grow(x); } fn main() {}";
    assert_eq!(fn_names(&emit(src, &["main"]).program), ["main"]);
    let err = monomorphize_program(&parse(src)).unwrap_err();
    assert!(
        err.contains("E_MONO_RECURSION") && err.contains("bad -> grow__i64 -> grow__B__i64"),
        "{err}"
    );
}

#[test]
fn size_queries_keep_nested_layouts_and_only_value_uses_reach_cleanup() {
    let src = "
        struct Owned<T> { n: T }
        drop Owned<T>(self) { destroy(); }
        fn destroy() { rt.trap(); }
        struct Wrap<T> { items: [T; 2] }
        fn size<T>() -> i64 { ret mem.size_of::<T>(); }
        fn query() -> i64 { ret size::<Wrap<Owned<i64>>>(); }
        fn use_value() { make(); }
        fn make() { let w = Wrap { items: [Owned { n: 1 }, Owned { n: 2 }] }; }
    ";
    let layout = emit(src, &["query"]);
    assert_eq!(
        struct_names(&layout.program),
        ["Owned__i64", "Wrap__Owned__i64"]
    );
    assert!(layout.program.drops.is_empty());
    assert!(!fn_names(&layout.program).contains(&"destroy"));
    let mixed = emit(src, &["query", "use_value"]);
    assert_eq!(mixed.program.drops.len(), 1);
    assert_eq!(mixed.reason["destroy"], "drop Owned__i64");
    assert_eq!(mixed.reason["type Wrap__Owned__i64"], "make");
    assert_eq!(mono(src).drops.len(), 1);
}

#[test]
fn emit_reaches_nested_destructors_threads_and_only_called_imports() {
    let src = r#"
        extern "C" { fn used(n: i64) -> i64; fn spare() -> i64; }
        struct Inner { n: i64 }
        drop Inner(self) { used(self.n); }
        struct Outer { items: [Inner; 2] }
        fn worker(n: i64) -> i64 { ret n }
        fn start(p: Outer) { let t = thread.spawn(worker, 2); }
    "#;
    let planned = emit(src, &["start"]);
    assert_eq!(fn_names(&planned.program), ["worker", "start"]);
    assert_eq!(struct_names(&planned.program), ["Inner", "Outer"]);
    assert_eq!(planned.program.drops.len(), 1);
    assert_eq!(planned.program.extern_fns.len(), 1);
    assert_eq!(planned.program.extern_fns[0].name, "used");
    assert_eq!(planned.reason["worker"], "thread worker");
    assert_eq!(planned.reason["extern used"], "drop Inner");
}

#[test]
fn qualified_roots_select_only_the_owner_and_missing_roots_fail_closed() {
    let mut program = parse("fn same() -> i64 { ret 0 }");
    program.functions.push(program.functions[0].clone());
    program.functions[0].crate_name = "a".into();
    program.functions[1].crate_name = "b".into();
    let mut seeds = crate::MonoSeeds {
        functions: ["b::same".to_owned()].into(),
        ..Default::default()
    };
    let p = crate::plan(&program, &seeds, crate::PlanMode::Emit).unwrap();
    assert_eq!(p.program.functions.len(), 1);
    assert_eq!(p.program.functions[0].crate_name, "b");
    seeds.functions.insert("c::same".into());
    assert!(crate::plan(&program, &seeds, crate::PlanMode::Emit)
        .unwrap_err()
        .contains("c::same"));
}

#[test]
fn nested_assignment_and_full_width_literals_select_concrete_instances() {
    let p = mono(&format!(
        "{ID}
        struct Rows<T> {{ data: [[T; 2]; 1] }}
        const MAX: u64 = 18446744073709551615;
        const TABLE: [u64; 2] = [0, MAX];
        fn set(inout rows: Rows<u64>) -> i64 {{
            rows.data[0][1] = id(18446744073709551615);
            let value = id(TABLE[1]);
            ret id(bits_u64_to_i64(id(bits_i64_to_u64(bits_u64_to_i64(value)))));
        }}"
    ));
    assert!(fn_names(&p).contains(&"id__u64"));
    assert!(fn_names(&p).contains(&"id__i64"));
    assert!(matches!(
        func(&p, "set").body[0].kind,
        StmtKind::PlaceAssign { .. }
    ));
    let hir = word_hir::build_hir(&p);
    hir.validate_complete().unwrap();
    hir.validate_structure(&p).unwrap();
    assert_eq!(hir.consts.get_i128("", "MAX"), Some(i128::from(u64::MAX)));
}

#[test]
fn inout_patterns_preserve_the_payload_and_scoped_alias() {
    let p = mono(&format!(
        "{OPT}
        fn change(inout slot: Option<i64>) {{
            match inout slot {{
                Option::Some(x) => {{ let inout y = x; y = 5; }}
                Option::None => {{ slot = Option::Some(0); }}
            }}
        }}"
    ));
    let StmtKind::Match { arms, .. } = &func(&p, "change").body[0].kind else {
        panic!()
    };
    assert!(arms.iter().all(|a| a.inout));
    let hir = word_hir::build_hir(&p);
    hir.validate_complete().unwrap();
    hir.validate_structure(&p).unwrap();
    let word_hir::HirStmtKind::Match { arms, .. } = &hir.fns[0].body[0].kind else {
        panic!()
    };
    assert!(arms.iter().all(|a| a.inout));
    assert!(matches!(
        &arms[0].body[0].kind,
        word_hir::HirStmtKind::Let {
            ownership: Ownership::Inout,
            ty: word_hir::HirTy::I64,
            ..
        }
    ));
}

#[test]
fn proof_collection_calls_do_not_root_runtime_instances() {
    let src = "fn helper<T>(x: T) -> T { ret x; }
               fn main() {
                   ghost let s: Seq<i64> = seq_push(seq_empty(), helper(2));
                   ghost let m: Map<bool, i64> = map_put(map_empty(), true, seq_get(s, 0));
                   assert(map_get(m, true) == helper(2));
               }";
    assert_eq!(fn_names(&mono(src)), ["helper__i64", "main"]);
    assert_eq!(fn_names(&emit(src, &["main"]).program), ["main"]);
    fail(
        "fn identity<T>(x: T) -> T { ret x; }
          fn main() { let x = identity(seq_len(seq_empty())); }",
        "E_PROOF_ESCAPE",
    );
    fail(
        "fn identity<T>(x: T) -> T { ret x; }
          fn main() {
              ghost let s: Seq<i64> = seq_empty();
              let x = identity(s);
          }",
        "E_PROOF_ESCAPE",
    );
}

#[test]
fn ghost_collections_specialize_scalars_and_keep_runtime_map_get() {
    let p = mono(
        "struct HashMap<K,V> { key: K, value: V, ghost values: Map<K,V> = map_empty() }
         fn map_get<K,V>(view m: HashMap<K,V>, key: K) -> V { ret m.value; }
         fn same<T>(x: T) -> bool { ret x == x; }
         fn snapshots<T>(x: T, view xs: Slice<T>)
             ens perm(xs, old(xs))
             ens same(old(xs[0]))
         {
             ghost let s: Seq<T> = seq_push(seq_empty(), x);
             ghost let m: Map<i64, T> = map_put(map_empty(), 1, seq_get(s, 0));
             assert(same(map_get(map_del(m, 0), 1)));
             assert(same(seq_get(seq_push(seq_empty(), x), 0)));
             assert(same(seq_len(seq_view(xs, 1))) && same(perm(xs, s)));
             assert(same(map_get(map_put(map_empty(), 2, x), 2)));
         }
         fn f(view h: HashMap<i64, bool>, view xs: Slice<bool>) -> bool {
             snapshots(true, xs);
             ret map_get(h, 0);
         }",
    );
    let f = func(&p, "snapshots__bool");
    assert_eq!(f.ensures[1].to_source(), "same__bool(old(xs[0]))");
    let StmtKind::GhostLet { ty, .. } = &f.body[1].kind else {
        panic!()
    };
    assert_eq!(ty.display(), "Map<i64, bool>");
    let StmtKind::Expr(e) = &f.body[2].kind else {
        panic!()
    };
    assert_eq!(
        e.to_source(),
        "assert(same__bool(map_get(map_del(m, 0), 1)))"
    );
    let StmtKind::Return(e) = &func(&p, "f").body[1].kind else {
        panic!()
    };
    assert_eq!(e.to_source(), "map_get__i64__bool(h, 0)");
    let hir = word_hir::build_hir(&p);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(&p).unwrap();
    hir.validate_complete().unwrap();
}

#[test]
fn structural_measures_and_imported_map_get_survive_specialization() {
    let p = mono(
        "enum Tree<T> { Leaf(T) }
         fn library__map_get<T>(x: T, k: i64) -> T { ret x; }
         fn measure<T>(t: Tree<T>) dec t {
             ghost let m: Map<i64, bool> = map_put(map_empty(), 1, true);
             assert(map_get(m, 1));
         }
         fn f(t: Tree<bool>) -> bool {
             measure(t);
             ret library__map_get(true, 1);
         }",
    );
    let f = func(&p, "measure__bool");
    assert_eq!(f.decreases.as_ref().unwrap().to_source(), "t");
    let StmtKind::Expr(e) = &f.body[1].kind else {
        panic!()
    };
    assert_eq!(e.to_source(), "assert(map_get(m, 1))");
    func(&p, "library__map_get__bool");
    let hir = word_hir::build_hir(&p);
    hir.validate_structure(&p).unwrap();
    hir.validate_complete().unwrap();
}

fn validate_proof_hir(p: &Program) {
    let hir = word_hir::build_hir(p);
    assert!(hir.errors.is_empty(), "{:?}", hir.errors);
    hir.validate_structure(p).unwrap();
    hir.validate_complete().unwrap();
}

#[test]
fn proof_models_specialize_without_runtime_dependencies() {
    let src = "
        struct Row<T> { data: [T; 2] }
        struct Storage<T> { count: i64 }
            model items: Seq<Row<T>> = trusted_model(count)
        struct Window<T> { buf: Storage<T> }
            model contents: Seq<Row<T>> = buf.items
            model len: i64 = seq_len(contents)
            inv valid(len)
        ghost fn valid<T>(v: T) -> bool { ret v == v; }
        ghost fn head<T>(s: Seq<T>) -> T { ret seq_get(s, 0); }
        impl<T> Window<T> {
            ghost fn first(view self) -> T { ret self[0].data[0]; }
        }
        fn inspect<T>(view w: Window<T>)
            req valid(w.len)
            ens valid(old(w)[0].data[0])
            ens valid(head(w.contents).data[0])
            ens valid(w[0].data.len)
        {
            assert(valid(w.first()));
            assert(valid(seq_get(seq_view(w), 0).data[0]));
        }
        fn run(view w: Window<bool>) { inspect(w); }";
    let p = mono(src);
    let window = p.structs.iter().find(|s| s.name == "Window__bool").unwrap();
    assert_eq!(window.fields.len(), 1);
    assert_eq!(window.models[0].ty.display(), "Seq<Row__bool>");
    assert!(!window.models[0].is_ghost);
    assert_eq!(window.invariants[0].to_source(), "valid__i64(len)");
    assert!(struct_names(&p).contains(&"Row__bool"));
    for name in ["valid__i64", "valid__bool", "head__Row__bool"] {
        let f = func(&p, name);
        assert!(f.is_ghost && !f.is_lemma);
    }
    validate_proof_hir(&p);
    let runtime = emit(src, &["run"]).program;
    assert_eq!(fn_names(&runtime), ["inspect__bool", "run"]);
    assert!(!struct_names(&runtime).contains(&"Row__bool"));
}

#[test]
fn ghost_assignments_use_target_types_and_keep_logical_calls() {
    let src = "
        enum Entry<T> { Vacant, Full(T) }
        struct String { n: i64 }
        struct Cell<T> { value: T }
        struct Registry<T> { n: i64 }
            ghost model items: Map<String, Cell<T>> = map_empty()
        ghost fn same<T>(value: T) -> bool { ret value == value; }
        impl<T> Registry<T> {
            fn put(inout self, view key: String, value: Cell<T>)
                ens trusted_model(map_len_spec(self.items) >= 0)
            {
                ghost let status: Entry<T> = Entry::Vacant;
                ghost status = .Full(value.value);
                ghost let history: Seq<Entry<T>> = seq_empty();
                ghost history = seq_push(history, .Vacant);
                ghost self.items = map_put_if_absent(self.items, key, value);
                ghost self.items = map_update_at(self.items, key, value);
                assert(same(map_get(self.items, key).value));
                assert(same(map_value(self, key).value));
                assert(same(map_len_spec(self.items)));
                assert(self.items == self.items);
                ghost let choice: Entry<T> = map_get(map_put_if_absent(map_empty(), key, .Vacant), key);
                ghost let n: i64 = 0;
                ghost n = n + 1;
            }
        }
        fn run(inout r: Registry<bool>, view k: String, v: Cell<bool>) { r.put(k, v); }";
    let p = mono(src);
    let reg = p
        .structs
        .iter()
        .find(|s| s.name == "Registry__bool")
        .unwrap();
    assert_eq!(reg.models[0].ty.display(), "Map<String, Cell__bool>");
    assert!(reg.models[0].is_ghost);
    let put = p
        .functions
        .iter()
        .find(|f| f.method_name.as_deref() == Some("put"))
        .unwrap();
    for (index, target) in [
        (1, "status"),
        (3, "history"),
        (4, "self.items"),
        (5, "self.items"),
    ] {
        let StmtKind::GhostLet {
            name,
            update: true,
            ty: Type::Infer,
            value,
        } = &put.body[index].kind
        else {
            panic!("missing update")
        };
        assert_eq!(name, target);
        if index < 4 {
            assert!(
                value.to_source().contains("Entry__bool::"),
                "{}",
                value.to_source()
            );
        }
    }
    func(&p, "same__bool");
    func(&p, "same__i64");
    validate_proof_hir(&p);
}

#[test]
fn contract_match_preserves_the_specialized_payload_and_false_arm() {
    let p = mono(
        "
        enum Outcome<T,E> { Ok(T), Err(E) }
        ghost fn valid<T>(n: T) -> bool { ret n == n; }
        fn copy<T>(x: Outcome<T, i64>) -> Outcome<T, i64>
            ens match ret { Outcome::Ok(n) => valid(n), Outcome::Err(_) => false }
        { ret x; }
        fn run(x: Outcome<bool, i64>) { copy(x); }",
    );
    let ExprKind::MatchExpr { arms, .. } = &func(&p, "copy__bool").ensures[0].kind else {
        panic!()
    };
    validate_proof_hir(&p);
    assert_eq!(arms.len(), 2);
    assert!(
        matches!(&arms[0].pattern.as_ref().unwrap().kind, ExprKind::EnumVariant { enum_name, .. } if enum_name == "Outcome__bool__i64")
    );
    assert!(
        matches!(&arms[0].body[0].kind, StmtKind::Expr(e) if e.to_source() == "valid__bool(n)")
    );
    assert!(
        matches!(&arms[1].body[0].kind, StmtKind::Expr(e) if matches!(e.kind, ExprKind::Bool(false)))
    );
}

#[test]
fn specialized_proof_statements_do_not_emit_their_arguments() {
    let src = "
        fn identity<T>(v: T) -> T { ret v; }
        pub ghost fn observe<T>(v: T) -> bool { ret v == v; }
        lemma fn justify<T>(v: T) { assert(observe(v)); }
        fn main() { justify(identity(true)); }";
    assert_eq!(
        fn_names(&mono(src)),
        ["identity__bool", "observe__bool", "justify__bool", "main"]
    );
    assert_eq!(fn_names(&emit(src, &["main"]).program), ["main"]);
    assert!(crate::public_instances(&mono(src)).unwrap().is_empty());
}

#[test]
fn projections_require_one_declared_collection() {
    for models in [
        "",
        ", ghost left: Seq<T> = seq_empty(), ghost right: Seq<T> = seq_empty()",
    ] {
        fail(
            &format!(
                "struct Vec<T> {{ x: T{models} }} fn read(view v: Vec<bool>) req vec_at(v, 0) {{}}"
            ),
            "E_PROOF_TYPE",
        );
    }
}

#[test]
fn plain_proof_reads_and_matches_stay_in_their_original_context() {
    let src = "
        struct Block { data: [bool; 2] }
        struct Tape { n: i64, ghost rows: Seq<Block> = seq_empty() }
        enum Flag { Value(bool), Empty }
        ghost fn first(view tape: Tape) -> bool { ret tape[0].data[0]; }
        fn test(view tape: Tape, flag: Flag)
            req tape[0].data[0]
        {
            ghost let ok: bool = tape[0].data[0];
            ghost ok = first(tape);
            assert(match flag { Flag::Value(b) => b == ok, Flag::Empty => false });
        }";
    let p = mono(src);
    let f = func(&p, "test");
    assert_eq!(f.requires[0].to_source(), "vec_at(tape, 0).data[0]");
    assert_eq!(f.body.len(), 3);
    assert!(matches!(
        &f.body[1].kind,
        StmtKind::GhostLet {
            update: true,
            ty: Type::Infer,
            ..
        }
    ));
    let StmtKind::Expr(expr) = &f.body[2].kind else {
        panic!()
    };
    assert!(
        matches!(&expr.kind, ExprKind::Call { args, .. } if matches!(args[0].kind, ExprKind::MatchExpr { .. }))
    );
    assert_eq!(fn_names(&emit(src, &["test"]).program), ["test"]);
    validate_proof_hir(&p);
}

#[test]
fn invalid_runtime_accessors_cannot_shadow_proof_operations() {
    fail(
        "fn map_get<T>(x: T, i: i64) -> T { ret x; }
          fn check() { ghost let m: Map<i64, bool> = map_empty(); assert(map_get(m, 0)); }",
        "E_PROOF_PURITY",
    );
    fail(
        "struct Buffer<T> { ghost items: Seq<T> = seq_empty() }
          fn vec_at<T>(view xs: Buffer<T>, i: i64) -> bool { ret true; }
          fn check(view xs: Buffer<bool>) req xs[0] {}",
        "E_PROOF_PURITY",
    );
}

#[test]
fn concrete_wrapper_runtime_and_proof_indexing_are_distinct() {
    let p = mono(
        "
        struct Tape { flag: bool, ghost data: Seq<bool> = seq_empty() }
        impl Tape {
            pub fn get(view self, i: i64) -> bool { ret self.flag; }
        }
        fn test(view tape: Tape) -> bool
            ens ret == tape[0]
        { ret tape[0]; }",
    );
    let test = func(&p, "test");
    assert_eq!(test.ensures[0].to_source(), "(ret == vec_at(tape, 0))");
    let get = p
        .functions
        .iter()
        .find(|f| f.method_name.as_deref() == Some("get"))
        .unwrap();
    assert!(
        matches!(&test.body[0].kind, StmtKind::Return(e) if matches!(&e.kind, ExprKind::Call {callee, ..} if callee == &get.name))
    );
    validate_proof_hir(&p);
}
