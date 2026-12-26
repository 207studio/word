use word_ast::*;
use word_parse::Parser;
use word_surface::resolve_surface;

fn parse(text: &str) -> Result<Program, String> {
    Parser::from_snapshot(&SourceSnapshot::new(12, text))?.parse_program()
}

fn expression(text: &str) -> Result<Expr, String> {
    Parser::from_snapshot(&SourceSnapshot::new(12, text))?.parse_complete_expr()
}

#[test]
fn synthesize_once_in_numeric_order() {
    let p = parse(
        "enum Event { Change(i64, bool), Stop }
        type Pair = (i64, bool)
        fn id<T>(x: T) -> T { ret x }
        fn get(x: Pair) -> ((i64, bool), i64, i64) {
            let v = id<(i64, bool)>((1, true))
            let big = (0,1,2,3,4,5,6,7,8,9,10)
            ret (x, big.10, v.0)
        }",
    )
    .unwrap();
    assert_eq!(
        p.structs
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>(),
        ["__word_tuple2", "__word_tuple3", "__word_tuple11"]
    );
    for decl in &p.structs {
        assert_eq!(tuple_arity(&decl.name), Some(decl.fields.len()));
        assert!(decl.is_pub);
        for (i, (field, ty)) in decl.fields.iter().enumerate() {
            assert_eq!(field, &i.to_string());
            assert_eq!(decl.type_params[i], format!("T{i}"));
            assert_eq!(ty, &Type::TypeParam(format!("T{i}")));
        }
    }
    assert_eq!(
        p.enums[0].variants[0].payload.as_ref().unwrap().display(),
        "(i64, bool)"
    );
    assert_eq!(p.functions[1].ret_ty.display(), "((i64, bool), i64, i64)");
}

#[test]
fn round_trip_source_hides_synthetic_bindings() {
    for text in [
        "|| { let (a, b) = pair(); ret (b, a) }",
        "|p: (i64, bool)| -> (bool, i64) { let (x, _) = p; ret (false, x) }",
        "|p| match p { E::Pair(x, y) => { (y, x) }, .Empty => { (0, 0) } }",
        "|| { while true { continue }; a[i].p.0 = x.0.1 }",
        "E::<(i64, bool)>::Pair(1, (true, 2))",
        ".Pair(1, false)",
        "(p.0, (false, 1)).1.0",
    ] {
        let source = expression(text).unwrap().to_source();
        assert_eq!(source, text);
        assert_eq!(expression(&source).unwrap().to_source(), source);
    }
}

#[test]
fn projections_evaluate_each_operand_once() {
    let p = parse(
        "enum Event { Pair(i64, bool), Empty }
    fn f(ev: Event) {
        let (a,b) = make()
        match ev { Event::Pair(x,y) => { use_pair(x,y) }, _ => {} }
    }",
    )
    .unwrap();
    let body = &p.functions[0].body;
    assert_eq!(body.len(), 4);
    let StmtKind::Let { name, value, .. } = &body[0].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "make()");
    assert_eq!(unpack_arity(name), Some(2));
    let StmtKind::Match { arms, .. } = &body[3].kind else {
        panic!()
    };
    let arm = &arms[0];
    let temp = arm.binding.as_deref().unwrap();
    assert_ne!(temp, name);
    assert_eq!(unpack_arity(temp), Some(2));
    for (base, block, bindings) in [
        (name.as_str(), &body[1..], ["a", "b"]),
        (temp, &arm.body[..], ["x", "y"]),
    ] {
        for (i, expected) in bindings.iter().enumerate() {
            let StmtKind::Let { name, value, .. } = &block[i].kind else {
                panic!()
            };
            assert_eq!(name, expected);
            assert_eq!(value.to_source(), format!("{base}.{i}"));
        }
    }
}

#[test]
fn tuple_context_flows_to_variant_arguments_and_indexed_fields() {
    let mut p = parse(
        "enum State { On, Off }
        enum Event<T> { Change(T, State) }
        struct Cell { state: State, n: u8{0..=5} = 1 }
        fn f(a: Slice<Cell>, i: i64) -> Event<u8> {
            a[i].state = .On
            let v: (State, u8) = (.Off, 2)
            ret .Change(v.1, .On)
        }",
    )
    .unwrap();
    resolve_surface(&mut p).unwrap();
    let cell = &p.structs[0];
    assert!(cell.field_ranges[0].is_none());
    let range = cell.field_ranges[1].as_ref().unwrap();
    assert_eq!(range.to_source(), "0..=5");
    assert_eq!(range.range_spec().unwrap().subject, Subject::Binding(()));
    assert_eq!(cell.defaults[1].as_ref().unwrap().to_source(), "1");
    let b = &p.functions[0].body;
    let StmtKind::IndexAssign {
        array,
        index,
        fields,
        value,
    } = &b[0].kind
    else {
        panic!()
    };
    assert_eq!(array, "a");
    assert_eq!(index.to_source(), "i");
    assert_eq!(fields, &["state"]);
    assert_eq!(value.to_source(), "State::On");
    let StmtKind::Let { value, .. } = &b[1].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "(State::Off, 2)");
    let StmtKind::Return(e) = &b[2].kind else {
        panic!()
    };
    assert_eq!(e.to_source(), "Event::<u8>::Change(v.1, State::On)");
}

#[test]
fn reject_reserved_names_and_incompatible_arities() {
    for src in [
        "fn f() { let __word_unpack2_0 = (1,2) }",
        "struct __word_tuple2 { x: i64 }",
        "fn f() { let x = __word_unpack2_1.0 }",
        "struct X__word_tuple2 { x: i64 }",
        "fn f(x: (i64,)) {}",
        "fn f() { let a = (1,) }",
        "fn f() { let (x) = 1 }",
        "fn f() { let (x,x) = (1,2) }",
        "fn f() { let (x,y) = (1,2,3) }",
        "fn f(x: i64) { let (a,b) = x }",
        "enum E { A(i64,bool) } fn f(x: E) { match x { E::A(a,b,c) => {} } }",
        "enum E { A(i64,bool) } fn f() -> E { ret E::A(1,true,false) }",
        "enum E { A(i64,bool) } fn f() -> E { ret E::A(1) }",
        "enum E { A(i64) } fn f() -> E { ret E::A(1,true) }",
    ] {
        assert!(parse(src).is_err(), "{src}");
    }
}

#[test]
fn generic_closure_result_and_try_provide_variant_context() {
    let mut p = parse(
        "enum Result<T,E> { Ok(T), Err(E) }
        enum AppErr { Io(i64) }
        impl<T,E> Result<T,E> {
            fn map_err<U,F: FnOnce(own E) -> U>(own self, f: F) -> Result<T,U> {
                ret match self { .Ok(x) => .Ok(x), .Err(e) => .Err(f(e)) }
            }
        }
        fn load() -> Result<(i64, bool), i64> { ret .Err(1) }
        fn run() -> Result<bool, AppErr> {
            let (x,y) = load().map_err(|e| .Io(e))?
            let z = load().map_err(|e| AppErr::Io(e))?
            ret .Ok(z.1)
        }",
    )
    .unwrap();
    resolve_surface(&mut p).unwrap();
    let body = &p.functions.last().unwrap().body;
    for i in [0, 3] {
        let StmtKind::Let { value, .. } = &body[i].kind else {
            panic!()
        };
        let ExprKind::Try(inner) = &value.kind else {
            panic!()
        };
        let ExprKind::Call { callee, args, .. } = &inner.kind else {
            panic!()
        };
        assert_eq!(callee, "Result__m_map_err");
        assert_eq!(args[1].to_source(), "|e| AppErr::Io(e)");
    }
}

#[test]
fn partial_tuple_context_resolves_known_positions_without_freezing_inference() {
    let p = parse(
        "enum Flag { Off, On }
        enum Event<T> { Pair(T, Flag) }
        fn use_pair<T>(p: (T,Flag)) {}
        fn f() {
            let p = Event::Pair(3,.On)
            use_pair((4, .Off))
            match p { .Pair(a,b) => { let ok = b == .On } }
        }",
    )
    .unwrap();
    let b = &p.functions[1].body;
    let StmtKind::Let { value, .. } = &b[0].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "Event::Pair(3, Flag::On)");
    let StmtKind::Expr(e) = &b[1].kind else {
        panic!()
    };
    assert_eq!(e.to_source(), "use_pair((4, Flag::Off))");
}

#[test]
fn infer_tuple_valued_callback_then_resolve_projection_method() {
    let p = parse(
        "struct Cell { value: i64 }
        impl Cell { fn read(self) -> i64 { ret self.value } }
        fn adapt<T,U,F: FnOnce(T) -> U>(v: T, f: F) -> U { ret f(v) }
        fn run() -> i64 {
            let p = adapt((3,0), |x| (x.0, Cell {value:x.1}))
            ret p.1.read()
        }",
    )
    .unwrap();
    let StmtKind::Return(value) = &p.functions.last().unwrap().body[1].kind else {
        panic!()
    };
    assert_eq!(value.to_source(), "Cell__m_read(p.1)");
}

#[test]
fn projections_after_match_and_lowercase_variant_declarations() {
    let p = parse(
        "fn f() -> i64 {
        let x = E::pair(0,true)
        let y = match x { .pair(a,b) => (a,b) }.0
        ret match true { true => (y,false), _ => (1,true) }.0
    }
    enum E { pair(i64,bool) }",
    )
    .unwrap();
    let body = &p.functions[0].body;
    assert!(
        matches!(&body[0].kind,StmtKind::Let {value:Expr {kind:ExprKind::EnumVariant {variant,..},..},..} if variant == "pair")
    );
    assert!(
        matches!(&body.last().unwrap().kind,StmtKind::Return(Expr {kind:ExprKind::FieldAccess(_,field),..}) if field == "0")
    );
}

#[test]
fn float_intrinsic_does_not_reserve_fmt_as_a_receiver() {
    let intrinsic = expression("fmt.float_byte(1.5, 1)").unwrap();
    assert!(matches!(intrinsic.kind,ExprKind::Call {callee,..} if callee == "fmt.float_byte"));
    assert!(matches!(
        expression("fmt.write()").unwrap().kind,
        ExprKind::MethodCall { .. }
    ));
}

#[test]
fn shared_type_parameters_propagate_enum_context_across_tuple_members() {
    let p = parse(
        "enum E { A, B } enum D<T> { Pair(T,T) }
        fn first<T>(x:T,pair:(T,i64)) -> i64 { ret pair.1 }
        fn identity<T>(x:T) -> T { ret x }
        fn f() {
            let a = first(E::A,(.B,0))
            let b = D::Pair(E::A,.B)
            let c: (E,i64) = identity((.A,0))
        }",
    )
    .unwrap();
    let expected = [
        "first(E::A, (E::B, 0))",
        "D::Pair(E::A, E::B)",
        "identity((E::A, 0))",
    ];
    for (s, text) in p.functions.last().unwrap().body.iter().zip(expected) {
        let StmtKind::Let { value, .. } = &s.kind else {
            panic!()
        };
        assert_eq!(value.to_source(), text);
    }
}
