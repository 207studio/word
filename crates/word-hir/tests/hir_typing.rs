use word_ast::ast::{Program, StmtKind};
use word_hir::{
    build_hir, DefKind, HirCallTarget, HirExpr, HirExprKind, HirIssueKind, HirNodeIndex,
    HirProgram, HirStmt, HirStmtKind, HirTy, HirVarRef, IntrinsicKind,
};

fn parse(src: &str) -> Program {
    let tokens = word_parse::lexer::tokenize(src).unwrap();
    word_parse::parser::Parser::new(tokens)
        .parse_program_raw()
        .unwrap()
}

fn complete(program: &Program) -> HirProgram {
    let hir = build_hir(program);
    if let Err(issues) = hir.validate_complete() {
        panic!("{issues:#?}");
    }
    for (decl, f) in program.functions.iter().zip(&hir.fns) {
        HirNodeIndex::for_fn(decl, f).unwrap();
    }
    hir
}

fn typed(src: &str) -> HirProgram {
    complete(&parse(src))
}

fn mono(src: &str) -> HirProgram {
    complete(&word_mono::elaborate_program(&parse(src)).unwrap())
}

fn body<'a>(hir: &'a HirProgram, name: &str) -> &'a [HirStmt] {
    &hir.fn_by_name("", name).unwrap().body
}

fn value(stmt: &HirStmt) -> &HirExpr {
    match &stmt.kind {
        HirStmtKind::Let { value, .. }
        | HirStmtKind::Assign { value, .. }
        | HirStmtKind::FieldAssign { value, .. }
        | HirStmtKind::ElemStore { value, .. } => value,
        HirStmtKind::Return(e) | HirStmtKind::Expr(e) => e,
        other => panic!("statement has no value: {other:?}"),
    }
}

fn local_types(hir: &HirProgram, name: &str) -> Vec<(String, HirTy)> {
    hir.fn_by_name("", name)
        .unwrap()
        .locals
        .iter()
        .map(|l| (l.name.clone(), l.ty.clone()))
        .collect()
}

fn local_ty(hir: &HirProgram, function: &str, name: &str) -> HirTy {
    local_types(hir, function)
        .into_iter()
        .find(|(n, _)| n == name)
        .unwrap()
        .1
}

fn def(hir: &HirProgram, kind: DefKind, name: &str) -> word_hir::DefId {
    hir.defs.lookup(kind, "", name).unwrap()
}

fn array(elem: HirTy, len: usize) -> HirTy {
    HirTy::Array(Box::new(elem), len)
}

fn slice(elem: HirTy) -> HirTy {
    HirTy::Slice(Box::new(elem))
}

fn call_target(e: &HirExpr) -> &HirCallTarget {
    match &e.kind {
        HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => target,
        other => panic!("not a call: {other:?}"),
    }
}

fn intrinsic(e: &HirExpr) -> (IntrinsicKind, &str) {
    match call_target(e) {
        HirCallTarget::Intrinsic(kind, name, _) => (*kind, name),
        other => panic!("not an intrinsic: {other:?}"),
    }
}

#[test]
fn literals_take_the_expected_numeric_type() {
    let hir = typed(
        r#"
        fn take(x: u16, y: f32) {}
        fn f() -> u32 {
            let a = 1;
            let b: u8 = 2;
            let c = 1.5;
            let d: f32 = 2.5;
            let e: [i16; 2] = [1, -2];
            let g = true;
            let h = "hi";
            let i = ();
            take(3, 4.0);
            ret 5;
        }
        "#,
    );
    let tys: Vec<HirTy> = local_types(&hir, "f").into_iter().map(|l| l.1).collect();
    assert_eq!(
        tys,
        [
            HirTy::I64,
            HirTy::U8,
            HirTy::F64,
            HirTy::F32,
            array(HirTy::I16, 2),
            HirTy::Bool,
            slice(HirTy::U8),
            HirTy::Unit,
        ]
    );
    let stmts = body(&hir, "f");
    assert!(matches!(value(&stmts[0]).kind, HirExprKind::Int(1)));
    assert!(matches!(value(&stmts[2]).kind, HirExprKind::Float(_)));
    assert!(matches!(value(&stmts[5]).kind, HirExprKind::Bool(true)));
    assert!(matches!(value(&stmts[6]).kind, HirExprKind::Str(_)));
    assert!(matches!(value(&stmts[7]).kind, HirExprKind::Unit));
    let HirExprKind::Call { args, .. } = &value(&stmts[8]).kind else {
        panic!()
    };
    assert_eq!([&args[0].ty, &args[1].ty], [&HirTy::U16, &HirTy::F32]);
    assert_eq!(value(&stmts[9]).ty, HirTy::U32);
}

#[test]
fn operators_preserve_byte_width_and_adapt_literal_operands() {
    let hir = typed(
        r#"
        fn f(b: u8, w: u32, n: i64, x: f32) {
            let sum = b + b;
            let mixed = b + n;
            let wide = w + 1;
            let lit_left = 1 + w;
            let shifted = w << n;
            let cmp = b == 7;
            let both = cmp && !cmp;
            let neg = -b;
            let cast = 300 as u8;
            let annotated: u64 = 1 + 2;
            let real = x * 2.0;
            let byte = b;
            let shifted_byte = b << n;
        }
        "#,
    );
    let got: Vec<HirTy> = local_types(&hir, "f")
        .into_iter()
        .skip(4)
        .map(|l| l.1)
        .collect();
    assert_eq!(
        got,
        [
            HirTy::U8,
            HirTy::I64,
            HirTy::U32,
            HirTy::U32,
            HirTy::U32,
            HirTy::Bool,
            HirTy::Bool,
            HirTy::U8,
            HirTy::U8,
            HirTy::U64,
            HirTy::F32,
            HirTy::U8,
            HirTy::U8,
        ]
    );
    let stmts = body(&hir, "f");
    let HirExprKind::BinOp(_, _, seven) = &value(&stmts[5]).kind else {
        panic!()
    };
    assert_eq!(seven.ty, HirTy::U8);
    assert!(matches!(value(&stmts[7]).kind, HirExprKind::UnOp(..)));
    assert!(matches!(
        value(&stmts[8]).kind,
        HirExprKind::Cast(_, HirTy::U8)
    ));
    assert_eq!(value(&stmts[11]).ty, HirTy::U8);
}

#[test]
fn names_resolve_with_block_scopes_shadowing_consts_and_ret() {
    let hir = typed(
        r#"
        const SMALL: u8 = 3;
        const NAME: Slice<u8> = "w";
        const ON: bool = true;
        fn f(x: i64) -> i64
            ens ret >= old(x)
        {
            let y = x;
            if ON {
                let y = NAME;
                let z = y;
            }
            let z = y;
            let x = SMALL;
            ret x;
        }
        "#,
    );
    let f = hir.fn_by_name("", "f").unwrap();
    let res = |e: &HirExpr| match &e.kind {
        HirExprKind::Var { res, .. } => *res,
        other => panic!("{other:?}"),
    };
    let HirStmtKind::If {
        then_body, cond, ..
    } = &f.body[1].kind
    else {
        panic!()
    };
    assert_eq!(res(cond), HirVarRef::Const(def(&hir, DefKind::Const, "ON")));
    assert_eq!(cond.ty, HirTy::Bool);
    assert_eq!(value(&then_body[0]).ty, slice(HirTy::U8));
    assert_eq!(value(&then_body[1]).ty, slice(HirTy::U8));
    assert_eq!(res(value(&f.body[2])), HirVarRef::Local(f.locals[1].id));
    assert_eq!(value(&f.body[3]).ty, HirTy::U8);
    assert_eq!(res(value(&f.body[4])), HirVarRef::Local(f.locals[5].id));
    let HirExprKind::BinOp(_, ret, old) = &f.ensures[0].kind else {
        panic!()
    };
    assert_eq!(res(ret), HirVarRef::Ret);
    assert_eq!(intrinsic(old), (IntrinsicKind::Old, "old"));
    assert_eq!(old.ty, HirTy::I64);
}

#[test]
fn arrays_index_store_and_repeat_by_constant() {
    let hir = typed(
        r#"
        fn f(s: Slice<u32>) -> u8 {
            let a: [u8; 4] = [0; N];
            let b = [7; 3];
            let e = a[1];
            let c = [s[0], 5];
            let one = s[0];
            a[2] = 9;
            slice.set(s, 0, 1);
            ret a[0];
        }
        const N: i64 = 4;
        "#,
    );
    assert_eq!(local_ty(&hir, "f", "a"), array(HirTy::U8, 4));
    assert_eq!(local_ty(&hir, "f", "b"), array(HirTy::I64, 3));
    assert_eq!(local_ty(&hir, "f", "e"), HirTy::U8);
    assert_eq!(local_ty(&hir, "f", "c"), array(HirTy::U32, 2));
    assert_eq!(local_ty(&hir, "f", "one"), HirTy::U32);
    let stmts = body(&hir, "f");
    assert!(matches!(
        &value(&stmts[0]).kind,
        HirExprKind::ArrayRepeatConst { len: 4, const_name, .. } if const_name == "N"
    ));
    assert!(matches!(
        value(&stmts[1]).kind,
        HirExprKind::ArrayRepeat(_, 3)
    ));
    assert!(matches!(
        value(&stmts[2]).kind,
        HirExprKind::ElemLoad { .. }
    ));
    assert_eq!(value(&stmts[2]).ty, HirTy::U8);
    assert!(matches!(value(&stmts[3]).kind, HirExprKind::ArrayLit(_)));
    let HirStmtKind::ElemStore {
        elem_ty,
        value: stored,
        index,
        ..
    } = &stmts[5].kind
    else {
        panic!()
    };
    assert_eq!(
        [elem_ty, &stored.ty, &index.ty],
        [&HirTy::U8, &HirTy::U8, &HirTy::I64]
    );
    let set = value(&stmts[6]);
    assert!(matches!(stmts[6].kind, HirStmtKind::Expr(_)));
    assert_eq!(intrinsic(set), (IntrinsicKind::SliceSet, "slice.set"));
    let HirExprKind::Call { args, .. } = &set.kind else {
        panic!()
    };
    assert_eq!(args[2].ty, HirTy::U32);
}

#[test]
fn mem_put_types_the_element_without_narrowing_the_byte_offset() {
    let hir = typed("fn f(p: i64) eff { mem, raw_mem } { mem.put::<u8>(p, 300, 7); }");
    let put = value(&body(&hir, "f")[0]);
    let HirExprKind::Call { args, .. } = &put.kind else {
        panic!()
    };
    assert_eq!(args[1].ty, HirTy::I64);
    assert_eq!(args[2].ty, HirTy::U8);
}

const BOXES: &str = r#"
    struct Pair<T> { first: T, count: u16 }
    fn make<T>(v: T) -> Pair<T> { ret Pair { first: v, count: 1 }; }
    fn read(x: u32) -> u32 {
        let p = make(x);
        let q = make::<u8>(3);
        p.first = 2;
        p.count = 3;
        let n = p.count;
        ret p.first;
    }
"#;

#[test]
fn generic_structs_and_calls_substitute_type_arguments() {
    let hir = typed(BOXES);
    let pair = def(&hir, DefKind::Struct, "Pair");
    let make = def(&hir, DefKind::Fn, "make");
    assert_eq!(
        local_ty(&hir, "read", "p"),
        HirTy::Struct(pair, vec![HirTy::U32])
    );
    assert_eq!(
        local_ty(&hir, "read", "q"),
        HirTy::Struct(pair, vec![HirTy::U8])
    );
    assert_eq!(local_ty(&hir, "read", "n"), HirTy::U16);
    let stmts = body(&hir, "read");
    assert!(matches!(
        call_target(value(&stmts[0])),
        HirCallTarget::Direct(id, args) if *id == make && args == &[HirTy::U32]
    ));
    let HirStmtKind::FieldAssign {
        field_ty,
        value: two,
        ..
    } = &stmts[2].kind
    else {
        panic!()
    };
    assert_eq!([field_ty, &two.ty], [&HirTy::U32, &HirTy::U32]);
    assert!(matches!(
        value(&stmts[5]).kind,
        HirExprKind::FieldAccess(..)
    ));
    assert_eq!(value(&stmts[5]).ty, HirTy::U32);
    let generic = value(&body(&hir, "make")[0]);
    assert!(matches!(generic.kind, HirExprKind::StructLit { .. }));
    assert_eq!(
        generic.ty,
        HirTy::Struct(pair, vec![HirTy::TypeParam("T".to_string())])
    );
}

#[test]
fn monomorphized_generics_are_concrete() {
    let hir = mono(BOXES);
    let p = local_ty(&hir, "read", "p");
    let HirTy::Struct(id, args) = &p else {
        panic!("{p:?}")
    };
    assert!(args.is_empty());
    assert_eq!(hir.struct_by_def(*id).unwrap().fields[0].1, HirTy::U32);
    assert!(hir.fns.iter().all(|f| f.type_params.is_empty()));
}

const EVENTS: &str = r#"
    enum Event { Tick, Data(u8), Big(u32) }
    fn f(e: Event) -> u32 {
        let total: u32 = match e {
            Event::Tick => { 0 }
            Event::Data(b) => { let w = b; 1 }
            Event::Big(v) => { v }
        };
        let guess = match e {
            Event::Tick => { 0 }
            Event::Data(b) => { b }
            Event::Big(v) => { v }
        };
        match e {
            Event::Data(v) => { let inner = v; }
            _ => {}
        }
        let made = Event::Data(4);
        ret total;
    }
"#;

#[test]
fn enum_payloads_bind_per_arm_and_let_match_takes_the_typed_tail() {
    let hir = typed(EVENTS);
    let event = HirTy::Enum(def(&hir, DefKind::Enum, "Event"), Vec::new());
    assert_eq!(local_ty(&hir, "f", "total"), HirTy::U32);
    assert_eq!(local_ty(&hir, "f", "guess"), HirTy::U8);
    assert_eq!(local_ty(&hir, "f", "w"), HirTy::U8);
    assert_eq!(local_ty(&hir, "f", "inner"), HirTy::U8);
    assert_eq!(local_ty(&hir, "f", "made"), event);
    let stmts = body(&hir, "f");
    let HirStmtKind::LetMatch {
        arms, scrutinee, ..
    } = &stmts[0].kind
    else {
        panic!()
    };
    assert_eq!(scrutinee.ty, event);
    assert_eq!(arms[1].binding.as_ref().unwrap().2, HirTy::U8);
    assert_eq!(arms[2].binding.as_ref().unwrap().2, HirTy::U32);
    assert_eq!(value(&arms[0].body[0]).ty, HirTy::U32);
    assert!(matches!(
        arms[0].pattern.as_ref().unwrap().kind,
        HirExprKind::EnumVariant { .. }
    ));
    assert!(matches!(&stmts[2].kind, HirStmtKind::Match { arms, .. } if arms[1].pattern.is_none()));
    assert!(matches!(
        value(&stmts[3]).kind,
        HirExprKind::EnumVariant { .. }
    ));
}

#[test]
fn explicit_match_can_share_synthetic_spans() {
    let mut program = parse(
        "enum Maybe { Yes(i64), No }
         fn f(x: Maybe) -> i64 {
             let y = match x { Maybe::Yes(v) => v, Maybe::No => 0 };
             ret y;
         }",
    );
    let stmt = &mut program.functions[0].body[0];
    let StmtKind::LetMatch { arms, .. } = &mut stmt.kind else {
        panic!()
    };
    for arm in arms {
        arm.pattern.as_mut().unwrap().span = stmt.span;
    }
    complete(&program).validate_structure(&program).unwrap();
}

#[test]
fn surface_control_expressions_keep_their_shape() {
    let program = parse(
        r#"
        enum Option<T> { None, Some(T) }
        fn pick(c: bool, o: Option<u32>) -> Option<u32> {
            let a: u16 = if c { 1 } else { 2 };
            let b = match o { Option::Some(v) => { v } Option::None => { 0 } };
            let d = o?;
            let e = if c { Option::None } else { o };
            let g = [match o { Option::Some(v) => { v } Option::None => { 7 } }];
            ret Option::Some(d);
        }
        "#,
    );
    let hir = build_hir(&program);
    assert!(hir.errors.is_empty());
    HirNodeIndex::for_fn(&program.functions[0], &hir.fns[0]).unwrap();
    let issues = hir.validate_complete().unwrap_err();
    assert_eq!(issues.len(), 1);
    assert_eq!(issues[0].span, value(&hir.fns[0].body[2]).span);
    assert!(issues[0].detail.contains("unexpanded `?`"));
    hir.validate_structure(&program).unwrap();
    let option = def(&hir, DefKind::Enum, "Option");
    let of = |t| HirTy::Enum(option, vec![t]);
    assert_eq!(local_ty(&hir, "pick", "a"), HirTy::U16);
    assert_eq!(local_ty(&hir, "pick", "b"), HirTy::U32);
    assert_eq!(local_ty(&hir, "pick", "d"), HirTy::U32);
    assert_eq!(local_ty(&hir, "pick", "e"), of(HirTy::U32));
    let stmts = body(&hir, "pick");
    assert!(matches!(value(&stmts[0]).kind, HirExprKind::If { .. }));
    assert!(matches!(stmts[1].kind, HirStmtKind::LetMatch { .. }));
    let HirExprKind::ArrayLit(elems) = &value(&stmts[4]).kind else {
        panic!()
    };
    assert!(matches!(elems[0].kind, HirExprKind::Match { .. }));
    assert_eq!(elems[0].ty, HirTy::U32);
    assert!(matches!(value(&stmts[2]).kind, HirExprKind::Try(_)));
    assert_eq!(value(&stmts[5]).ty, of(HirTy::U32));
}

const SHAPES: &str = r#"
    iface Area { fn area(view self) -> u32; }
    struct Square { side: u32 }
    impl Area for Square { fn area(view self) -> u32 { ret self.side; } }
    fn measure<T: Area>(view s: T) -> u32 { ret s.area(); }
    fn main(s: Slice<u8>) -> u32 {
        let q = Square { side: 2 };
        let n = s.len();
        let direct = q.area();
        ret measure(q) + direct;
    }
"#;

#[test]
fn method_calls_resolve_to_impls_or_iface_requirements() {
    let hir = typed(SHAPES);
    let iface = def(&hir, DefKind::Iface, "Area");
    let generic = value(&body(&hir, "measure")[0]);
    assert!(matches!(generic.kind, HirExprKind::MethodCall { .. }));
    assert_eq!(generic.ty, HirTy::U32);
    assert!(matches!(
        call_target(generic),
        HirCallTarget::Iface { iface: id, method_name, type_args }
            if *id == iface && method_name == "area"
                && type_args == &[HirTy::TypeParam("T".to_string())]
    ));
    let stmts = body(&hir, "main");
    assert_eq!(
        intrinsic(value(&stmts[1])),
        (IntrinsicKind::SliceLen, "slice.len")
    );
    let HirCallTarget::Direct(id, _) = call_target(value(&stmts[2])) else {
        panic!()
    };
    assert!(hir.fn_by_def(*id).unwrap().name.ends_with("__m_area"));
    assert_eq!(local_ty(&hir, "main", "direct"), HirTy::U32);
}

#[test]
fn monomorphized_iface_calls_are_direct() {
    let hir = mono(SHAPES);
    let targets: Vec<&HirCallTarget> = hir
        .fns
        .iter()
        .filter(|f| f.name.starts_with("measure"))
        .map(|f| call_target(value(&f.body[0])))
        .collect();
    assert!(matches!(targets[..], [HirCallTarget::Direct(..)]));
}

#[test]
fn builtins_have_their_table_types() {
    let hir = typed(
        r#"
        fn work(x: u32) -> i64 { ret 0; }
        fn f(a: [u32; 4], s: Slice<u8>, w: u32) {
            let lo = min(w, 3);
            let byte = slice.load_u8(s, 0);
            let sub = slice.sub(s, 0, 1);
            let items = slice.from_array(a);
            let got = slice.get(items, 0);
            let size = mem.size_of::<u32>();
            let taken = mem.take::<u16>(0, 0);
            let region = mem.slice::<u32>(0, 1);
            let file = fs.open("x", 0, 0);
            let conn = net.tcp_accept(1);
            let own t = thread.spawn(work, 7);
            let done = thread.join(t);
        }
        "#,
    );
    let got: Vec<HirTy> = local_types(&hir, "f")
        .into_iter()
        .skip(3)
        .map(|l| l.1)
        .collect();
    let resource = |name, state: &str| HirTy::Resource {
        def: def(&hir, DefKind::Resource, name),
        state: state.to_string(),
    };
    let result = |name| HirTy::Enum(def(&hir, DefKind::Enum, name), Vec::new());
    assert_eq!(
        got,
        [
            HirTy::U32,
            HirTy::U8,
            slice(HirTy::U8),
            slice(HirTy::U32),
            HirTy::U32,
            HirTy::I64,
            HirTy::U16,
            slice(HirTy::U32),
            result("FileResult"),
            result("TcpStreamResult"),
            resource("Thread", "Running"),
            HirTy::I64,
        ]
    );
    let stmts = body(&hir, "f");
    assert_eq!(value(&stmts[1]).ty, HirTy::U8);
    let HirExprKind::Call { args, .. } = &value(&stmts[10]).kind else {
        panic!()
    };
    let work = def(&hir, DefKind::Fn, "work");
    assert!(
        matches!(&args[0].kind, HirExprKind::Var { res: HirVarRef::Const(d), .. } if *d == work)
    );
    assert_eq!(args[1].ty, HirTy::U32);
    let file = hir
        .enum_by_def(def(&hir, DefKind::Enum, "FileResult"))
        .unwrap();
    assert_eq!(file.variants[0].payload, Some(resource("File", "Open")));
    assert_eq!(hir.builtin_enums().len(), 3);
    assert_eq!(hir.builtin_resources().len(), 4);
}

#[test]
fn a_user_function_shadows_a_bare_builtin_name() {
    let hir = typed(
        r#"
        fn min(a: i64, b: i64) -> bool { ret a < b; }
        fn f() { let x = min(1, 2); }
        "#,
    );
    let min = def(&hir, DefKind::Fn, "min");
    assert!(
        matches!(call_target(value(&body(&hir, "f")[0])), HirCallTarget::Direct(d, _) if *d == min)
    );
    assert_eq!(local_ty(&hir, "f", "x"), HirTy::Bool);
}

#[test]
fn every_statement_kind_has_its_own_variant() {
    let program = parse(
        r#"
        resource Door [Closed, Open]
        fn f(own d: Door@Closed, n: i64) -> i64 {
            let own e: Door@Closed = new Door@Closed;
            let i = 0;
            while i < n
                inv i >= 0
                dec n - i
            {
                if i == 3 { break; }
                i = i + 1;
            }
            transition d -> Open;
            consume d;
            consume e;
            ret i;
        }
        "#,
    );
    let hir = complete(&program);
    let door = def(&hir, DefKind::Resource, "Door");
    let f = &hir.fns[0];
    let closed = HirTy::Resource {
        def: door,
        state: "Closed".to_string(),
    };
    assert_eq!(f.locals[2].ty, closed);
    assert!(matches!(
        value(&f.body[0]).kind,
        HirExprKind::NewResource { .. }
    ));
    let HirStmtKind::While {
        test_prefix,
        cond,
        invariants,
        decreases,
        body,
    } = &f.body[2].kind
    else {
        panic!()
    };
    assert!(test_prefix.is_empty());
    assert_eq!(cond.ty, HirTy::Bool);
    assert_eq!(invariants[0].ty, HirTy::Bool);
    assert_eq!(decreases.as_ref().unwrap().ty, HirTy::I64);
    assert!(matches!(&body[0].kind, HirStmtKind::If { then_body, .. }
        if matches!(then_body[0].kind, HirStmtKind::Break)));
    assert!(matches!(
        body[1].kind,
        HirStmtKind::Assign {
            target: HirVarRef::Local(_),
            ..
        }
    ));
    assert!(matches!(
        &f.body[3].kind,
        HirStmtKind::Transition { root, new_state, .. }
            if *root == HirVarRef::Local(f.locals[0].id) && new_state == "Open"
    ));
    assert!(matches!(f.body[4].kind, HirStmtKind::Consume { .. }));
    assert!(matches!(f.body[6].kind, HirStmtKind::Return(_)));
    assert_eq!(f.body.len(), program.functions[0].body.len());
}

#[test]
fn externs_drops_and_struct_specs_are_typed() {
    let program = parse(
        r#"
        extern "C" { fn putchar(c: i32) -> i32 eff {ffi}; }
        opaque struct Buf { cap: u32 }
        model room: u32 = cap
        inv room <= 64
        drop Buf(self) eff {ffi} { let r = putchar(65); }
        fn f(b: Buf) -> u32 ens ret == b.room { ret b.cap; }
        "#,
    );
    let hir = complete(&program);
    let buf = def(&hir, DefKind::Struct, "Buf");
    let strukt = hir.struct_by_def(buf).unwrap();
    assert_eq!(strukt.models[0].expr.as_ref().unwrap().ty, HirTy::U32);
    assert_eq!(strukt.invariants[0].ty, HirTy::Bool);
    let drop = hir.drop_for_type(buf).unwrap();
    assert_eq!(strukt.drop, Some(drop.def));
    assert_eq!(
        drop.locals[drop.self_local.0 as usize].ty,
        HirTy::Struct(buf, Vec::new())
    );
    let putchar = def(&hir, DefKind::ExternFn, "putchar");
    assert_eq!(hir.externs[0].def, putchar);
    assert!(
        matches!(call_target(value(&drop.body[0])), HirCallTarget::Direct(d, _) if *d == putchar)
    );
    assert_eq!(value(&drop.body[0]).ty, HirTy::I32);
    HirNodeIndex::for_drop(&program.drops[0], drop).unwrap();
}

#[test]
fn refinements_bind_the_refined_value() {
    let hir = typed(
        r#"
        fn f(x: u32 {v > 0}) -> u32 {v >= x} {
            let y: u32 {v < 9} = x;
            ret y;
        }
        "#,
    );
    let f = &hir.fns[0];
    let subject = |e: &HirExpr| match &e.kind {
        HirExprKind::BinOp(_, l, _) => match &l.kind {
            HirExprKind::Var { res, .. } => (*res, l.ty.clone()),
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    };
    let param = f.params[0].refinement.as_ref().unwrap();
    assert_eq!(
        subject(param),
        (HirVarRef::Local(f.params[0].local), HirTy::U32)
    );
    assert_eq!(
        subject(f.ret_refinement.as_ref().unwrap()),
        (HirVarRef::Ret, HirTy::U32)
    );
    let HirStmtKind::Let {
        local, refinement, ..
    } = &f.body[0].kind
    else {
        panic!()
    };
    assert_eq!(
        subject(refinement.as_ref().unwrap()),
        (HirVarRef::Local(*local), HirTy::U32)
    );
}

#[test]
fn invalid_programs_report_issues_instead_of_panicking() {
    let mut program = parse(
        r#"
        fn f(x: i64) -> i64 {
            let a = nowhere(x);
            let b = ghost + 1;
            ret b.field;
        }
        "#,
    );
    program.functions[0].params[0].ty = word_ast::ast::Type::Struct("Missing".to_string());
    let hir = build_hir(&program);
    assert_eq!(hir.count_unresolved_calls(), 1);
    assert!(hir.count_unknown_types() > 0);
    let issues = hir.validate_complete().unwrap_err();
    assert!(issues.iter().any(|i| i.kind == HirIssueKind::BuildError));
    assert!(issues.iter().all(|i| i.function == "f"));
}

#[test]
fn the_node_index_rejects_foreign_trees() {
    let one = parse("fn f() -> i64 { ret 1; }");
    let two = parse("fn f() -> i64 { let a = 2; ret a; }");
    let hir = build_hir(&one);
    let error = HirNodeIndex::for_fn(&two.functions[0], &hir.fns[0])
        .err()
        .unwrap();
    assert_eq!(error.code, "E_HIR_MIRROR");
    let index = HirNodeIndex::for_fn(&one.functions[0], &hir.fns[0]).unwrap();
    assert!(index.expr(word_hir::HirExprId(1)).is_none());
    assert!(index.stmt(word_hir::HirStmtId(1)).is_none());
    assert_eq!(
        index.stmt(word_hir::HirStmtId(0)).map(|s| s.span),
        Some(one.functions[0].body[0].span)
    );
}

#[test]
fn long_operator_chains_and_growing_generics_stay_bounded() {
    let chain = |term: &str| vec![term; 2000].join(" + ");
    let hir = typed(&format!(
        "fn f(x: u32) {{ let a: u32 = {}; let b = x + {}; let c = {}; }}",
        chain("1"),
        chain("x"),
        chain("1"),
    ));
    assert_eq!(local_ty(&hir, "f", "a"), HirTy::U32);
    assert_eq!(local_ty(&hir, "f", "b"), HirTy::U32);
    assert_eq!(local_ty(&hir, "f", "c"), HirTy::I64);

    let mut grow = "struct Pair<A, B> { a: A, b: B } fn pair<T>(x: T, y: T) -> Pair<T, T> { ret Pair { a: x, b: y }; } fn f() { let x0 = 1;".to_string();
    for i in 1..12 {
        grow.push_str(&format!(" let x{i} = pair(x{p}, x{p});", p = i - 1));
    }
    grow.push('}');
    assert!(build_hir(&parse(&grow)).validate_complete().is_err());
}

#[test]
fn loop_places_preserve_bindings_versions_and_typed_projections() {
    use word_hir::{LoopVersion, Place, Projection};

    let hir = typed(
        r#"
        struct Buf { len: i64, data: Slice<u8> }
        fn f(b: Buf, i: i64) -> i64 {
            let start = i;
            let i = b.len;
            let size = b.data.len;
            let same = b.data.len();
            let other = slice.len(b.data);
            let byte = b.data[i];
            let ptr = b.data.ptr;
            let empty = b.data.is_empty();
            ret i;
        }
        "#,
    );
    let f = hir.fn_by_name("", "f").unwrap();
    let head = |at: usize| hir.integer_place(value(&f.body[at]), LoopVersion::Head);
    let b = Place::head(f.params[0].local);
    let i = f.params[1].local;
    assert_eq!(head(0), Some(Place::head(i)));
    assert_eq!(
        hir.integer_place(value(&f.body[0]), LoopVersion::Entry),
        Some(Place::entry(i))
    );
    assert_ne!(Place::entry(i), Place::head(i));
    assert_eq!(
        head(1),
        Some(b.clone().project(Projection::Field("len".into())))
    );
    let length = b
        .project(Projection::Field("data".into()))
        .project(Projection::Length);
    for at in 2..=4 {
        assert_eq!(head(at).as_ref(), Some(&length));
    }
    for at in 5..=7 {
        assert_eq!(head(at), None);
    }
    assert_ne!(head(8).unwrap().root, i);
}

#[test]
fn indexed_field_and_continue_keep_typed_paths() {
    let p = parse(
        "struct Inner { n: u8 } struct Cell { inner: Inner }
        fn set(inout cells: Slice<Cell>, b: bool) { while b { cells[0].inner.n = 1; continue; } }",
    );
    let mut h = complete(&p);
    h.validate_structure(&p).unwrap();
    let HirStmtKind::While { body, .. } = &mut h.fns[0].body[0].kind else {
        panic!()
    };
    assert!(matches!(body[1].kind, HirStmtKind::Continue));
    let HirStmtKind::ElemStore {
        fields,
        elem_ty,
        value,
        ..
    } = &mut body[0].kind
    else {
        panic!()
    };
    assert_eq!(fields, &["inner", "n"]);
    assert!(matches!(elem_ty, HirTy::Struct(..)));
    assert_eq!(value.ty, HirTy::U8);
    fields.pop();
    assert!(h.validate_structure(&p).is_err());
}

#[test]
fn tuple_locals_infer_field_types_before_and_after_specialization() {
    let src = "fn split(x: f32) -> i64 {
        let t = (x, true);
        let (a, b) = t;
        let y = fmt.float_byte(a, 0);
        ret y;
    }";
    for h in [typed(src), mono(src)] {
        let locals = local_types(&h, "split");
        for (name, ty) in [("a", HirTy::F32), ("b", HirTy::Bool), ("y", HirTy::I64)] {
            assert!(locals.contains(&(name.into(), ty)), "{locals:?}");
        }
        assert!(matches!(
            &value(&body(&h, "split")[4]).kind,
            HirExprKind::Call {
                target: HirCallTarget::Intrinsic(IntrinsicKind::FloatByte, _, _),
                ..
            }
        ));
    }
}

#[test]
fn lexical_ids_survive_clones_with_identical_statement_and_expression_spans() {
    let mut program = parse("fn f(x:i64) -> i64 {if true {let y=x;} else {let y=x;} ret x}");
    let StmtKind::If {
        then_body,
        else_body,
        ..
    } = &mut program.functions[0].body[0].kind
    else {
        panic!()
    };
    *else_body = then_body.clone();
    let hir = build_hir(&program);
    let cloned = program.clone();
    let index = HirNodeIndex::for_fn(&cloned.functions[0], &hir.fns[0]).unwrap();
    let local = |i| match &index.stmt(word_hir::HirStmtId(i)).unwrap().kind {
        HirStmtKind::Let { local, .. } => *local,
        _ => panic!(),
    };
    assert_ne!(local(1), local(2));
    assert_eq!(
        index.expr(word_hir::HirExprId(1)).unwrap().span,
        index.expr(word_hir::HirExprId(2)).unwrap().span
    );
}

#[test]
fn projected_borrows_keep_the_exact_byte_type_and_mode() {
    let p = parse(
        "struct Byte { n: u8 }
        fn read(view b: Byte) -> view u8 { ret b.n; }
        fn edit(inout b: Byte) -> inout u8 { ret b.n; }
        fn test(inout b: Byte) {
            let x = read(b);
            let y = edit(b);
            let inout z = b.n;
        }",
    );
    let hir = complete(&p);
    hir.validate_structure(&p).unwrap();
    let modes: Vec<_> = hir.fns[2]
        .body
        .iter()
        .map(|s| {
            let HirStmtKind::Let { ownership, ty, .. } = &s.kind else {
                panic!()
            };
            assert_eq!(*ty, HirTy::U8);
            *ownership
        })
        .collect();
    use word_ast::Ownership::{Inout, View};
    assert_eq!(modes, [View, Inout, Inout]);
}

#[test]
fn bit_reinterpretation_checks_argument_width_and_preserves_the_wide_literal() {
    let p = parse("fn f() -> u64 {ret bits_i64_to_u64(bits_u64_to_i64(18446744073709551615));}");
    let hir = complete(&p);
    hir.validate_structure(&p).unwrap();
    let HirStmtKind::Return(e) = &hir.fns[0].body[0].kind else {
        panic!()
    };
    assert_eq!(e.ty, HirTy::U64);
    let HirExprKind::Call {
        target: HirCallTarget::Intrinsic(IntrinsicKind::Other, _, _),
        args,
    } = &e.kind
    else {
        panic!()
    };
    assert_eq!(args[0].ty, HirTy::I64);
    let HirExprKind::Call { args, .. } = &args[0].kind else {
        panic!()
    };
    assert_eq!(args[0].ty, HirTy::U64);
    assert!(
        matches!(args[0].kind,HirExprKind::SpecInt(word_ast::BoundLit(n)) if n==i128::from(u64::MAX))
    );
    for call in [
        "bits_i64_to_u64(true)",
        "bits_u64_to_i64()",
        "bits_u64_to_i64(1,2)",
        "bits_i64_to_u64(18446744073709551615)",
    ] {
        let p = parse(&format!("fn f() {{ {call}; }}"));
        assert!(build_hir(&p).validate_complete().is_err(), "{call}");
    }
}
