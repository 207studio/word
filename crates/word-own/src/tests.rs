use super::*;
use std::sync::mpsc;
use std::time::Duration;

const LEVELS: usize = 40;
const EXACT_ROOT: usize = LEVELS - DEPTH_LIMIT + 1;

fn span() -> Span {
    Span::new(1, 1)
}

fn strukt(name: &str, fields: Vec<Type>) -> StructDecl {
    StructDecl {
        view_fields: Vec::new(),
        is_pub: false,
        crate_name: "pkg".into(),
        name: name.into(),
        field_ranges: Vec::new(),
        defaults: fields.iter().map(|_| None).collect(),
        fields: fields
            .into_iter()
            .enumerate()
            .map(|(i, t)| (format!("f{i}"), t))
            .collect(),
        is_opaque: false,
        models: vec![],
        invariants: vec![],
        type_params: vec![],
        mono_origin: None,
        instance_args: Vec::new(),
        span: span(),
    }
}

fn enom(name: &str, payloads: Vec<Type>) -> EnumDecl {
    EnumDecl {
        is_pub: false,
        crate_name: "pkg".into(),
        name: name.into(),
        variants: payloads
            .into_iter()
            .enumerate()
            .map(|(i, t)| EnumVariantDecl {
                name: format!("V{i}"),
                discriminant: i as i64,
                payload: Some(t),
            })
            .collect(),
        type_params: vec![],
        mono_origin: None,
        span: span(),
    }
}

fn node(enums: bool, level: usize) -> Type {
    let name = format!("N{level}");
    if enums {
        Type::Enum(name)
    } else {
        Type::Struct(name)
    }
}

fn dag(enums: bool, leaf: Type, effect: &str) -> Program {
    let mut p = Program::default();
    for level in 0..=LEVELS {
        let members = if level == LEVELS {
            vec![leaf.clone()]
        } else {
            vec![node(enums, level + 1), node(enums, level + 1)]
        };
        let name = format!("N{level}");
        if enums {
            p.enums.push(enom(&name, members));
        } else {
            p.structs.push(strukt(&name, members));
        }
    }
    p.drops.push(DropDecl {
        crate_name: "pkg".into(),
        type_name: format!("N{LEVELS}"),
        type_params: vec![],
        self_name: "self".into(),
        effects: vec![effect.into()],
        body: vec![],
        mono_origin: None,
        span: span(),
    });
    p
}

fn finishes(check: impl FnOnce() + Send + 'static) {
    let (done, wait) = mpsc::channel();
    let worker = std::thread::spawn(move || {
        check();
        let _ = done.send(());
    });
    if let Err(mpsc::RecvTimeoutError::Timeout) = wait.recv_timeout(Duration::from_secs(20)) {
        panic!("type walk is not linear in the number of distinct types");
    }
    worker.join().unwrap();
}

fn slice_of(t: Type) -> Type {
    Type::Slice(Box::new(t))
}

fn check_slice_walks(enums: bool) {
    finishes(move || {
        let cases = [
            (Type::I64, false, false, false),
            (slice_of(Type::U8), true, true, false),
            (Type::TypeParam("T".into()), false, true, false),
            (slice_of(slice_of(Type::U8)), true, true, true),
        ];
        for (leaf, slice, slice_or_tp, nested) in cases {
            let program = dag(enums, leaf, "io");
            let table = TypeTable::new(&program);
            let inner = node(enums, EXACT_ROOT + 3);
            assert_eq!(table.contains_slice("pkg", &inner, 0), slice);
            assert_eq!(table.contains_slice_or_tp("pkg", &inner, 0), slice_or_tp);
            assert_eq!(table.contains_slice_of_slice("pkg", &inner, 0), nested);
            let root = node(enums, 0);
            assert!(table.contains_slice("pkg", &root, 0));
            assert!(table.contains_slice_or_tp("pkg", &root, 0));
            assert!(table.contains_slice_of_slice("pkg", &root, 0));
        }
    });
}

#[test]
fn struct_dag_slice_walks_are_linear() {
    check_slice_walks(false);
}

#[test]
fn enum_dag_slice_walks_are_linear() {
    check_slice_walks(true);
}

#[test]
fn drop_dag_walk_is_linear() {
    finishes(|| {
        for enums in [false, true] {
            for (effect, frees) in [("io", false), ("mem", true), ("raw_mem", true)] {
                let program = dag(enums, Type::I64, effect);
                let table = TypeTable::new(&program);
                assert_eq!(
                    table.drop_may_free("pkg", &node(enums, EXACT_ROOT), 0),
                    frees
                );
                assert!(table.drop_may_free("pkg", &node(enums, 0), 0));
            }
        }
    });
}

#[test]
fn depth_limit_answer_does_not_depend_on_query_order() {
    let program = dag(false, Type::I64, "io");
    let table = TypeTable::new(&program);
    let at_limit = node(false, EXACT_ROOT);
    let over = node(false, EXACT_ROOT - 1);
    for _ in 0..2 {
        assert!(table.contains_slice("pkg", &over, 0));
        assert!(!table.contains_slice("pkg", &at_limit, 0));
        assert!(table.contains_slice("pkg", &at_limit, 1));
        assert!(!table.contains_slice("pkg", &node(false, EXACT_ROOT + 1), 1));
    }
}

#[test]
fn recursive_types_stay_conservative() {
    let program = Program {
        structs: vec![strukt(
            "R",
            vec![Type::Struct("R".into()), Type::Struct("R".into())],
        )],
        enums: vec![enom("E", vec![Type::I64, Type::Enum("E".into())])],
        ..Program::default()
    };
    finishes(move || {
        let table = TypeTable::new(&program);
        for ty in [Type::Struct("R".into()), Type::Enum("E".into())] {
            for _ in 0..2 {
                assert!(table.contains_slice("pkg", &ty, 0));
                assert!(table.contains_slice_or_tp("pkg", &ty, 0));
                assert!(table.contains_slice_of_slice("pkg", &ty, 0));
            }
        }
    });
}

#[test]
fn expanding_generic_stays_conservative() {
    let t = Type::TypeParam("T".into());
    let grown = Type::Generic {
        name: "G".into(),
        args: vec![Type::Generic {
            name: "Pair".into(),
            args: vec![t.clone(), t],
        }],
    };
    let mut g = strukt("G", vec![grown]);
    g.type_params = vec!["T".into()];
    let program = Program {
        structs: vec![g],
        ..Program::default()
    };
    finishes(move || {
        let table = TypeTable::new(&program);
        let ty = Type::Generic {
            name: "G".into(),
            args: vec![Type::I64],
        };
        assert!(table.contains_slice("pkg", &ty, 0));
    });
}
