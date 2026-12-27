use super::*;
use std::cell::Cell;

const DEPTH: usize = 40;

thread_local! {
    pub(super) static VISITS: Cell<usize> = const { Cell::new(0) };
}

fn assert_reused(check: impl Fn()) {
    check();
    VISITS.set(0);
    check();
    assert_eq!(VISITS.get(), 0);
}

fn program() -> Program {
    Program {
        drops: vec![DropDecl {
            crate_name: "pkg".into(),
            type_name: "Leaf".into(),
            type_params: vec![],
            self_name: "self".into(),
            effects: vec!["io".into()],
            body: vec![],
            mono_origin: None,
            span: Span::new(1, 1),
        }],
        ..Program::default()
    }
}

fn check_dag(program: Program, root: Type) {
    let info = DropInfo::new(&program);
    let effects = ["io".to_string()].into_iter().collect();
    assert_reused(|| {
        assert!(info.needs_drop(&root));
        assert!(info.is_move_only(&root));
        assert_eq!(info.effects(&root), effects);
    });
}

#[test]
fn struct_drop_dag_reuses_queries() {
    let mut p = program();
    let mut ty = Type::Struct("pkg::Leaf".into());
    for i in 0..DEPTH {
        let name = format!("S{i}");
        p.structs.push(StructDecl {
            view_fields: Vec::new(),
            is_pub: false,
            crate_name: String::new(),
            name: name.clone(),
            fields: vec![("a".into(), ty.clone()), ("b".into(), ty)],
            defaults: vec![None, None],
            field_ranges: vec![],
            is_opaque: false,
            models: vec![],
            invariants: vec![],
            type_params: vec![],
            mono_origin: None,
            instance_args: Vec::new(),
            span: Span::new(1, 1),
        });
        ty = Type::Struct(name);
    }
    check_dag(p, ty);
}

#[test]
fn instances_keep_ownership_and_effects_distinct() {
    let mut info = DropInfo::new(&program());
    let array = Type::NamedArray(Box::new(Type::TypeParam("T".into())), "N".into());
    info.add_shape("pkg", "Box", &["T".into()], vec![array]);
    let boxed = |arg| Type::Generic {
        name: "pkg::Box".into(),
        args: vec![arg],
    };
    let plain = boxed(Type::I64);
    let linear = boxed(Type::Enum("FileResult".into()));
    let dropped = boxed(Type::Struct("Leaf".into()));
    let borrowed = boxed(Type::Slice(Box::new(Type::Struct("Leaf".into()))));
    let phantom = Type::Generic {
        name: "Opaque".into(),
        args: vec![dropped.clone()],
    };
    assert_reused(|| {
        assert!(!info.is_move_only(&plain));
        assert!(info.is_move_only(&linear));
        assert!(!info.needs_drop(&linear));
        assert!(info.needs_drop(&dropped));
        assert!(!info.needs_drop(&borrowed));
        assert!(info.effects(&borrowed).is_empty());
        assert!(!info.is_move_only(&phantom));
        assert!(info.effects(&phantom).contains("io"));
    });
}

#[test]
fn cycles_and_budget_limits_are_root_relative() {
    let mut info = DropInfo::new(&program());
    let a = Type::Struct("A".into());
    let b = Type::Enum("B".into());
    let leaf = Type::Struct("Leaf".into());
    let cycle = Type::Struct("Cycle".into());
    info.add_shape("", "A", &[], vec![b.clone(), leaf.clone()]);
    info.add_shape("", "B", &[], vec![a.clone()]);
    info.add_shape("", "Cycle", &[], vec![cycle.clone()]);
    let nested = |mut ty| {
        for _ in 0..DROP_WALK_DEPTH {
            ty = Type::Array(Box::new(ty), 2);
        }
        ty
    };
    let deep_b = nested(b.clone());
    let deep_cycle = nested(cycle.clone());
    assert_reused(|| {
        assert!(info.needs_drop(&a));
        assert!(info.needs_drop(&b));
        assert!(info.effects(&b).contains("io"));
        assert!(info.effects(&deep_b).is_empty());
        assert!(!info.needs_drop(&cycle));
        assert!(info.needs_drop(&deep_cycle));
        assert!(!info.is_move_only(&cycle));
    });
    let oversized = Type::Generic {
        name: "Wide".into(),
        args: vec![leaf; DROP_WALK_TYPE_NODES],
    };
    assert!(info.needs_drop(&oversized));
    assert!(info.effects(&oversized).is_empty());
}

#[test]
fn enum_drop_dag_reuses_queries() {
    let mut p = program();
    let mut ty = Type::Struct("Leaf".into());
    for i in 0..DEPTH {
        let name = format!("E{i}");
        p.enums.push(EnumDecl {
            is_pub: false,
            crate_name: String::new(),
            name: name.clone(),
            variants: ["A", "B"]
                .into_iter()
                .enumerate()
                .map(|(i, variant)| EnumVariantDecl {
                    name: variant.into(),
                    discriminant: i as i64,
                    payload: Some(ty.clone()),
                })
                .collect(),
            type_params: vec![],
            mono_origin: None,
            span: Span::new(1, 1),
        });
        ty = Type::Enum(name);
    }
    check_dag(p, ty);
}
