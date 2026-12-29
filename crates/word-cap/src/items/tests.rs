use super::*;
use std::sync::mpsc;
use std::time::Duration;

fn structure(name: String, fields: Vec<(String, Type)>, invariant: bool) -> StructDecl {
    let invariants = if invariant {
        vec![Expr {
            kind: ExprKind::Bool(true),
            span: Span::new(1, 1),
        }]
    } else {
        Vec::new()
    };
    StructDecl {
        view_fields: Vec::new(),
        is_pub: false,
        crate_name: String::new(),
        name,
        field_ranges: Vec::new(),
        defaults: fields.iter().map(|_| None).collect(),
        fields,
        is_opaque: invariant,
        models: Vec::new(),
        invariants,
        type_params: Vec::new(),
        mono_origin: None,
        instance_args: Vec::new(),
        span: Span::new(1, 1),
    }
}

fn dag(prefix: &str, levels: usize, leaf: Type, invariant: bool) -> Vec<StructDecl> {
    let mut out: Vec<StructDecl> = (0..levels - 1)
        .map(|i| {
            let next = Type::Struct(format!("{}{}", prefix, i + 1));
            let fields = ["a", "b", "c", "d"]
                .iter()
                .map(|f| (f.to_string(), next.clone()))
                .collect();
            structure(format!("{}{}", prefix, i), fields, false)
        })
        .collect();
    out.push(structure(
        format!("{}{}", prefix, levels - 1),
        vec![("v".to_string(), leaf)],
        invariant,
    ));
    out
}

fn import(name: &str, ownership: Ownership, ty: &str) -> ExternFnDecl {
    ExternFnDecl {
        is_pub: false,
        crate_name: String::new(),
        name: name.to_string(),
        params: vec![Param {
            name: "s".to_string(),
            ownership,
            ty: Type::Struct(ty.to_string()),
            refinement: None,
            span: Span::new(1, 1),
        }],
        ret_ty: Type::I64,
        requires: Vec::new(),
        ensures: Vec::new(),
        effects: Vec::new(),
        span: Span::new(1, 1),
    }
}

fn rejected(structs: Vec<StructDecl>, externs: Vec<ExternFnDecl>) -> Vec<(&'static str, String)> {
    let program = Program {
        structs,
        extern_fns: externs,
        ..Program::default()
    };
    let (done, result) = mpsc::channel();
    std::thread::spawn(move || {
        let found: Vec<_> = build(&program)
            .1
            .into_iter()
            .map(|d| (d.code, d.item))
            .collect();
        done.send(found)
    });
    result
        .recv_timeout(Duration::from_secs(20))
        .expect("type walk did not finish in time")
}

fn diag(code: &'static str, item: &str) -> (&'static str, String) {
    (code, item.to_string())
}

#[test]
fn c_data_walk_over_shared_fields_accepts_plain_leaf() {
    let found = rejected(
        dag("S", 16, Type::I64, false),
        vec![import("f", Ownership::Inout, "S0")],
    );
    assert_eq!(found, Vec::new());
}

#[test]
fn c_data_walk_over_shared_fields_rejects_non_data_leaf() {
    let found = rejected(
        dag("S", 16, Type::Bool, false),
        vec![import("f", Ownership::Inout, "S0")],
    );
    assert_eq!(found, vec![diag("E_FFI_TYPE", "f")]);
}

#[test]
fn invariant_walk_over_shared_fields_accepts_plain_leaf() {
    let found = rejected(
        dag("S", 16, Type::I64, false),
        vec![import("f", Ownership::View, "S0")],
    );
    assert_eq!(found, Vec::new());
}

#[test]
fn invariant_walk_over_shared_fields_reports_opaque_leaf() {
    let found = rejected(
        dag("S", 16, Type::I64, true),
        vec![import("f", Ownership::View, "S0")],
    );
    assert_eq!(found, vec![diag("E_TYPE_INV", "f")]);
}

#[test]
fn plain_struct_proofs_cannot_cross_foreign_boundaries() {
    let mut s = structure("S".into(), vec![("a".into(), Type::I64)], true);
    s.is_opaque = false;
    let check = |s| rejected(vec![s], vec![import("f", Ownership::View, "S")]);
    assert_eq!(check(s.clone()), [diag("E_TYPE_INV", "f")]);
    let expr = s.invariants.pop().unwrap();
    s.models.push(word_ast::ModelField {
        is_key: false,
        is_ghost: true,
        name: "flag".into(),
        ty: Type::Bool,
        expr,
        span: s.span,
    });
    assert_eq!(check(s), [diag("E_TYPE_INV", "f")]);
}

#[test]
fn over_deep_answers_do_not_depend_on_query_order() {
    let deep = |ownership| {
        (
            import("deep", ownership, "S0"),
            import("shallow", ownership, "S8"),
        )
    };
    for (ownership, code) in [
        (Ownership::Inout, "E_FFI_TYPE"),
        (Ownership::View, "E_TYPE_INV"),
    ] {
        let (first, second) = deep(ownership);
        for externs in [vec![first.clone(), second.clone()], vec![second, first]] {
            let found = rejected(dag("S", 20, Type::I64, false), externs);
            let on_extern: Vec<_> = found.iter().filter(|(c, _)| *c == code).collect();
            assert_eq!(on_extern, vec![&diag(code, "deep")]);
        }
    }
}

#[test]
fn self_recursive_type_keeps_conservative_answers() {
    let next = Type::Struct("R".to_string());
    let fields = ["a", "b", "c", "d"]
        .iter()
        .map(|f| (f.to_string(), next.clone()))
        .collect();
    let found = rejected(
        vec![structure("R".to_string(), fields, false)],
        vec![
            import("data", Ownership::Inout, "R"),
            import("seen", Ownership::View, "R"),
        ],
    );
    assert_eq!(
        found,
        vec![
            diag("E_RECURSIVE_TYPE", "R"),
            diag("E_FFI_TYPE", "data"),
            diag("E_TYPE_INV", "data"),
            diag("E_TYPE_INV", "seen"),
        ]
    );
}
