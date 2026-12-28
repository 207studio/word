use word_ast::{ExprKind, Ownership, SourceSnapshot, Type};
use word_parse::Parser;

fn signature(text: &str) -> Type {
    let source = SourceSnapshot::new(1, format!("struct Handler {{ run: {text} }}"));
    Parser::from_snapshot(&source)
        .unwrap()
        .parse_program_raw()
        .unwrap()
        .structs[0]
        .fields[0]
        .1
        .clone()
}

#[test]
fn signatures_round_trip_and_distinguish_modes_and_effects() {
    let text = "fn(view i64, inout i64, own bool) -> i64 eff { io.read, mem }";
    let ty = signature(text);
    assert_eq!(ty.display(), text);
    assert_eq!(ty, signature(&ty.display()));
    let sig = ty.stored_signature().unwrap();
    assert_eq!(sig.inputs[1].ownership, Ownership::Inout);
    assert_eq!(sig.allowed_effects, ["io.read", "mem"]);
    assert_eq!(signature("fn() -> ()"), signature("fn() -> () eff {}"));
    assert_ne!(ty, signature(&text.replace("view ", "")));
    assert_ne!(ty, signature(&text.replace(", mem", "")));
    for text in [
        "fn() -> fn() -> i64 eff {} eff { io }",
        "fn() -> fn() -> fn() -> i64 eff {} eff {} eff { mem }",
        "fn() -> fn() -> i64 eff { io } eff { mem }",
    ] {
        let ty = signature(text);
        assert_eq!(ty.display(), text);
        assert_eq!(ty, signature(&ty.display()));
    }
}

#[test]
fn explicit_type_arguments_and_indexed_calls_keep_their_source() {
    let source = SourceSnapshot::new(1, "load<fn(view i64) -> bool eff { io }>(xs)[i](x)");
    let expr = Parser::from_snapshot(&source)
        .unwrap()
        .parse_complete_expr()
        .unwrap();
    assert!(matches!(expr.kind, ExprKind::MethodCall { .. }));
    assert_eq!(
        expr.to_source(),
        "load::<fn(view i64) -> bool eff { io }>(xs)[i](x)"
    );
}
