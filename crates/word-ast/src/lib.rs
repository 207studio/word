pub mod ast;
mod edits;
pub mod index_guard;
pub mod sourcemap;
mod spec_read;

pub use ast::*;
pub use edits::{edits_json, json_escape, Applicability, EditCandidate};
pub use sourcemap::*;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn tuple_arity_uses_only_the_canonical_digits() {
        for (name, arity) in [
            ("__word_tuple12", 12),
            ("__word_tuple3__i64__i64__i64", 3),
            ("__word_tuple2____word_tuple3__i64__u8__bool__bool", 2),
            ("__word_tuple3__opaque!", 3),
        ] {
            assert_eq!(tuple_arity(name), Some(arity), "{name}");
        }
    }

    #[test]
    fn tuple_arity_rejects_malformed_names() {
        for name in [
            "other__word_tuple2",
            "__word_tuple__i64",
            "__word_tuple1__i64",
            "__word_tuple02__i64__i64",
            "__word_tuple+2",
            "__word_tuple18446744073709551616",
            "__word_tuple2x__i64__i64",
            "__word_tuple2__",
        ] {
            assert_eq!(tuple_arity(name), None, "{name}");
        }
    }

    #[test]
    fn test_span_and_hash_derives() {
        let s0 = Span::new(2, 5);
        assert_eq!(s0.file_id, 0);
        assert_eq!(s0.line, 2);
        assert_eq!(s0.col, 5);

        let s1 = Span::with_file(42, 2, 5);
        assert_eq!(s1.file_id, 42);
        assert_ne!(s0, s1);

        let mut spans = HashSet::new();
        spans.insert(s0);
        spans.insert(s1);
        assert_eq!(spans.len(), 2);

        let mut types = HashSet::new();
        types.insert(Type::U8);
        types.insert(Type::Slice(Box::new(Type::U8)));
        types.insert(Type::NamedArray(Box::new(Type::U8), "MAX_BUF".to_string()));
        assert_eq!(types.len(), 3);
        assert_eq!(Type::U8.display(), "u8");
        assert_eq!(Type::Slice(Box::new(Type::U8)).display(), "Slice<u8>");
        assert_eq!(
            Type::NamedArray(Box::new(Type::U8), "MAX_BUF".to_string()).display(),
            "[u8; MAX_BUF]"
        );

        let mut owns = HashSet::new();
        owns.insert(Ownership::Copy);
        owns.insert(Ownership::Own);
        owns.insert(Ownership::View);
        assert_eq!(owns.len(), 3);

        let mut binops = HashSet::new();
        binops.insert(BinOp::Add);
        binops.insert(BinOp::Lt);
        assert_eq!(binops.len(), 2);

        let mut unops = HashSet::new();
        unops.insert(UnOp::Neg);
        unops.insert(UnOp::Not);
        assert_eq!(unops.len(), 2);
    }
}
