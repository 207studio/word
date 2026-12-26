pub mod ast;
mod edits;
pub mod sourcemap;

pub use ast::*;
pub use edits::{edits_json, json_escape, Applicability, EditCandidate};
pub use sourcemap::*;

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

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
