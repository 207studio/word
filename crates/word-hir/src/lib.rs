pub mod const_eval;
pub mod hir;
pub mod ids;
pub mod summary;
pub mod ty;

pub use const_eval::{eval_program_consts, ConstTable, ConstVal};
pub use hir::{
    build_hir, HirCallTarget, HirError, HirExpr, HirExprKind, HirFn, HirProgram, HirStmt,
    HirStmtKind, IntrinsicKind,
};
pub use ids::{canonical_key, CrateId, DefEntry, DefId, DefKind, DefTable, LocalId, Visibility};
pub use summary::{FnSummary, RoReturn, RoWrite, SummaryStore};
pub use ty::HirTy;

pub fn compute_summaries(program: &word_ast::ast::Program) -> SummaryStore {
    let consts = eval_program_consts(program);
    let defs = DefTable::default();
    SummaryStore::compute(program, &defs, &consts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_ast::lexer::tokenize;
    use word_ast::parser::Parser;

    fn parse(src: &str) -> word_ast::ast::Program {
        Parser::new(tokenize(src).unwrap()).parse_program().unwrap()
    }

    #[test]
    fn const_eval_folds_computed_named_array() {
        let p = parse("const A: i64 = 2;\nconst B: i64 = A + 3;\nfn f(x: [i64; B]) -> i64 { ret x[0]; }\n");
        let hir = build_hir(&p);
        assert_eq!(hir.consts.get_usize("", "B"), Some(5));
        assert_eq!(hir.fns[0].params[0].2, HirTy::Array(Box::new(HirTy::I64), 5));
    }

    #[test]
    fn summary_store_captures_callee_ro_frees_and_scc() {
        let p1 = parse(
            r#"
            fn helper(a: Slice<u8>) -> Slice<u8> eff { mem } { ret a; }
            fn main(a: Slice<u8>) -> i64 eff { mem } { let s = helper(a); ret s.len; }
            "#,
        );
        let p2 = parse(
            r#"
            fn helper(a: Slice<u8>) -> Slice<u8> eff { mem } { ret "abcd"; }
            fn main(a: Slice<u8>) -> i64 eff { mem } { let s = helper(a); ret s.len; }
            "#,
        );
        let h1 = build_hir(&p1);
        let h2 = build_hir(&p2);
        let s1 = h1.summaries.get_for_callee("", "helper").unwrap();
        let s2 = h2.summaries.get_for_callee("", "helper").unwrap();
        assert_eq!(s1.ret_ro, RoReturn::None);
        assert_eq!(s2.ret_ro, RoReturn::Whole);
        assert_ne!(s1.canonical_bytes(), s2.canonical_bytes());

        let rec = parse(
            r#"
            fn a(n: i64) -> i64 { ret b(n); }
            fn b(n: i64) -> i64 { ret a(n); }
            "#,
        );
        let hrec = build_hir(&rec);
        assert!(hrec.summaries.get_for_callee("", "a").unwrap().in_recursive_scc);
        assert!(hrec.summaries.get_for_callee("", "b").unwrap().in_recursive_scc);
    }

    #[test]
    fn iface_impl_effective_visibility_requires_pub_iface_and_pub_target() {
        let p = parse(
            r#"
            pub struct PubS { x: i64 }
            struct PrivS { x: i64 }
            pub iface PubI { fn f(view self) -> i64; }
            iface PrivI { fn g(view self) -> i64; }
            "#,
        );
        let hir = build_hir(&p);
        let pub_s = HirTy::Struct(hir.defs.lookup(DefKind::Struct, "", "PubS").unwrap(), vec![]);
        let priv_s = HirTy::Struct(hir.defs.lookup(DefKind::Struct, "", "PrivS").unwrap(), vec![]);
        assert_eq!(hir::iface_impl_effective_visibility(true, &pub_s, &[], &hir.defs), Visibility::Public);
        assert_eq!(hir::iface_impl_effective_visibility(true, &priv_s, &[], &hir.defs), Visibility::Private);
        assert_eq!(hir::iface_impl_effective_visibility(false, &pub_s, &[], &hir.defs), Visibility::Private);
        assert_eq!(hir::iface_impl_effective_visibility(true, &pub_s, &[priv_s], &hir.defs), Visibility::Private);
    }
}
