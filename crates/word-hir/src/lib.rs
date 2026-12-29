mod alias;
mod build;
mod complete;
pub mod const_eval;
mod flow;
pub mod hir;
pub mod identity;
pub mod ids;
pub use identity::*;
mod index;
mod intrinsics;
pub mod memory;
mod place;
mod provenance;
mod refinement;
pub mod summary;
pub mod ty;
mod typeck;
mod types;
mod visit;

pub use build::{
    build_hir, collect_closure_plans, plan_closures, plan_closures_with_effects, plan_tries,
    statement_hint, TryPlans,
};
pub use complete::{HirCompleteness, HirIssue, HirIssueKind};
pub use const_eval::{eval_program_consts, ConstTable, ConstVal};
pub use hir::{
    HirCallTarget, HirDrop, HirEnum, HirError, HirExpr, HirExprKind, HirExternFn, HirFn, HirIface,
    HirIfaceMethod, HirLocal, HirMatchArm, HirModel, HirParam, HirProgram, HirResource, HirStmt,
    HirStmtKind, HirStruct, HirVarRef, HirVariant, IntrinsicKind, TryPlan,
};
pub use ids::{
    canonical_key, CrateId, DefEntry, DefId, DefKind, DefTable, HirExprId, HirStmtId, LocalId,
    Visibility,
};
pub use index::HirNodeIndex;
pub use memory::{MemoryFlow, MemorySource};
pub use place::{LoopVersion, Place, Projection};
pub use refinement::RefinementIndex;
pub use summary::{FnSummary, RoReturn, RoWrite, SummaryStore};
pub use ty::HirTy;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RuntimeCheck {
    Arithmetic,
    Index,
    VecIndex,
    SliceRange,
    Narrow { min: i64, max: u64 },
}

pub type RuntimeSite = (DefId, HirExprId, RuntimeCheck);
pub type RuntimeChecks = std::collections::BTreeMap<RuntimeSite, Option<String>>;

pub fn compute_summaries(program: &word_ast::ast::Program) -> SummaryStore {
    let consts = eval_program_consts(program);
    let defs = DefTable::default();
    SummaryStore::compute(program, &defs, &consts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_parse::lexer::tokenize;
    use word_parse::parser::Parser;

    fn parse(src: &str) -> word_ast::ast::Program {
        Parser::new(tokenize(src).unwrap()).parse_program().unwrap()
    }

    #[test]
    fn loop_invariant_old_suggests_a_snapshot() {
        let p = parse(
            "fn f(x: i64) ens old(x) == x {
            while x > 0 inv x == old(x) { break; }
        }",
        );
        let hir = build_hir(&p);
        assert_eq!(hir.errors.len(), 1, "{:?}", hir.errors);
        let error = &hir.errors[0];
        assert_eq!(error.code, "E_OLD_POSITION");
        assert_eq!(error.span.line, 2);
        assert!(
            error
                .message
                .contains("bind a local variable before the loop"),
            "{error:?}"
        );
    }

    #[test]
    fn const_eval_folds_computed_named_array() {
        let p = parse(
            "const A: i64 = 2;\nconst B: i64 = A + 3;\nfn f(x: [i64; B]) -> i64 { ret x[0]; }\n",
        );
        let hir = build_hir(&p);
        assert_eq!(hir.consts.get_usize("", "B"), Some(5));
        assert_eq!(
            hir.fns[0].params[0].ty,
            HirTy::Array(Box::new(HirTy::I64), 5)
        );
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
        assert!(
            hrec.summaries
                .get_for_callee("", "a")
                .unwrap()
                .in_recursive_scc
        );
        assert!(
            hrec.summaries
                .get_for_callee("", "b")
                .unwrap()
                .in_recursive_scc
        );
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
        let pub_s = HirTy::Struct(
            hir.defs.lookup(DefKind::Struct, "", "PubS").unwrap(),
            vec![],
        );
        let priv_s = HirTy::Struct(
            hir.defs.lookup(DefKind::Struct, "", "PrivS").unwrap(),
            vec![],
        );
        assert_eq!(
            hir::iface_impl_effective_visibility(true, &pub_s, &[], &hir.defs),
            Visibility::Public
        );
        assert_eq!(
            hir::iface_impl_effective_visibility(true, &priv_s, &[], &hir.defs),
            Visibility::Private
        );
        assert_eq!(
            hir::iface_impl_effective_visibility(false, &pub_s, &[], &hir.defs),
            Visibility::Private
        );
        assert_eq!(
            hir::iface_impl_effective_visibility(true, &pub_s, &[priv_s], &hir.defs),
            Visibility::Private
        );
    }

    #[test]
    fn gate_v8_hir_const_eval_and_summary_regressions() {
        let mut chain = String::new();
        for i in 0..70 {
            chain.push_str(&format!("const C{i}: i64 = C{} + 1;\n", i + 1));
        }
        chain.push_str("const C70: i64 = 1;\nfn main() -> i64 { ret C0; }\n");
        let hc = build_hir(&parse(&chain));
        assert_eq!(hc.consts.get_i64("", "C0"), Some(71));

        let p_ops = parse(
            "enum E { A = 1, B = 5 }\n\
             const S: u64 = 1 << 63;\n\
             const U: u64 = S >> 63;\n\
             const F: i64 = (1.5 + 2.5) as i64;\n\
             const EV: i64 = E::B as i64;\n\
             fn main() -> i64 { ret F; }\n",
        );
        let hops = build_hir(&p_ops);
        assert_eq!(hops.consts.get_i64("", "U"), Some(1));
        assert_eq!(hops.consts.get_i64("", "F"), Some(4));
        assert_eq!(hops.consts.get_i64("", "EV"), Some(5));

        let p_ro = parse(
            "struct Pair { x: Slice<u8>, y: Slice<u8> }\n\
             fn touch(p: Pair) -> i64 { ret 0; }\n\
             fn poison_x(p: Pair) -> i64 { p.x = \"ro\"; ret 0; }\n\
             fn poison_y(p: Pair) -> i64 { p.y = \"ro\"; ret 0; }\n\
             fn via_let(p: Pair) -> i64 { let r = poison_x(p); ret r; }\n\
             fn via_if(p: Pair) -> i64 { if poison_y(p) == 0 { ret 1; } ret 0; }\n",
        );
        let hro = build_hir(&p_ro);
        let sx = hro.summaries.get_for_callee("", "via_let").unwrap();
        let sy = hro.summaries.get_for_callee("", "via_if").unwrap();
        assert_ne!(sx.canonical_bytes(), sy.canonical_bytes());
        assert_eq!(
            sx.param_ro_writes.get(&0),
            Some(&RoWrite::StructFields(std::collections::BTreeSet::from([
                "x".to_string()
            ])))
        );
        assert_eq!(
            sy.param_ro_writes.get(&0),
            Some(&RoWrite::StructFields(std::collections::BTreeSet::from([
                "y".to_string()
            ])))
        );

        let p_drop = parse(
            "struct Buf { ptr: Slice<u8> }\n\
             drop Buf(b) eff { mem } { mem.free(b.ptr); }\n\
             fn f(p: Slice<u8>) -> i64 eff { mem } { let b = Buf { ptr: p }; ret 0; }\n",
        );
        let hd = build_hir(&p_drop);
        let sf = hd.summaries.get_for_callee("", "f").unwrap();
        assert!(sf.frees_params.contains(&0));
        assert!(!sf.explicit_frees.contains(&0));

        let mut deep = String::new();
        for i in 0..2500 {
            deep.push_str(&format!("fn f{i}() -> i64 {{ ret f{}(); }}\n", i + 1));
        }
        deep.push_str("fn f2500() -> i64 { ret 0; }\n");
        let hdeep = build_hir(&parse(&deep));
        assert!(
            !hdeep
                .summaries
                .get_for_callee("", "f0")
                .unwrap()
                .in_recursive_scc
        );
    }
}

#[cfg(test)]
mod summary_tests;

#[cfg(test)]
mod const_eval_tests;
