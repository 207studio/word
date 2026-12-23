pub mod c_header;
pub mod fmt;
pub mod interp;
pub mod ir;
pub mod layout;
pub mod lower;
mod lower_call;
mod lower_drop;
mod lower_stmt;
pub mod opt;
pub mod verify;

pub use fmt::format_module;
pub use interp::{
    interpret_entry, interpret_entry_with_hosts, interpret_fn, interpret_fn_with_hosts, HostCtx,
    HostRegistry, InterpResult, InterpVal,
};
pub use ir::{
    canonical_int, eval_cast, BasicBlock, BlockId, FuncId, Inst, IntrinsicKind, IrBinOp, IrExtern,
    IrFunc, IrModule, IrParam, IrRetTy, IrType, IrUnOp, MemWidth, SlotId, StackSlot, StrId,
    Terminator, ValueId,
};
pub use layout::{
    align_up_i32, build_enum_map, build_scalar_enum_map, eval_checked_const_i64,
    eval_program_consts, flatten_field_access, infer_effective_let_match_type,
    infer_effective_let_type, infer_expr_type_with_env, ir_type_of, is_numeric_literal,
    mem_width_of, resolve_match_arm_binding_type, validate_program_ast, ConstEnv, EnumLayout, StructLayout, TypeLayouts,
};
pub use lower::{lower_program, LowerOptions};
pub use opt::optimize_module;
pub use verify::verify_module;

use word_ast::ast::Program;

/// Full canonical front-end pipeline: AST -> SSA/CFG IR -> Verify -> Optimize -> Verify.
pub fn compile_to_ir(program: &Program, opts: LowerOptions) -> Result<IrModule, String> {
    let mut module = lower_program(program, opts)?;
    verify_module(&module).map_err(|errs| format!("word-ir pre-opt verify failed:\n{}", errs.join("\n")))?;
    optimize_module(&mut module);
    verify_module(&module).map_err(|errs| format!("word-ir post-opt verify failed:\n{}", errs.join("\n")))?;
    Ok(module)
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_ast::lexer::tokenize;
    use word_ast::parser::Parser;

    fn parse(src: &str) -> Program {
        let tokens = tokenize(src).expect("tokenize");
        let mut p = Parser::new(tokens);
        p.parse_program().expect("parse")
    }

    fn run_e2e(src: &str) -> (IrModule, InterpResult, InterpResult) {
        let prog = parse(src);
        let unopt = lower_program(&prog, LowerOptions { keep_pub_exports: false }).expect("lower");
        verify_module(&unopt).expect("pre-opt verify");
        let res_unopt = interpret_entry(&unopt).expect("interp unopt");
        let mut opt_mod = unopt.clone();
        optimize_module(&mut opt_mod);
        verify_module(&opt_mod).expect("post-opt verify");
        let res_opt = interpret_entry(&opt_mod).expect("interp opt");
        assert_eq!(res_unopt.ret, res_opt.ret, "opt must preserve semantics");
        assert_eq!(res_unopt.stdout, res_opt.stdout, "opt must preserve stdout");
        (opt_mod, res_unopt, res_opt)
    }

    #[test]
    fn test_ir_e2e_leaf_const_and_folding() {
        let (m, _, r) = run_e2e("fn main() -> i64 { let x: i64 = 20 + 22; ret x; }");
        assert_eq!(r.ret, InterpVal::Scalar(42));
        let main_fn = &m.functions[m.entry.unwrap().0 as usize];
        assert_eq!(main_fn.leaf_const_ret, Some(42));
    }

    #[test]
    fn test_ir_e2e_structs_arrays_slices_enums_and_loops() {
        let src = r#"
            const N: i64 = 6;
            struct Pair { a: i64 = 10, b: i64 = 32 }
            enum Msg {
                Data(Slice<u8>) = 1,
                Num(i64) = 2,
                Empty = 3
            }

            fn bump(p: Pair) -> i64 {
                p.a = p.a + 5;
                ret p.a + p.b;
            }

            fn make_msg(k: i64) -> Msg {
                if k == 1 { ret Msg::Data("WORD"); }
                if k == 2 { ret Msg::Num(100); }
                ret Msg::Empty;
            }

            fn main() -> i64
                eff { mem, io }
            {
                let p = Pair {};
                let s1: i64 = bump(p);
                let arr: [u8; N] = [1, 2, 3, 4, 5, 6];
                let sl: Slice<u8> = slice.from_array(arr, 1, 4);
                let sub: Slice<u8> = slice.sub(sl, 1, 3);
                let mut_sum: i64 = 0;
                let i: i64 = 0;
                while i < sub.len
                    inv i >= 0 && i <= sub.len
                    dec sub.len - i
                {
                    mut_sum = mut_sum + slice.load_u8(sub, i);
                    i = i + 1;
                }
                let m1 = make_msg(1);
                let m_val: i64 = match m1 {
                    Msg::Data(d) => d.len,
                    Msg::Num(n) => n,
                    Msg::Empty => 0
                };
                let _ = io.write_str("OK");
                // s1 = 47, sub = [3, 4] -> mut_sum = 7, m_val = 4 => 58
                ret s1 + mut_sum + m_val;
            }
        "#;
        let (m, _, r) = run_e2e(src);
        assert_eq!(r.ret, InterpVal::Scalar(58));
        assert_eq!(r.stdout, b"OK");
        let printed = format_module(&m);
        assert!(printed.contains("fn @main") || printed.contains("fn main"), "printed:\n{}", printed);
    }

    #[test]
    fn test_ir_e2e_recursion_short_circuit_and_heap() {
        let src = r#"
            fn fact(n: i64) -> i64
                req n >= 0 && n <= 12
                dec n
            {
                if n <= 1 { ret 1; }
                ret n * fact(n - 1);
            }

            fn main() -> i64
                eff { mem }
            {
                let f5: i64 = fact(5);
                let ok: bool = (f5 == 120) && (0 == 0 || (1 / 0) == 0);
                let buf: i64 = mem.alloc(16);
                let s: Slice<u8> = slice.from_buf(buf, 0, 16);
                slice.store_u8(s, 3, 77);
                let v: i64 = slice.load_u8(s, 3);
                mem.free(buf, 16);
                if ok { ret f5 + v; }
                ret 0;
            }
        "#;
        let (_, _, r) = run_e2e(src);
        assert_eq!(r.ret, InterpVal::Scalar(197));
    }

    #[test]
    fn test_ir_lowers_linear_os_handle_examples_and_verifies() {
        for path in [
            "../../examples/http_loopback_demo.word",
            "../../examples/v2_1_showcase.word",
        ] {
            let src = std::fs::read_to_string(path).expect(path);
            let prog = parse(&src);
            let m = compile_to_ir(&prog, LowerOptions { keep_pub_exports: false })
                .unwrap_or_else(|e| panic!("failed to lower+verify {}: {}", path, e));
            assert!(m.entry.is_some());
        }
    }
}
