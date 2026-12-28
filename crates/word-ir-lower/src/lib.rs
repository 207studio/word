mod cache;
pub use cache::{compile_cached, compile_selected, CacheStats, CompileOptions, FragmentCache};
mod exits;
mod hir_types;
pub mod lower;
mod lower_call;
mod lower_drop;
mod lower_ext;
mod lower_float;
mod lower_stmt;
mod nodes;

pub use lower::{lower_hir_program, lower_program, LowerOptions};

use word_ast::ast::Program;
use word_hir::HirProgram;
use word_ir::{verify_module, IrModule};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OptLevel {
    Fast,
    #[default]
    Release,
}

/// Full canonical front-end pipeline: AST -> SSA/CFG IR -> Verify -> [Optimize -> Verify].
pub fn compile_to_ir_with_opt(
    program: &Program,
    opts: LowerOptions,
    opt_level: OptLevel,
) -> Result<IrModule, String> {
    verified(
        lower_program(program, opts)?,
        opt_level,
        &Default::default(),
    )
}

pub fn compile_hir_to_ir_with_opt(
    hir: &HirProgram,
    program: &Program,
    opts: LowerOptions,
    opt_level: OptLevel,
) -> Result<IrModule, String> {
    verified(
        lower_hir_program(hir, program, opts)?,
        opt_level,
        &Default::default(),
    )
}

pub fn compile_hir_with_lines(
    hir: &HirProgram,
    program: &Program,
    opts: LowerOptions,
    opt_level: OptLevel,
) -> Result<IrModule, String> {
    compile_linked_hir(hir, program, opts, opt_level, true, &Default::default())
}

pub fn compile_linked_hir(
    hir: &HirProgram,
    program: &Program,
    opts: LowerOptions,
    opt_level: OptLevel,
    track_lines: bool,
    contract_only: &std::collections::BTreeSet<String>,
) -> Result<IrModule, String> {
    let plans = exits::analyze(program)?;
    compile_checked(
        hir,
        program,
        &plans,
        opts,
        opt_level,
        track_lines,
        contract_only,
    )
}

pub fn compile_checked(
    hir: &HirProgram,
    program: &Program,
    plans: &word_own::ExitPlans,
    opts: LowerOptions,
    opt_level: OptLevel,
    track_lines: bool,
    contract_only: &std::collections::BTreeSet<String>,
) -> Result<IrModule, String> {
    verified(
        lower::lower_typed(hir, program, plans, opts, track_lines, contract_only)?,
        opt_level,
        contract_only,
    )
}

fn verified(
    mut module: IrModule,
    opt_level: OptLevel,
    contract_only: &std::collections::BTreeSet<String>,
) -> Result<IrModule, String> {
    verify_module(&module)
        .map_err(|errs| format!("word-ir pre-opt verify failed:\n{}", errs.join("\n")))?;
    if opt_level == OptLevel::Release {
        word_ir_opt::opt::optimize_selected(&mut module, contract_only)?;
        verify_module(&module)
            .map_err(|errs| format!("word-ir post-opt verify failed:\n{}", errs.join("\n")))?;
    }
    Ok(module)
}

/// Full canonical front-end pipeline with default (`Release`) optimization.
pub fn compile_to_ir(program: &Program, opts: LowerOptions) -> Result<IrModule, String> {
    compile_to_ir_with_opt(program, opts, OptLevel::Release)
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_ir::format_module;
    use word_ir_interp::{interpret_entry, InterpResult, InterpVal};
    use word_ir_opt::optimize_module;
    use word_parse::lexer::tokenize;
    use word_parse::parser::Parser;

    fn parse(src: &str) -> Program {
        let tokens = tokenize(src).expect("tokenize");
        let mut p = Parser::new(tokens);
        p.parse_program().expect("parse")
    }

    fn run_e2e(src: &str) -> (IrModule, InterpResult, InterpResult) {
        let prog = parse(src);
        let unopt = lower_program(
            &prog,
            LowerOptions {
                keep_pub_exports: false,
            },
        )
        .expect("lower");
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
    fn array_lengths_preserve_receiver_evaluation() {
        let (_, _, result) = run_e2e(
            r#"
            struct Row { slots: [i64; 3], len: i64 }
            fn count(view r: Row) -> i64 { ret r.slots.len + r.len; }
            fn row() -> Row eff { io } {
                io.print("row");
                ret Row { slots: [8, 9, 10], len: 7 };
            }
            fn main() -> i64 eff { io } {
                let r = Row { slots: [1, 2, 4], len: 5 };
                let a: [i64; 2] = [6, 7];
                ret count(r) + a.len + row().slots.len;
            }
            "#,
        );
        assert_eq!(result.ret, InterpVal::Scalar(13));
        assert_eq!(result.stdout, b"row");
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
        assert!(
            printed.contains("fn @main") || printed.contains("fn main"),
            "printed:\n{}",
            printed
        );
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
            let m = compile_to_ir(
                &prog,
                LowerOptions {
                    keep_pub_exports: false,
                },
            )
            .unwrap_or_else(|e| panic!("failed to lower+verify {}: {}", path, e));
            assert!(m.entry.is_some());
        }
    }
}
