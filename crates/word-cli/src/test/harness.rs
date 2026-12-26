use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use word_ast::ast::{BinOp, Expr, ExprKind, FnDecl, Program, Stmt, StmtKind, Type};
use word_codegen::{aarch64, macho64, x64::CodegenX64};
use word_ir::{Inst, IntrinsicKind, IrModule, IrParam};
use word_ir_lower::{LowerOptions, OptLevel};
use word_parse::{lexer, parser::Parser};

use crate::link::{link_object, TempDir};
use crate::pipeline::Lowerable;

use super::{Outcome, Report};

pub const DISPATCH: &str = "__word_test_dispatch";

pub struct Suite {
    pub dispatch: FnDecl,
    names: Vec<String>,
}

impl Suite {
    pub fn discover(
        program: &Program,
        prefix: &str,
        filter: &str,
        selected: impl Fn(u32) -> bool,
    ) -> Result<Option<Self>, String> {
        let mut cases = Vec::new();
        for f in &program.functions {
            let name = if f.is_extern_c {
                &f.name
            } else {
                let Some(name) = f.name.strip_prefix(prefix) else {
                    continue;
                };
                name
            };
            if name.starts_with("test_")
                && name.contains(filter)
                && f.params.is_empty()
                && f.type_params.is_empty()
                && f.mono_origin.is_none()
                && f.method_of.is_none()
                && f.method_name.is_none()
                && matches!(f.ret_ty, Type::I64 | Type::Unit)
                && selected(f.span.file_id)
            {
                cases.push((name, f));
            }
        }
        cases.sort_by_key(|&(name, _)| name);
        let Some(&(_, first)) = cases.first() else {
            return Ok(None);
        };
        let tokens = lexer::tokenize("pub fn dispatch(selector: i64) -> i64 { ret 2; }")?;
        let mut dispatch = Parser::new(tokens).parse_program_raw()?.functions.remove(0);
        dispatch.name = DISPATCH.into();
        dispatch.crate_name.clone_from(&first.crate_name);
        dispatch.span = first.span;
        dispatch.effects = cases
            .iter()
            .flat_map(|(_, f)| f.effects.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let branches = cases
            .iter()
            .enumerate()
            .map(|(i, (_, f))| branch(i as i64 + 1, f));
        dispatch.body.splice(..0, branches);
        let names = cases.into_iter().map(|(name, _)| name.to_owned()).collect();
        Ok(Some(Self { dispatch, names }))
    }

    pub fn run(
        &self,
        unit: Lowerable<'_>,
        target: &str,
        opt: OptLevel,
        source: &str,
        report: &mut Report,
    ) -> Result<(), String> {
        let mut module = unit.to_ir(
            LowerOptions {
                keep_pub_exports: true,
            },
            opt,
        )?;
        bind_entry(&mut module)?;
        let bytes = match target {
            "linux-x64" => CodegenX64::compile_ir_to_elf_bytes(&module)?,
            "linux-arm64" => aarch64::compile_ir_to_elf_arm64_bytes(&module)?,
            "macos-arm64" => {
                macho64::compile_ir_to_macho_arm64_bytes(&module, macho64::ApplePlatform::MacOS)?
            }
            _ => return Err(format!("unsupported test target '{target}'")),
        };
        let temp = TempDir::create()?;
        let exe = if target == "macos-arm64" {
            let obj = temp.write_executable("suite.o", &bytes)?;
            let exe = temp.path.join("suite");
            link_object(&obj, &exe)?;
            exe
        } else {
            temp.write_executable("suite", &bytes)?
        };
        for (index, name) in self.names.iter().enumerate() {
            report.tests.push(run_case(&exe, index, source, name));
        }
        Ok(())
    }
}

fn branch(selector: i64, test: &FnDecl) -> Stmt {
    let span = test.span;
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let number = |value| expr(ExprKind::Int(value));
    let compare =
        |left: Expr, op, right| expr(ExprKind::BinOp(op, Box::new(left), Box::new(number(right))));
    let call = expr(ExprKind::Call {
        callee: test.name.clone(),
        args: vec![],
        type_args: vec![],
    });
    let check = if test.ret_ty == Type::Unit {
        stmt(StmtKind::Expr(call))
    } else {
        stmt(StmtKind::If {
            cond: compare(call, BinOp::Ne, 0),
            then_body: vec![stmt(StmtKind::Return(number(1)))],
            else_body: vec![],
        })
    };
    stmt(StmtKind::If {
        cond: compare(expr(ExprKind::Var("selector".into())), BinOp::Eq, selector),
        then_body: vec![check, stmt(StmtKind::Return(number(0)))],
        else_body: vec![],
    })
}

fn bind_entry(module: &mut IrModule) -> Result<(), String> {
    let id = module
        .fn_index
        .remove(DISPATCH)
        .ok_or("missing test dispatcher")?;
    if let Some(old) = module.fn_index.insert("main".into(), id) {
        let user = &mut module.functions[old.0 as usize];
        user.name = "__word_user_main".into();
        user.is_pub = false;
        user.export_name = None;
        module.fn_index.insert(user.name.clone(), old);
    }
    module.entry = Some(id);
    let entry = &mut module.functions[id.0 as usize];
    entry.name = "main".into();
    let Some(IrParam::Scalar { val, .. }) = entry.params.pop() else {
        return Err("missing test selector".into());
    };
    entry.blocks[0].insts.insert(
        0,
        Inst::Intrinsic {
            dst: Some(val),
            dst_len: None,
            kind: IntrinsicKind::OsArgc,
            args: vec![],
        },
    );
    module.used_intrinsics.insert(IntrinsicKind::OsArgc);
    word_ir::verify_module(module).map_err(|errors| errors.join("\n"))
}

fn run_case(exe: &Path, index: usize, source: &str, name: &str) -> Outcome {
    let start = Instant::now();
    let output = Command::new(exe).args((0..index).map(|_| "")).output();
    let mut outcome = Outcome {
        source: source.into(),
        name: name.into(),
        duration_us: start.elapsed().as_micros(),
        stdout: String::new(),
        stderr: String::new(),
        error: None,
    };
    match output {
        Ok(output) => {
            outcome.stdout = String::from_utf8_lossy(&output.stdout).into_owned();
            outcome.stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            if !output.status.success() {
                outcome.error = Some(output.status.to_string());
            }
        }
        Err(error) => outcome.error = Some(error.to_string()),
    }
    outcome
}
