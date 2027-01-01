use std::collections::BTreeSet;
use std::io::{self, Read};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use word_ast::ast::{BinOp, Expr, ExprKind, FnDecl, Program, Stmt, StmtKind, Type};
use word_ast::SourceMap;
use word_codegen::{aarch64, macho64, x64::CodegenX64};
use word_ir::{Inst, IntrinsicKind, IrModule, IrParam, IrType, StrId, ValueId};
use word_ir_lower::LowerOptions;
use word_parse::{lexer, parser::Parser};

use crate::link::{link_object_with_flags, LinkFlags, TempDir};
use crate::pipeline::CheckedUnit;

use super::{Captured, Options, Outcome, Report};

pub const DISPATCH: &str = "__word_test_dispatch";
const TEST_INDEX: &str = "WORD_TEST_INDEX";
const SELECTOR: &str = "WORD_TEST_SELECTOR";
const STREAM_LIMIT: usize = 1 << 20;
const REPORT_LIMIT: usize = 32 << 20;
const DISPATCH_BODY: &str = r#"
pub fn dispatch(view index: Slice<u8>) -> i64 {
    let selector = slice.len(index);
    let status = 2;
    if status < 0 || status > 255 { ret 1; }
    ret status;
}
"#;

pub struct Suite {
    pub dispatch: FnDecl,
    cases: Vec<Case>,
}

#[derive(Default)]
pub(super) struct ProofCounts {
    pub functions: usize,
    pub hits: usize,
    queries: usize,
}

impl ProofCounts {
    pub fn record(&mut self, functions: usize, hits: usize, queries: usize) {
        self.functions += functions;
        self.hits += hits;
        self.queries += queries;
    }

    pub fn queries(&self) -> (usize, usize) {
        if self.functions > 0 && self.hits == self.functions {
            (0, self.queries)
        } else {
            (self.queries, 0)
        }
    }
}

#[test]
fn harness_counts_keep_non_function_work_separate() {
    let mut counts = ProofCounts::default();
    counts.record(10, 10, 21);
    assert_eq!(counts.queries(), (0, 21));
    counts.record(2, 1, 5);
    assert_eq!((counts.functions, counts.hits), (12, 11));
    assert_eq!(counts.queries(), (26, 0));
}

struct Case {
    name: String,
    source: String,
}

pub(super) fn test_name<'a>(f: &'a FnDecl, prefix: &str) -> Option<&'a str> {
    let name = if f.is_extern_c {
        &f.name
    } else {
        f.name.strip_prefix(prefix)?
    };
    (name.starts_with("test_")
        && f.params.is_empty()
        && f.type_params.is_empty()
        && f.mono_origin.is_none()
        && f.method_of.is_none()
        && f.method_name.is_none()
        && matches!(f.ret_ty, Type::I64 | Type::Unit))
    .then_some(name)
}

impl Suite {
    pub fn discover(
        program: &Program,
        source_map: &SourceMap,
        prefix: &str,
        filter: &str,
        selected: impl Fn(u32) -> bool,
    ) -> Result<Option<Self>, String> {
        let mut cases = Vec::new();
        for f in &program.functions {
            if let Some(name) = test_name(f, prefix) {
                if name.contains(filter) && selected(f.span.file_id) {
                    cases.push((name, f));
                }
            }
        }
        cases.sort_by_key(|&(name, _)| name);
        let Some(&(_, first)) = cases.first() else {
            return Ok(None);
        };
        let tokens = lexer::tokenize(DISPATCH_BODY)?;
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
        let fallback = dispatch.body.len() - 2;
        dispatch.body.splice(fallback..fallback, branches);
        let cases = cases
            .into_iter()
            .map(|(name, f)| {
                let (_, source) = source_map
                    .get(f.span.file_id)
                    .ok_or_else(|| format!("missing source path for {name}"))?;
                Ok(Case {
                    name: name.into(),
                    source: source.into(),
                })
            })
            .collect::<Result<_, String>>()?;
        Ok(Some(Self { dispatch, cases }))
    }

    pub fn attach(&self, program: &mut Program) {
        program.functions.push(self.dispatch.clone());
        word_pkg::eliminate_dead_code(program, &[DISPATCH]);
    }

    pub fn run(
        self,
        unit: &CheckedUnit,
        options: &Options<'_>,
        report: &mut Report,
    ) -> Result<(), String> {
        let module = unit.to_ir(
            LowerOptions {
                keep_pub_exports: true,
            },
            options.opt,
        )?;
        let temp = TempDir::create()?;
        let exe = build_suite(module, unit.target(), &temp)?;
        for (index, case) in self.cases.into_iter().enumerate() {
            report.tests.push(run_case(
                &exe,
                case,
                index + 1,
                options.timeout,
                &mut report.captured_bytes,
            ));
        }
        Ok(())
    }
}

fn branch(selector: i64, test: &FnDecl) -> Stmt {
    let span = test.span;
    let expr = |kind| Expr { kind, span };
    let stmt = |kind| Stmt { kind, span };
    let number = |value| expr(ExprKind::Int(value));
    let call = expr(ExprKind::Call {
        callee: test.name.clone(),
        args: vec![],
        type_args: vec![],
    });
    let then_body = if test.ret_ty == Type::Unit {
        vec![
            stmt(StmtKind::Expr(call)),
            stmt(StmtKind::Return(number(0))),
        ]
    } else {
        vec![stmt(StmtKind::Assign {
            name: "status".into(),
            value: call,
        })]
    };
    stmt(StmtKind::If {
        cond: expr(ExprKind::BinOp(
            BinOp::Eq,
            Box::new(expr(ExprKind::Var("selector".into()))),
            Box::new(number(selector)),
        )),
        then_body,
        else_body: vec![],
    })
}

fn build_suite(mut module: IrModule, target: &str, temp: &TempDir) -> Result<PathBuf, String> {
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
    let Some(IrParam::Slice { ptr, len, .. }) = entry.params.pop() else {
        return Err("missing test selector".into());
    };
    let key = ValueId(entry.value_types.len() as u32);
    let size = ValueId(key.0 + 1);
    entry.value_types.extend([IrType::Ptr, IrType::I64]);
    let str_id = StrId(module.strings.len() as u32);
    module.strings.push(SELECTOR.into());
    module.used_intrinsics.insert(IntrinsicKind::OsEnv);
    entry.blocks[0].insts.splice(
        ..0,
        [
            Inst::StrPtr { dst: key, str_id },
            Inst::ConstInt {
                dst: size,
                val: SELECTOR.len() as i64,
                ty: IrType::I64,
            },
            Inst::Intrinsic {
                dst: Some(ptr),
                dst_len: Some(len),
                kind: IntrinsicKind::OsEnv,
                args: vec![key, size],
            },
        ],
    );
    word_ir::verify_module(&module).map_err(|errors| errors.join("\n"))?;
    let bytes = match target {
        "linux-x64" => CodegenX64::compile_ir_to_elf_bytes(&module)?,
        "linux-arm64" => aarch64::compile_ir_to_elf_arm64_bytes(&module)?,
        "macos-arm64" => {
            macho64::compile_ir_to_macho_arm64_bytes(&module, macho64::ApplePlatform::MacOS)?
        }
        _ => return Err(format!("unsupported test target '{target}'")),
    };
    if target == "macos-arm64" {
        let obj = temp.write_executable("suite.o", &bytes)?;
        let exe = temp.path.join("suite");
        link_object_with_flags(&obj, &exe, &LinkFlags::default())?;
        Ok(exe)
    } else {
        temp.write_executable("suite", &bytes)
    }
}

fn terminate(child: &mut Child) -> io::Result<()> {
    extern "C" {
        fn killpg(group: i32, signal: i32) -> i32;
    }
    const SIGKILL: i32 = 9;
    if unsafe { killpg(child.id() as i32, SIGKILL) } != 0 {
        child.kill()?;
    }
    child.wait().map(|_| ())
}

struct Capture {
    reader: UnixStream,
    output: Captured,
    eof: bool,
}

impl Capture {
    fn open() -> io::Result<(Self, Stdio)> {
        let (reader, writer) = UnixStream::pair()?;
        reader.set_nonblocking(true)?;
        Ok((
            Self {
                reader,
                output: Captured::default(),
                eof: false,
            },
            OwnedFd::from(writer).into(),
        ))
    }

    fn read_chunk(&mut self, buffer: &mut [u8], retained: &mut usize) -> io::Result<bool> {
        if self.eof {
            return Ok(false);
        }
        match self.reader.read(buffer) {
            Ok(n) => {
                self.eof = n == 0;
                let keep = n
                    .min(STREAM_LIMIT - self.output.bytes.len())
                    .min(REPORT_LIMIT - *retained);
                self.output.bytes.extend_from_slice(&buffer[..keep]);
                self.output.truncated |= keep < n;
                *retained += keep;
                Ok(n > 0)
            }
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                ) =>
            {
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }
}

fn wait(
    child: &mut Child,
    timeout: Duration,
    out: &mut Capture,
    err: &mut Capture,
    retained: &mut usize,
) -> io::Result<ExitStatus> {
    let start = Instant::now();
    let mut buffer = [0; 16384];
    loop {
        let read_out = out.read_chunk(&mut buffer, retained)?;
        let read_err = err.read_chunk(&mut buffer, retained)?;
        if out.eof && err.eof {
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
        }
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("timed out after {}s", timeout.as_secs()),
            ));
        }
        if !read_out && !read_err {
            thread::sleep(remaining.min(Duration::from_millis(1)));
        }
    }
}

fn capture(
    exe: &Path,
    index: usize,
    timeout: Duration,
    outcome: &mut Outcome,
    retained: &mut usize,
) -> io::Result<ExitStatus> {
    let (mut out, stdout) = Capture::open()?;
    let (mut err, stderr) = Capture::open()?;
    let mut child = Command::new(exe)
        .env(TEST_INDEX, index.to_string())
        .env(SELECTOR, "x".repeat(index))
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(stdout)
        .stderr(stderr)
        .spawn()?;
    let status = wait(&mut child, timeout, &mut out, &mut err, retained);
    if status.is_err() {
        terminate(&mut child)?;
    }
    outcome.stdout = out.output;
    outcome.stderr = err.output;
    status
}

fn run_case(
    exe: &Path,
    case: Case,
    index: usize,
    timeout: Duration,
    retained: &mut usize,
) -> Outcome {
    let start = Instant::now();
    let mut outcome = Outcome {
        source: case.source,
        name: case.name,
        duration_us: 0,
        stdout: Captured::default(),
        stderr: Captured::default(),
        error: None,
    };
    outcome.error = match capture(exe, index, timeout, &mut outcome, retained) {
        Ok(status) if status.success() => None,
        Ok(status) => Some(status.to_string()),
        Err(error) => Some(error.to_string()),
    };
    outcome.duration_us = start.elapsed().as_micros();
    outcome
}
