use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Read};
use std::os::fd::OwnedFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use word_ast::ast::{BinOp, Expr, ExprKind, FnDecl, Program, Stmt, StmtKind, Type};
use word_ast::SourceMap;
use word_codegen::{aarch64, macho64, x64::CodegenX64};
use word_hash::{
    record::{self, TEST_RECEIPT},
    sha256_hex, DomainHasher,
};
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

pub(super) struct Inputs<'a> {
    pub sources: &'a SourceMap,
    pub workspace: Option<(&'a word_pkg::ResolvedWorkspace, &'a str, Option<&'a str>)>,
    pub warm: bool,
}

const BIN_CACHE: &str = "WORD_TEST_BIN_1";

impl Inputs<'_> {
    fn hash(
        &self,
        hash: &mut DomainHasher,
        flags: &LinkFlags,
        mut receipt: Option<&mut Receipt>,
    ) -> Option<()> {
        let mut id = 0;
        while let Some((owner, path)) = self.sources.get(id) {
            hash.write_tag("source");
            hash.write_str(owner);
            hash.write_str(path);
            hash.write_str(self.sources.snapshot(id)?.text());
            id += 1;
        }
        if let Some((ws, name, std)) = self.workspace {
            hash.write_tag("workspace");
            hash.write_str(name);
            let mut manifests = BTreeSet::new();
            if ws.graph.root_dir.is_absolute() {
                manifests.insert(ws.graph.root_dir.join("Word.toml"));
            }
            if let Some(root) = std {
                manifests.insert(Path::new(root).join("Word.toml"));
            }
            for dep in ws.graph.transitive_closure(name).ok()? {
                let spec = &ws.graph.crates[&dep];
                crate::single::dependencies::hash_spec(hash, &ws.graph, &dep);
                hash.write_str(&ws.crates[&dep].crate_abi_hash);
                if spec.manifest_path.ends_with("Word.toml") {
                    manifests.insert(spec.manifest_path.clone());
                }
            }
            for file in manifests {
                hash.write_tag("manifest");
                hash.write_str(file.to_str()?);
                hash.write_bytes(&fs::read(file).ok()?);
            }
        }
        let mut search = flags.search.clone();
        if let Some(paths) = std::env::var_os("LIBRARY_PATH") {
            search.extend(std::env::split_paths(&paths));
        }
        hash.write_u64(flags.search.len() as u64);
        for path in &search {
            hash.write_tag("search");
            hash.write_str(path.to_str()?);
        }
        for lib in &flags.libs {
            hash.write_tag("library");
            hash.write_str(lib);
            let mut found = false;
            for dir in &search {
                for ext in ["a", "dylib", "tbd", "so"] {
                    let file = std::path::absolute(dir)
                        .ok()?
                        .join(format!("lib{lib}.{ext}"));
                    let digest = fingerprint(&file)?;
                    if digest != "-" {
                        if digest.len() != 64 {
                            return None;
                        }
                        found = true;
                        hash.write_str(file.to_str()?);
                        hash.write_str(&digest);
                    }
                    if let Some(receipt) = receipt.as_deref_mut() {
                        if receipt
                            .files
                            .get(&file)
                            .is_some_and(|previous| previous != &digest)
                        {
                            return None;
                        }
                        receipt.files.insert(file, digest);
                    }
                }
            }
            if !found {
                return None;
            }
        }
        Some(())
    }
}

fn cache_root() -> Option<PathBuf> {
    if let Some(path) = std::env::var_os("WORD_CACHE_DIR") {
        let path = std::path::absolute(path).ok()?;
        if path
            .ancestors()
            .any(|p| p.is_symlink() && !matches!(p.to_str(), Some("/tmp" | "/var")))
        {
            return None;
        }
    }
    crate::single::cache_root(true)
}

struct BinaryCache {
    path: PathBuf,
    checksum: PathBuf,
    stage: TempDir,
}

impl BinaryCache {
    fn digest(&self, data: &[u8]) -> String {
        word_hash::record::digest(BIN_CACHE, &[self.path.as_os_str().as_encoded_bytes(), data])
    }

    fn open(key: String) -> Option<Self> {
        if key.len() != 64 || !key.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let root = cache_root()?;
        let dir = root.join(BIN_CACHE);
        match fs::DirBuilder::new().mode(0o700).create(&dir) {
            Ok(()) => (),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
            Err(_) => return None,
        }
        let meta = dir.symlink_metadata().ok()?;
        if !meta.is_dir()
            || meta.uid() != root.symlink_metadata().ok()?.uid()
            || meta.mode() & 0o7777 != 0o700
        {
            return None;
        }
        let path = dir.join(key);
        let checksum = path.with_extension("sha256");
        if path.is_symlink() || checksum.is_symlink() {
            return None;
        }
        let staging = path.with_extension(format!("{}.stage", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&staging).ok()?;
        Some(Self {
            path,
            checksum,
            stage: TempDir { path: staging },
        })
    }

    fn hit(&self) -> Option<(PathBuf, String)> {
        let exe = self.stage.path.join("cached");
        let checksum = self.stage.path.join("checksum");
        fs::hard_link(&self.path, &exe).ok()?;
        fs::hard_link(&self.checksum, &checksum).ok()?;
        let meta = exe.symlink_metadata().ok()?;
        let check = checksum.symlink_metadata().ok()?;
        let uid = self.stage.path.metadata().ok()?.uid();
        if !meta.is_file()
            || meta.uid() != uid
            || meta.mode() & 0o7777 != 0o755
            || !check.is_file()
            || check.uid() != uid
            || check.mode() & 0o7777 != 0o600
            || check.len() != 64
        {
            return None;
        }
        let bytes = fs::read(&exe).ok()?;
        let digest = self.digest(&bytes);
        (fs::read_to_string(checksum).ok()? == digest).then_some((exe, digest))
    }

    fn store(&self, exe: &Path) -> io::Result<String> {
        if self.path.is_symlink() || self.checksum.is_symlink() {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let checksum = self.stage.path.join("new.sha256");
        let binary = self.stage.path.join("new");
        let digest = self.digest(&fs::read(exe)?);
        fs::write(&checksum, &digest)?;
        fs::set_permissions(&checksum, fs::Permissions::from_mode(0o600))?;
        fs::set_permissions(exe, fs::Permissions::from_mode(0o755))?;
        fs::hard_link(exe, &binary)?;
        fs::rename(binary, &self.path)?;
        fs::rename(checksum, &self.checksum)?;
        Ok(digest)
    }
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

    fn cache(
        &self,
        unit: &CheckedUnit,
        options: &Options<'_>,
        inputs: &Inputs<'_>,
        flags: &LinkFlags,
        receipt: Option<&mut Receipt>,
    ) -> Option<BinaryCache> {
        if options.cache_mode != crate::single::CacheMode::All {
            return None;
        }
        let mut hash = DomainHasher::new(BIN_CACHE);
        hash.write_str(env!("WORD_BUILD_ID"));
        hash.write_str(env!("CARGO_PKG_VERSION"));
        hash.write_str(unit.target());
        for var in ["SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "DEVELOPER_DIR"] {
            hash.write_bytes(std::env::var_os(var).unwrap_or_default().as_encoded_bytes());
        }
        hash.write_bool(options.opt == word_ir_lower::OptLevel::Release);
        hash.write_bool(options.proof.runtime_checks);
        hash.write_str(options.proof.solver_identity()?);
        hash.write_str(&format!("{:?}", unit.runtime_checks));
        hash.write_str(&format!("{:?}", unit.roots.expose));
        if inputs.workspace.is_none() {
            hash.write_str(&word_hash::crate_abi_hash(
                "",
                unit.program(),
                &Default::default(),
                None,
            ));
        }
        hash.write_str(DISPATCH_BODY);
        hash.write_str(&format!("{:?}", self.dispatch));
        hash.write_bool(options.filter.is_some());
        hash.write_str(options.filter.unwrap_or_default());
        hash.write_u64(self.cases.len() as u64);
        for case in &self.cases {
            hash.write_str(&case.source);
            hash.write_str(&case.name);
        }
        inputs.hash(&mut hash, flags, receipt)?;
        BinaryCache::open(hash.finish_hex())
    }

    pub(super) fn run(
        self,
        unit: &CheckedUnit,
        options: &Options<'_>,
        report: &mut Report,
        inputs: Inputs<'_>,
    ) -> Result<(), String> {
        let start = Instant::now();
        let flags = inputs
            .workspace
            .map_or_else(LinkFlags::default, |(ws, name, _)| {
                LinkFlags::default().for_binary(ws, name)
            });
        let cache = self.cache(unit, options, &inputs, &flags, report.receipt.as_mut());
        let fallback;
        let temp = if let Some(cache) = &cache {
            &cache.stage
        } else {
            fallback = TempDir::create()?;
            &fallback
        };
        let hit = cache
            .as_ref()
            .filter(|_| inputs.warm && !report.stale_receipt)
            .and_then(BinaryCache::hit);
        report.times.cache += start.elapsed();
        let (exe, digest) = if let Some((exe, digest)) = hit {
            (exe, Some(digest))
        } else {
            report.binary_miss = true;
            let start = Instant::now();
            let built = unit
                .to_ir(
                    LowerOptions {
                        keep_pub_exports: true,
                    },
                    options.opt,
                )
                .and_then(|module| build_suite(module, unit.target(), temp, &flags));
            report.times.build += start.elapsed();
            let exe = built?;
            let start = Instant::now();
            let digest = cache.as_ref().and_then(|cache| cache.store(&exe).ok());
            report.times.cache += start.elapsed();
            (exe, digest)
        };
        if let Some(receipt) = &mut report.receipt {
            if receipt.suite(cache.as_ref(), digest, &self.cases).is_none() {
                report.receipt = None;
            }
        }
        execute(&exe, self.cases, options, report);
        Ok(())
    }
}

fn execute(exe: &Path, cases: Vec<Case>, options: &Options<'_>, report: &mut Report) {
    let start = Instant::now();
    for (index, case) in cases.into_iter().enumerate() {
        report.tests.push(run_case(
            exe,
            case,
            index + 1,
            options.timeout,
            &mut report.captured_bytes,
        ));
    }
    report.times.exec += start.elapsed();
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

fn build_suite(
    mut module: IrModule,
    target: &str,
    temp: &TempDir,
    flags: &LinkFlags,
) -> Result<PathBuf, String> {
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
        link_object_with_flags(&obj, &exe, flags)?;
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

pub(super) struct Receipt {
    root: PathBuf,
    key: String,
    files: BTreeMap<PathBuf, String>,
    suites: Vec<String>,
}

fn fingerprint(path: &Path) -> Option<String> {
    let meta = match path.symlink_metadata() {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Some("-".into()),
        _ => return None,
    };
    if path.canonicalize().ok()? != path {
        return None;
    }
    if meta.is_file() {
        return Some(sha256_hex(&fs::read(path).ok()?));
    }
    if !meta.is_dir() {
        return None;
    }
    let mut entries = BTreeSet::new();
    for item in fs::read_dir(path).ok()? {
        let item = item.ok()?;
        let kind = item.file_type().ok()?;
        entries.insert((item.file_name(), kind.is_dir(), kind.is_file()));
    }
    let mut hash = DomainHasher::new("WORD_TEST_DIRECTORY_1");
    for (name, dir, file) in entries {
        hash.write_bytes(name.as_encoded_bytes());
        hash.write_bool(dir);
        hash.write_bool(file);
    }
    Some(format!("d{}", hash.finish_hex()))
}

impl Receipt {
    pub fn open(path: &Path, project: Option<&Path>, options: &Options<'_>) -> Option<Self> {
        if options.cache_mode != crate::single::CacheMode::All {
            return None;
        }
        let root = cache_root()?;
        let mut hash = DomainHasher::new(TEST_RECEIPT);
        hash.write_str(record::build_id());
        hash.write_str(env!("CARGO_PKG_VERSION"));
        hash.write_str(path.to_str()?);
        hash.write_str(project.unwrap_or(Path::new("")).to_str()?);
        hash.write_str(std::env::current_dir().ok()?.to_str()?);
        hash.write_str(options.target);
        hash.write_bool(options.opt == word_ir_lower::OptLevel::Release);
        hash.write_bool(options.proof.runtime_checks);
        hash.write_str(options.proof.solver_identity()?);
        hash.write_bool(options.filter.is_some());
        hash.write_str(options.filter.unwrap_or_default());
        hash.write_str(options.std.unwrap_or(Path::new("")).to_str()?);
        for var in [
            "WORD_STD",
            "WORD_PAL",
            "WORD_UI",
            "LIBRARY_PATH",
            "SDKROOT",
            "MACOSX_DEPLOYMENT_TARGET",
            "DEVELOPER_DIR",
        ] {
            hash.write_bytes(std::env::var_os(var).unwrap_or_default().as_encoded_bytes());
        }
        let mut receipt = Self {
            root,
            key: String::new(),
            files: BTreeMap::new(),
            suites: Vec::new(),
        };
        receipt.scope(
            project.unwrap_or(path),
            project.is_some(),
            options,
            &mut hash,
        )?;
        receipt.key = hash.finish_hex();
        Some(receipt)
    }

    fn scope(
        &mut self,
        path: &Path,
        project: bool,
        options: &Options<'_>,
        hash: &mut DomainHasher,
    ) -> Option<()> {
        let start = if path.is_dir() { path } else { path.parent()? };
        let std = crate::load::std_root(start, options.std).ok()?;
        hash.write_str(std.as_deref().unwrap_or(Path::new("")).to_str()?);
        if let Some(root) = &std {
            self.tree(root, true)?;
        }
        if project {
            let graph = crate::load::workspace_graph(path, options.target, std.as_deref()).ok()?;
            self.tree(path, false)?;
            for name in &graph.topo_order {
                let spec = &graph.crates[name];
                hash.write_str(spec.root_dir.to_str()?);
                crate::single::dependencies::hash_spec(hash, &graph, name);
                self.tree(&spec.root_dir, false)?;
                self.track(&spec.manifest_path)?;
            }
            for file in word_pkg::resolve::selected_sources(&graph).ok()? {
                self.track(&file)?;
            }
        } else if path.is_dir() {
            self.track(path)?;
            for entry in super::directory_entries(path).ok()? {
                if entry == self.root {
                    Self::cache_sources(&entry)?;
                } else {
                    self.scope(
                        &entry,
                        entry.is_dir() && entry.join("Word.toml").is_file(),
                        options,
                        hash,
                    )?;
                }
            }
        } else {
            self.track(path)?;
        }
        Some(())
    }

    fn cache_sources(dir: &Path) -> Option<()> {
        if dir.join("Word.toml").symlink_metadata().is_ok() {
            return None;
        }
        for entry in super::directory_entries(dir).ok()? {
            if !entry.is_dir() {
                return None;
            }
            Self::cache_sources(&entry)?;
        }
        Some(())
    }

    fn track(&mut self, path: &Path) -> Option<()> {
        if !self.files.contains_key(path) {
            self.files.insert(path.to_owned(), fingerprint(path)?);
        }
        Some(())
    }

    fn tree(&mut self, dir: &Path, std: bool) -> Option<()> {
        if self.files.contains_key(dir) || dir == self.root {
            return Some(());
        }
        self.track(dir)?;
        for item in fs::read_dir(dir).ok()? {
            let item = item.ok()?;
            let path = item.path();
            let kind = item.file_type().ok()?;
            if kind.is_symlink() {
                return None;
            }
            if kind.is_dir() {
                if !matches!(item.file_name().to_str(), Some(".git" | "target")) {
                    self.tree(&path, std)?;
                }
            } else if std
                || path.ends_with("Word.toml")
                || path
                    .extension()
                    .is_some_and(|ext| ext == "word" || ext == "v3")
            {
                self.track(&path)?;
            }
        }
        Some(())
    }

    pub fn observe(&mut self, sources: &SourceMap, plain: bool) -> Option<()> {
        let mut id = 0;
        while let Some((_, path)) = sources.get(id) {
            let path = Path::new(path);
            let text = sources.snapshot(id)?.text();
            self.track(path)?;
            if self.files[path] != sha256_hex(text.as_bytes()) {
                return None;
            }
            if plain && text.contains("import") {
                for pair in lexer::tokenize(text).ok()?.windows(2) {
                    if let (lexer::TokenKind::Import, lexer::TokenKind::Str(rel)) =
                        (&pair[0].kind, &pair[1].kind)
                    {
                        self.track(&path.parent()?.join(rel))?;
                    }
                }
            }
            id += 1;
        }
        Some(())
    }

    fn suite(
        &mut self,
        cache: Option<&BinaryCache>,
        digest: Option<String>,
        cases: &[Case],
    ) -> Option<()> {
        self.suites.extend([
            cache?.path.file_name()?.to_str()?.into(),
            digest?,
            cases.len().to_string(),
        ]);
        for case in cases {
            self.suites.extend([case.source.clone(), case.name.clone()]);
        }
        Some(())
    }

    pub fn save(self, report: &Report) -> Option<()> {
        if report.tests.is_empty()
            || !report.errors.is_empty()
            || !report.diagnostics.is_empty()
            || report.tests.iter().any(|case| case.error.is_some())
            || report.proofs.hits != report.proofs.functions
        {
            return None;
        }
        let mut fields = vec![
            crate::trust::seed_notice().to_owned(),
            report.trust.report_fields(&report.unverified),
            report.trust.proven(),
        ];
        for (path, digest) in self.files {
            if fingerprint(&path)? != digest {
                return None;
            }
            fields.extend([path.to_str()?.to_owned(), digest]);
        }
        fields.push(String::new());
        fields.extend(self.suites);
        if fields.iter().any(|s| s.contains('\0')) {
            return None;
        }
        record::write(
            &self.root,
            TEST_RECEIPT,
            &self.key,
            b"test-v1",
            [
                report.proofs.functions,
                report.proofs.hits,
                report.runtime_checks,
            ],
            fields.join("\0").as_bytes(),
        )
        .ok()
    }

    pub fn replay(&self, options: &Options<'_>, report: &mut Report) -> Option<()> {
        let path = self
            .root
            .join(TEST_RECEIPT)
            .join(format!("{}.v1", self.key));
        report.stale_receipt = path.symlink_metadata().is_ok();
        let record = record::read(&self.root, TEST_RECEIPT, &self.key, b"test-v1")?;
        let [functions, hits, runtime_checks] = record.counts;
        if hits != functions {
            return None;
        }
        let mut fields = std::str::from_utf8(&record.payload).ok()?.split('\0');
        let notice = fields.next()?;
        let trust = fields.next()?;
        let proven = fields.next()?;
        let mut matched = 0;
        loop {
            let path = fields.next()?;
            if path.is_empty() {
                break;
            }
            let path = Path::new(path);
            let expected = fields.next()?;
            if let Some(digest) = self.files.get(path) {
                matched += 1;
                if digest != expected {
                    return None;
                }
            } else if fingerprint(path)? != expected {
                return None;
            }
        }
        if matched != self.files.len() {
            return None;
        }
        let mut suites = Vec::new();
        while let Some(key) = fields.next() {
            let cache = BinaryCache::open(key.into())?;
            let (exe, digest) = cache.hit()?;
            if digest != fields.next()? {
                return None;
            }
            let count = fields.next()?.parse::<usize>().ok()?;
            if count == 0 {
                return None;
            }
            let mut cases = Vec::new();
            for _ in 0..count {
                cases.push(Case {
                    source: fields.next()?.into(),
                    name: fields.next()?.into(),
                });
            }
            suites.push((cache, exe, cases));
        }
        if suites.is_empty() {
            return None;
        }
        crate::trust::replay_seed(notice);
        report.replayed = Some((trust.into(), proven.into()));
        report.runtime_checks = runtime_checks;
        report.proofs.record(functions, hits, 0);
        for (_cache, exe, cases) in suites {
            execute(&exe, cases, options, report);
        }
        Some(())
    }
}
