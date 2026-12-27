use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use word_ir::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind as K, IrBinOp, IrFunc, IrModule, IrParam,
    IrRetTy, IrType, MemWidth, SlotId, StackSlot, StrId, Terminator, ValueId,
};

use crate::macho64::{wrap_macho64_arm64_object, ApplePlatform};
use crate::{apple_artifact, elf_from_module};

mod posix;

struct F {
    func: IrFunc,
    cur: usize,
}

impl F {
    fn new(id: u32, name: &str, param: Option<IrType>) -> (F, Option<ValueId>) {
        let mut f = F {
            func: IrFunc {
                id: FuncId(id),
                name: name.to_string(),
                is_pub: name == "main",
                crate_name: "t".to_string(),
                params: Vec::new(),
                ret_ty: IrRetTy::Scalar(IrType::I64),
                slots: Vec::new(),
                blocks: Vec::new(),
                value_types: Vec::new(),
                leaf_const_ret: None,
                is_extern_c: false,
                export_name: None,
            },
            cur: 0,
        };
        f.cur = f.block().0 as usize;
        let p = param.map(|ty| {
            let val = f.value(ty);
            f.func.params.push(IrParam::Scalar {
                name: "p".to_string(),
                val,
                ty,
            });
            val
        });
        (f, p)
    }

    fn block(&mut self) -> BlockId {
        let id = BlockId(self.func.blocks.len() as u32);
        self.func.blocks.push(BasicBlock {
            id,
            params: Vec::new(),
            insts: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    fn value(&mut self, ty: IrType) -> ValueId {
        self.func.value_types.push(ty);
        ValueId(self.func.value_types.len() as u32 - 1)
    }

    fn push(&mut self, inst: Inst) {
        self.func.blocks[self.cur].insts.push(inst);
    }

    fn term(&mut self, term: Terminator) {
        self.func.blocks[self.cur].term = term;
    }

    fn int(&mut self, val: i64) -> ValueId {
        let ty = IrType::I64;
        let dst = self.value(ty);
        self.push(Inst::ConstInt { dst, val, ty });
        dst
    }

    fn bin(&mut self, op: IrBinOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let cmp = matches!(
            op,
            IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge
        );
        let dst = self.value(if cmp { IrType::Bool } else { IrType::I64 });
        self.push(Inst::BinOp { dst, op, lhs, rhs });
        dst
    }

    fn intr(&mut self, kind: K, args: &[ValueId]) -> ValueId {
        let dst = self.value(if kind == K::MemTryAlloc {
            IrType::Ptr
        } else {
            IrType::I64
        });
        self.push(Inst::Intrinsic {
            dst: Some(dst),
            dst_len: None,
            kind,
            args: args.to_vec(),
        });
        dst
    }

    fn pair(&mut self, kind: K, args: &[ValueId]) -> (ValueId, ValueId) {
        let dst = self.value(IrType::Ptr);
        let len = self.value(IrType::I64);
        self.push(Inst::Intrinsic {
            dst: Some(dst),
            dst_len: Some(len),
            kind,
            args: args.to_vec(),
        });
        (dst, len)
    }

    fn unit(&mut self, kind: K, args: &[ValueId]) {
        self.push(Inst::Intrinsic {
            dst: None,
            dst_len: None,
            kind,
            args: args.to_vec(),
        });
    }

    fn slot(&mut self, size: i32) -> ValueId {
        let slot = SlotId(self.func.slots.len() as u32);
        self.func.slots.push(StackSlot {
            id: slot,
            size,
            align: 8,
        });
        let dst = self.value(IrType::Ptr);
        self.push(Inst::SlotAddr { dst, slot });
        dst
    }

    fn load(&mut self, addr: ValueId, offset: i32, width: MemWidth) -> ValueId {
        let dst = self.value(IrType::I64);
        self.push(Inst::Load {
            dst,
            addr,
            offset,
            width,
        });
        dst
    }

    fn store(&mut self, addr: ValueId, offset: i32, val: ValueId) {
        self.push(Inst::Store {
            addr,
            offset,
            val,
            width: MemWidth::I64,
        });
    }

    fn call(&mut self, callee: u32, args: &[ValueId]) -> ValueId {
        let dst = self.value(IrType::I64);
        self.push(Inst::Call {
            dst: Some(dst),
            dst_len: None,
            callee: FuncId(callee),
            args: args.to_vec(),
            sret: None,
        });
        dst
    }

    fn check(&mut self, cond: ValueId, code: i64) {
        let fail = self.block();
        let ok = self.block();
        self.term(Terminator::Branch {
            cond,
            then_bb: ok,
            then_args: Vec::new(),
            else_bb: fail,
            else_args: Vec::new(),
        });
        self.cur = fail.0 as usize;
        self.ret(code);
        self.cur = ok.0 as usize;
    }

    fn check_eq(&mut self, v: ValueId, want: i64, code: i64) {
        let w = self.int(want);
        let c = self.bin(IrBinOp::Eq, v, w);
        self.check(c, code);
    }

    fn check_negative(&mut self, result: ValueId, code: i64) {
        let zero = self.int(0);
        let negative = self.bin(IrBinOp::Lt, result, zero);
        self.check(negative, code);
    }

    fn check_ge(&mut self, v: ValueId, want: i64, code: i64) {
        let w = self.int(want);
        let c = self.bin(IrBinOp::Ge, v, w);
        self.check(c, code);
    }

    fn repeat(&mut self, count: i64, body: impl FnOnce(&mut F, ValueId)) {
        let zero = self.int(0);
        let limit = self.int(count);
        let head = self.block();
        let inner = self.block();
        let done = self.block();
        let i = self.value(IrType::I64);
        self.func.blocks[head.0 as usize]
            .params
            .push((i, IrType::I64));
        self.term(Terminator::Jump {
            target: head,
            args: vec![zero],
        });
        self.cur = head.0 as usize;
        let more = self.bin(IrBinOp::Lt, i, limit);
        self.term(Terminator::Branch {
            cond: more,
            then_bb: inner,
            then_args: Vec::new(),
            else_bb: done,
            else_args: Vec::new(),
        });
        self.cur = inner.0 as usize;
        body(self, i);
        let one = self.int(1);
        let next = self.bin(IrBinOp::Add, i, one);
        self.term(Terminator::Jump {
            target: head,
            args: vec![next],
        });
        self.cur = done.0 as usize;
    }

    fn ret_val(&mut self, v: ValueId) {
        self.term(Terminator::Return {
            val: Some(v),
            len: None,
        });
    }

    fn ret(&mut self, code: i64) {
        let v = self.int(code);
        self.ret_val(v);
    }
}

#[derive(Default)]
struct M {
    strings: Vec<word_ir::IrLiteral>,
}

impl M {
    fn str(&mut self, f: &mut F, s: &str) -> (ValueId, ValueId) {
        let id = StrId(self.strings.len() as u32);
        self.strings.push(s.into());
        let ptr = f.value(IrType::Ptr);
        f.push(Inst::StrPtr {
            dst: ptr,
            str_id: id,
        });
        let len = f.int(s.len() as i64);
        (ptr, len)
    }

    fn module(self, funcs: Vec<F>) -> IrModule {
        let functions: Vec<IrFunc> = funcs.into_iter().map(|f| f.func).collect();
        let fn_index: BTreeMap<String, FuncId> =
            functions.iter().map(|f| (f.name.clone(), f.id)).collect();
        let mut module = IrModule {
            entry: fn_index.get("main").copied(),
            functions,
            fn_index,
            strings: self.strings,
            layouts: Default::default(),
            consts: Default::default(),
            used_intrinsics: BTreeSet::new(),
            externs: Vec::new(),
        };
        module.used_intrinsics = crate::intrinsics_of(&module);
        module
    }
}

fn macho(module: &IrModule, platform: ApplePlatform) -> Result<Vec<u8>, String> {
    wrap_macho64_arm64_object(&apple_artifact(module, platform)?, platform)
}

fn scratch() -> PathBuf {
    static ID: AtomicU32 = AtomicU32::new(0);
    let dir = std::env::temp_dir().join("a64-runtime-tests").join(format!(
        "{}-{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("scratch dir");
    dir.canonicalize().expect("canonical scratch")
}

fn finish(mut cmd: Command, input: Option<&[u8]>) -> Output {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut attempts = 0u8;
    let mut child = loop {
        match cmd.spawn() {
            Ok(child) => break child,
            Err(err)
                if (err.kind() == std::io::ErrorKind::ExecutableFileBusy
                    || err.raw_os_error() == Some(26))
                    && attempts < 20 =>
            {
                attempts += 1;
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(err) => panic!("spawn: {err:?}"),
        }
    };
    if let Some(input) = input {
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(input)
            .expect("send ELF");
    }
    let start = Instant::now();
    while child.try_wait().expect("wait").is_none() {
        if start.elapsed() > Duration::from_secs(120) {
            let _ = child.kill();
            panic!("program hung");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    child.wait_with_output().expect("output")
}

fn docker() -> Command {
    let mut cmd = Command::new("docker");
    if std::env::var_os("DOCKER_HOST").is_none() {
        if let Some(home) = std::env::var_os("HOME") {
            let sock = Path::new(&home).join(".colima/default/docker.sock");
            if sock.exists() {
                cmd.env("DOCKER_HOST", format!("unix://{}", sock.display()));
            }
        }
    }
    cmd
}

fn docker_ready() -> bool {
    static READY: OnceLock<bool> = OnceLock::new();
    *READY.get_or_init(|| {
        docker()
            .args([
                "run",
                "--rm",
                "--platform",
                "linux/arm64",
                "busybox",
                "true",
            ])
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

fn run_linux(module: &IrModule, env: &[&str], args: &[&str]) -> Option<Output> {
    let elf = elf_from_module(module).expect("elf codegen");
    #[cfg(unix)]
    if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        use std::os::unix::fs::PermissionsExt;
        let dir = scratch();
        let bin = dir.join("p");
        std::fs::write(&bin, elf).expect("write ELF");
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o700)).expect("chmod");
        return Some(run_native(dir, bin, env, args));
    }
    if !docker_ready() {
        eprintln!("SKIP: docker linux/arm64 unavailable; ELF compiled but not executed");
        return None;
    }
    let mut cmd = docker();
    cmd.args([
        "run",
        "--rm",
        "--platform",
        "linux/arm64",
        "--network=none",
        "-i",
    ])
    .stdin(Stdio::piped());
    for e in env {
        cmd.args(["-e", e]);
    }
    cmd.args([
        "busybox",
        "sh",
        "-ec",
        r#"cat >/tmp/p && chmod +x /tmp/p && exec /tmp/p "$@""#,
        "sh",
    ])
    .args(args);
    Some(finish(cmd, Some(&elf)))
}

fn run_macos(module: &IrModule, env: &[&str], args: &[&str]) -> Option<Output> {
    let (dir, bin) = link_macos(module, None)?;
    Some(run_native(dir, bin, env, args))
}

fn link_macos(module: &IrModule, shim: Option<&str>) -> Option<(PathBuf, PathBuf)> {
    let obj = macho(module, ApplePlatform::MacOS).expect("macho codegen");
    if !cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        eprintln!("SKIP: not a macos-arm64 host; Mach-O compiled but not executed");
        return None;
    }
    let dir = scratch();
    let (o, bin) = (dir.join("p.o"), dir.join("p"));
    std::fs::write(&o, obj).expect("write obj");
    let mut cc = Command::new("cc");
    if let Some(source) = shim {
        let path = dir.join("shim.c");
        std::fs::write(&path, source).unwrap();
        cc.arg(path);
    }
    let cc = cc.arg(&o).arg("-o").arg(&bin).output().expect("cc");
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    assert!(
        cc.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    Some((dir, bin))
}

fn run_native(dir: PathBuf, bin: PathBuf, env: &[&str], args: &[&str]) -> Output {
    let mut cmd = Command::new(bin);
    cmd.current_dir(&dir).args(args);
    for e in env {
        let (k, v) = e.split_once('=').expect("env");
        cmd.env(k, v);
    }
    let out = finish(cmd, None);
    let _ = std::fs::remove_dir_all(&dir);
    out
}

#[derive(Clone, Copy, PartialEq)]
enum Os {
    Linux,
    Mac,
}

fn both(build: impl Fn(Os) -> IrModule, env: &[&str], args: &[&str], verify: impl Fn(Os, Output)) {
    if let Some(out) = run_macos(&build(Os::Mac), env, args) {
        verify(Os::Mac, out);
    }
    if let Some(out) = run_linux(&build(Os::Linux), env, args) {
        verify(Os::Linux, out);
    }
}

fn assert_code(os: Os, out: &Output, code: i32) {
    let name = if os == Os::Mac { "macos" } else { "linux" };
    assert_eq!(
        out.status.code(),
        Some(code),
        "{name}: stdout={:?} stderr={:?} status={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        out.status
    );
}

fn fs_module(os: Os) -> IrModule {
    let creat_trunc = match os {
        Os::Linux => 0o1 | 0o100 | 0o1000,
        Os::Mac => 0x1 | 0x200 | 0x400,
    };
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let (p, pl) = m.str(&mut f, "roundtrip.dat");
    let (data, dl) = m.str(&mut f, "roundtrip-payload");
    let flags = f.int(creat_trunc);
    let mode = f.int(0o640);
    let fd = f.intr(K::FsOpen, &[p, pl, flags, mode]);
    f.check_ge(fd, 0, 1);
    let n = f.intr(K::FsWrite, &[fd, data, dl]);
    f.check_eq(n, 17, 2);
    let c = f.intr(K::FsClose, &[fd]);
    f.check_eq(c, 0, 3);
    let again = f.intr(K::FsClose, &[fd]);
    f.check_eq(again, -9, 4);
    let rd = f.int(0);
    let fd = f.intr(K::FsOpen, &[p, pl, rd, rd]);
    f.check_ge(fd, 0, 5);
    let buf = f.slot(64);
    let cap = f.int(64);
    let n = f.intr(K::FsRead, &[fd, buf, cap]);
    f.check_eq(n, 17, 6);
    for at in 0..17 {
        let got = f.load(buf, at, MemWidth::U8);
        f.check_eq(got, i64::from(b"roundtrip-payload"[at as usize]), 7);
    }
    f.intr(K::FsClose, &[fd]);
    let (np, npl) = m.str(&mut f, "/nonexistent/word/a64");
    let missing = f.intr(K::FsOpen, &[np, npl, rd, rd]);
    f.check_eq(missing, -2, 8);
    let neg = f.int(-1);
    let bad = f.intr(K::FsOpen, &[np, neg, rd, rd]);
    f.check_eq(bad, -22, 9);
    let bad_read = f.intr(K::FsRead, &[neg, buf, cap]);
    f.check_eq(bad_read, -9, 10);
    f.ret(0);
    m.module(vec![f])
}

#[test]
fn fs_round_trip_and_negative_errno() {
    both(fs_module, &[], &[], |os, out| assert_code(os, &out, 0));
}

fn tcp_module(os: Os) -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let port_no = 20000 + i64::from(std::process::id() % 20000) + i64::from(os == Os::Linux);
    let refused = if os == Os::Mac { -61 } else { -111 };
    let port = f.int(port_no);
    let lfd = f.intr(K::NetTcpListen, &[port]);
    f.check_ge(lfd, 0, 1);
    let ip = f.int(0x7F00_0001);
    let client = f.intr(K::NetTcpConnect, &[ip, port]);
    f.check_ge(client, 0, 2);
    let server = f.intr(K::NetTcpAccept, &[lfd]);
    f.check_ge(server, 0, 3);
    let zero = f.int(0);
    let short = f.int(10);
    let invalid = f.int(-1);
    let too_long = f.int(1 << 31);
    for kind in [
        K::NetSetReadTimeout,
        K::NetSetWriteTimeout,
        K::NetPollReadable,
    ] {
        for (fd, ms) in [(server, invalid), (server, too_long), (invalid, zero)] {
            let result = f.intr(kind, &[fd, ms]);
            f.check_negative(result, 14);
        }
        let result = f.intr(kind, &[server, short]);
        f.check_eq(result, 0, 15);
    }
    let buf = f.slot(32);
    let cap = f.int(32);
    let timeout = f.intr(K::NetRecv, &[server, buf, cap]);
    f.check_negative(timeout, 16);
    for kind in [
        K::NetSetReadTimeout,
        K::NetSetWriteTimeout,
        K::NetPollReadable,
    ] {
        let result = f.intr(kind, &[server, zero]);
        f.check_eq(result, 0, 17);
    }
    let wait = f.int(1500);
    let (msg, len) = m.str(&mut f, "echo-me!");
    let sent = f.intr(K::NetSend, &[client, msg, len]);
    f.check_eq(sent, 8, 4);
    let ready = f.intr(K::NetPollReadable, &[server, wait]);
    f.check_eq(ready, 1, 18);
    let got = f.intr(K::NetRecv, &[server, buf, cap]);
    f.check_eq(got, 8, 5);
    let back = f.intr(K::NetSend, &[server, buf, got]);
    f.check_eq(back, 8, 6);
    let reply = f.slot(32);
    let got = f.intr(K::NetRecv, &[client, reply, cap]);
    f.check_eq(got, 8, 7);
    let word = f.load(reply, 0, MemWidth::I64);
    f.check_eq(word, i64::from_le_bytes(*b"echo-me!"), 8);
    let dup = f.intr(K::NetTcpListen, &[port]);
    let failed = f.bin(IrBinOp::Lt, dup, zero);
    f.check(failed, 9);
    let c = f.intr(K::NetClose, &[server]);
    f.check_eq(c, 0, 10);
    let eof = f.intr(K::NetPollReadable, &[client, wait]);
    f.check_eq(eof, 1, 19);
    let closed = f.intr(K::NetPollReadable, &[server, zero]);
    f.check_negative(closed, 20);
    let broken = f.slot(8);
    let none = f.int(0);
    f.store(broken, 0, none);
    f.repeat(2000, |f, _| {
        let n = f.intr(K::NetSend, &[client, msg, len]);
        let zero = f.int(0);
        let failed = f.bin(IrBinOp::Lt, n, zero);
        let record = f.block();
        let next = f.block();
        f.term(Terminator::Branch {
            cond: failed,
            then_bb: record,
            then_args: Vec::new(),
            else_bb: next,
            else_args: Vec::new(),
        });
        f.cur = record.0 as usize;
        let one = f.int(1);
        f.store(broken, 0, one);
        f.term(Terminator::Jump {
            target: next,
            args: Vec::new(),
        });
        f.cur = next.0 as usize;
    });
    let seen = f.load(broken, 0, MemWidth::I64);
    f.check_eq(seen, 1, 12);
    for fd in [client, lfd] {
        let c = f.intr(K::NetClose, &[fd]);
        f.check_eq(c, 0, 13);
    }
    let dead = f.int(1);
    let no = f.intr(K::NetTcpConnect, &[ip, dead]);
    f.check_eq(no, refused, 11);
    f.ret(0);
    m.module(vec![f])
}

#[test]
fn tcp_loopback_echo_and_errors() {
    both(tcp_module, &[], &[], |os, out| assert_code(os, &out, 0));
}

fn env_module(_: Os) -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let argc = f.intr(K::OsArgc, &[]);
    f.check_eq(argc, 3, 1);
    let one = f.int(1);
    let (arg, alen) = f.pair(K::OsArgv, &[one]);
    f.check_eq(alen, 2, 2);
    let c = f.load(arg, 1, MemWidth::U8);
    f.check_eq(c, i64::from(b'b'), 3);
    let far = f.int(99);
    let (_, none) = f.pair(K::OsArgv, &[far]);
    f.check_eq(none, 0, 4);

    let (k, kl) = m.str(&mut f, "WORD_T");
    let n = f.intr(K::OsEnvLen, &[k, kl]);
    f.check_eq(n, 5, 5);
    let (v, vl) = f.pair(K::OsEnv, &[k, kl]);
    f.check_eq(vl, 5, 6);
    let first = f.load(v, 0, MemWidth::U8);
    f.check_eq(first, i64::from(b'h'), 7);
    let last = f.load(v, 4, MemWidth::U8);
    f.check_eq(last, i64::from(b'o'), 8);
    let (e, el) = m.str(&mut f, "WORD_EMPTY");
    let n = f.intr(K::OsEnvLen, &[e, el]);
    f.check_eq(n, 0, 9);
    for (key, code) in [
        ("WORD_", 10),
        ("WORD_TT", 11),
        ("WORD_T=h", 12),
        ("WORD_T\0x", 13),
    ] {
        let (k, kl) = m.str(&mut f, key);
        let n = f.intr(K::OsEnvLen, &[k, kl]);
        f.check_eq(n, -1, code);
        let (_, vl) = f.pair(K::OsEnv, &[k, kl]);
        f.check_eq(vl, 0, code);
    }
    let huge = f.int(256);
    let n = f.intr(K::OsEnvLen, &[k, huge]);
    f.check_eq(n, -1, 14);
    f.call(1, &[]);
    f.ret(99);

    let (mut quit, _) = F::new(1, "quit", None);
    let code = quit.int(42);
    quit.unit(K::OsExit, &[code]);
    quit.term(Terminator::Unreachable);
    m.module(vec![f, quit])
}

#[test]
fn argv_env_and_exit_from_nested_call() {
    both(
        env_module,
        &["WORD_T=hello", "WORD_EMPTY="],
        &["ab", "c"],
        |os, out| assert_code(os, &out, 42),
    );
}

const N: i64 = 100_000;

fn thread_module(_: Os) -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let size = f.int(32);
    let cell = f.intr(K::MemAlloc, &[size]);
    let zero = f.int(0);
    f.unit(K::AtomicStore, &[cell, zero]);
    let worker = f.value(IrType::Ptr);
    f.push(Inst::FuncAddr {
        dst: worker,
        func: FuncId(1),
    });
    let constant = f.value(IrType::Ptr);
    f.push(Inst::FuncAddr {
        dst: constant,
        func: FuncId(2),
    });
    let handles = f.slot(32);
    for i in 0..4 {
        let h = f.intr(K::ThreadSpawn, &[worker, cell]);
        f.store(handles, i * 8, h);
    }
    for i in 0..4 {
        let h = f.load(handles, i * 8, MemWidth::I64);
        let r = f.intr(K::ThreadJoin, &[h]);
        f.check_eq(r, -7, 1);
    }
    let total = f.intr(K::AtomicLoad, &[cell]);
    f.check_eq(total, 4 * N, 2);
    let eight = f.int(8);
    let second = f.bin(IrBinOp::Add, cell, eight);
    let spun = f.intr(K::AtomicLoad, &[second]);
    f.check_eq(spun, 4 * 1000, 3);
    f.repeat(300, |f, _| {
        let h = f.intr(K::ThreadSpawn, &[constant, cell]);
        let r = f.intr(K::ThreadJoin, &[h]);
        f.check_eq(r, 1234, 4);
    });
    let wrong = f.int(5);
    let new = f.int(77);
    let old = f.intr(K::AtomicCas, &[cell, wrong, new]);
    f.check_eq(old, 4 * N, 5);
    let still = f.intr(K::AtomicLoad, &[cell]);
    f.check_eq(still, 4 * N, 6);
    let old = f.intr(K::AtomicCas, &[cell, old, new]);
    f.check_eq(old, 4 * N, 7);
    let big = f.int(i64::MAX);
    let old = f.intr(K::AtomicFetchAdd, &[cell, big]);
    f.check_eq(old, 77, 8);
    let wrapped = f.intr(K::AtomicLoad, &[cell]);
    f.check_eq(wrapped, i64::MIN + 76, 9);
    f.unit(K::MemFree, &[cell, size]);
    f.ret(0);

    let (mut w, p) = F::new(1, "thread$work", Some(IrType::Ptr));
    let cell = p.expect("param");
    w.repeat(N, |w, _| {
        let one = w.int(1);
        w.intr(K::AtomicFetchAdd, &[cell, one]);
    });
    let eight = w.int(8);
    let second = w.bin(IrBinOp::Add, cell, eight);
    w.repeat(1000, |w, _| {
        let head = w.block();
        w.term(Terminator::Jump {
            target: head,
            args: Vec::new(),
        });
        w.cur = head.0 as usize;
        let seen = w.intr(K::AtomicLoad, &[second]);
        let one = w.int(1);
        let next = w.bin(IrBinOp::Add, seen, one);
        let old = w.intr(K::AtomicCas, &[second, seen, next]);
        let ok = w.bin(IrBinOp::Eq, old, seen);
        let done = w.block();
        w.term(Terminator::Branch {
            cond: ok,
            then_bb: done,
            then_args: Vec::new(),
            else_bb: head,
            else_args: Vec::new(),
        });
        w.cur = done.0 as usize;
    });
    w.ret(-7);

    let (mut c, _) = F::new(2, "thread$constant", Some(IrType::Ptr));
    c.func.leaf_const_ret = Some(1234);
    c.ret(1234);
    m.strings.clear();
    m.module(vec![f, w, c])
}

#[test]
fn four_threads_fetch_add_cas_and_repeated_join() {
    both(thread_module, &[], &[], |os, out| assert_code(os, &out, 0));
}

fn sync_module(os: Os) -> IrModule {
    let src = match os {
        Os::Linux => {
            r#"
                fn signal(p: i64) -> i64 eff { mem, sync, raw_mem, diverge } {
                    while atomic.load(p, 8) == 4294967297 { sync.wait(p, 8, 1); }
                    atomic.store(p, 0, 42);
                    sync.wake_one(p, 0);
                    ret 7;
                }
                fn main() -> i64 eff { mem, sync, raw_mem, diverge, thread, os } {
                    let p = mem.alloc(16);
                    atomic.store(p, 0, 0);
                    atomic.store(p, 8, 4294967297);
                    sync.wait(p, 8, 2);
                    let h = thread.spawn(signal, p);
                    let woken = 0;
                    while woken == 0 { woken = os.syscall6(98, p + 8, 129, 1, 0, 0, 0); }
                    if woken != 1 { ret 1; }
                    atomic.store(p, 8, 3);
                    sync.wake_one(p, 8);
                    while atomic.load(p, 0) == 0 { sync.wait(p, 0, 0); }
                    let result = thread.join(h) + atomic.load(p, 0);
                    mem.free(p, 16);
                    ret result;
                }
                "#
        }
        Os::Mac => {
            r#"
                fn signal(p: i64) -> i64 eff { mem, sync, raw_mem } {
                    atomic.store(p, 8, 42);
                    sync.wake_one(p, 8);
                    ret 7;
                }
                fn main() -> i64 eff { mem, sync, raw_mem, diverge, thread } {
                    let p = mem.alloc(16);
                    atomic.store(p, 8, 4294967297);
                    sync.wake_one(p, 8);
                    sync.wait(p, 8, 2);
                    let h = thread.spawn(signal, p);
                    while atomic.load(p, 8) == 4294967297 { sync.wait(p, 8, 1); }
                    let result = thread.join(h) + atomic.load(p, 8);
                    mem.free(p, 16);
                    ret result;
                }
                "#
        }
    };
    let tokens = word_parse::lexer::tokenize(src).unwrap();
    let prog = word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap();
    word_ir_lower::compile_to_ir(
        &prog,
        word_ir_lower::LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap()
}

#[test]
fn sync_wait_and_wake_use_private_futexes_or_libsystem() {
    let module = sync_module(Os::Linux);
    let elf = elf_from_module(&module).unwrap();
    for (arg, op) in [(0x2a02_03e2, 128), (crate::enc_movz(2, 1, 0), 129)] {
        let seq = [
            arg,
            crate::enc_movz(1, op, 0),
            crate::enc_movz(3, 0, 0),
            crate::enc_movz(8, 98, 0),
            crate::enc_svc0(),
        ]
        .map(u32::to_le_bytes)
        .concat();
        assert!(elf.windows(seq.len()).any(|w| w == seq));
    }
    let obj = apple_artifact(&sync_module(Os::Mac), ApplePlatform::MacOS).unwrap();
    let words = instruction_words(&obj.code);
    assert!(!words.contains(&crate::enc_svc0()));
    for symbol in ["__ulock_wait", "__ulock_wake"] {
        assert!(obj.extern_relocs.iter().any(|r| r.symbol == symbol));
    }
    both(sync_module, &[], &[], |os, out| assert_code(os, &out, 49));
}

fn misc_module(os: Os) -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let (hello, hl) = m.str(&mut f, "hello ");
    f.intr(K::IoWriteStr, &[hello, hl]);
    let neg = f.int(i64::MIN);
    f.intr(K::IoPrintln, &[neg]);
    let v = f.int(-42);
    f.intr(K::IoPrintI64, &[v]);
    f.intr(K::IoWrite, &[hello, hl]);
    let v = f.int(7);
    f.intr(K::IoWrite, &[v]);
    let n = f.intr(K::IoPrintln, &[hello, hl]);
    f.check_eq(n, 7, 1);
    let one = f.int(1);
    let n = f.intr(K::IoWrite, &[one, hello, hl]);
    f.check_eq(n, 6, 2);
    let bad = f.int(1000);
    let n = f.intr(K::IoWrite, &[bad, hello, hl]);
    f.check_eq(n, -9, 3);

    let t0 = f.intr(K::ClockNowNs, &[]);
    let t1 = f.intr(K::ClockNowNs, &[]);
    f.check_ge(t0, 1, 4);
    let ordered = f.bin(IrBinOp::Ge, t1, t0);
    f.check(ordered, 5);

    let size = f.int(1 << 20);
    let heap = f.intr(K::MemAlloc, &[size]);
    let fresh = f.load(heap, 4096, MemWidth::I64);
    f.check_eq(fresh, 0, 6);
    let word = f.int(i64::from_le_bytes(*b"abcdefgh"));
    f.store(heap, 0, word);
    let two = f.int(2);
    let six = f.int(6);
    let at2 = f.bin(IrBinOp::Add, heap, two);
    f.unit(K::MemMove, &[at2, heap, six]);
    let got = f.load(heap, 0, MemWidth::I64);
    f.check_eq(got, i64::from_le_bytes(*b"ababcdef"), 7);
    f.unit(K::MemMove, &[heap, at2, six]);
    let got = f.load(heap, 0, MemWidth::I64);
    f.check_eq(got, i64::from_le_bytes(*b"abcdefef"), 8);
    let zero = f.int(0);
    f.unit(K::MemMove, &[heap, at2, zero]);
    let got = f.load(heap, 0, MemWidth::I64);
    f.check_eq(got, i64::from_le_bytes(*b"abcdefef"), 9);
    f.unit(K::MemFree, &[heap, size]);

    let (cmd, cl) = m.str(&mut f, "exit 7");
    let status = f.intr(K::OsExecSh, &[cmd, cl]);
    f.check_eq(status, 7, 10);
    let minus = f.int(-1);
    let status = f.intr(K::OsExecSh, &[cmd, minus]);
    f.check_eq(status, -22, 11);

    if os == Os::Linux {
        let getpid = f.int(172);
        let z = f.int(0);
        let pid = f.intr(K::OsSyscall6, &[getpid, z, z, z, z, z, z]);
        f.check_ge(pid, 1, 12);
        let write = f.int(64);
        let n = f.intr(K::OsSyscall6, &[write, one, hello, hl, z, z, z]);
        f.check_eq(n, 6, 13);
    }
    f.ret(0);
    m.module(vec![f])
}

#[test]
fn io_clock_heap_memmove_exec_and_syscall() {
    both(misc_module, &[], &[], |os, out| {
        assert_code(os, &out, 0);
        let mut want = "hello -9223372036854775808\n-42hello 7hello \nhello ".to_string();
        if os == Os::Linux {
            want.push_str("hello ");
        }
        assert_eq!(String::from_utf8_lossy(&out.stdout), want);
    });
}

fn trap_module(kind: K, arg: i64) -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let v = f.int(arg);
    if kind == K::Trap {
        f.unit(kind, &[]);
    } else {
        f.intr(kind, &[v]);
    }
    f.ret(0);
    m.strings.clear();
    m.module(vec![f])
}

#[test]
fn trap_and_failed_alloc_abort() {
    for (kind, arg) in [(K::Trap, 0), (K::MemAlloc, -1), (K::MemAlloc, 1 << 60)] {
        both(
            |_| trap_module(kind, arg),
            &[],
            &[],
            |os, out| match os {
                Os::Linux if !cfg!(all(target_os = "linux", target_arch = "aarch64")) => {
                    assert_code(os, &out, 133);
                }
                Os::Mac | Os::Linux => {
                    use std::os::unix::process::ExitStatusExt;
                    assert_eq!(out.status.signal(), Some(5), "{:?}", out.status);
                }
            },
        );
    }
}

#[test]
fn unsupported_apple_and_elf_intrinsics_fail_closed() {
    for platform in [ApplePlatform::MacOS, ApplePlatform::IOS] {
        for (kind, argc) in [(K::HwOut, 2), (K::HwIn, 1), (K::OsSyscall6, 7)] {
            let (mut f, _) = F::new(0, "main", None);
            let z = f.int(0);
            f.intr(kind, &vec![z; argc]);
            f.ret(0);
            let err = macho(&M::default().module(vec![f]), platform).expect_err("rejected");
            assert!(err.contains("E_TARGET_UNSUPPORTED"), "{err}");
        }
    }
    let exec = |platform| {
        let mut m = M::default();
        let (mut f, _) = F::new(0, "main", None);
        let (c, l) = m.str(&mut f, "true");
        f.intr(K::OsExecSh, &[c, l]);
        f.ret(0);
        macho(&m.module(vec![f]), platform)
    };
    assert!(exec(ApplePlatform::MacOS).is_ok());
    let err = exec(ApplePlatform::IOS).expect_err("no system() on iOS");
    assert!(err.contains("E_TARGET_UNSUPPORTED"), "{err}");

    let (mut f, _) = F::new(0, "main", None);
    let z = f.int(0);
    f.intr(K::HwIn, &[z]);
    f.ret(0);
    let err = elf_from_module(&M::default().module(vec![f])).expect_err("hw on linux");
    assert!(err.contains("forbidden"), "{err}");

    let (mut f, _) = F::new(0, "main", None);
    f.intr(K::AtomicCas, &[]);
    f.ret(0);
    let module = M::default().module(vec![f]);
    for err in [
        elf_from_module(&module).expect_err("arity"),
        macho(&module, ApplePlatform::MacOS).expect_err("arity"),
    ] {
        assert!(err.contains("expects"), "{err}");
    }
}

#[test]
fn oversized_thread_frames_and_symbol_collisions_fail_closed() {
    let build = |size| {
        let (mut f, _) = F::new(0, "main", None);
        f.slot(size);
        let z = f.int(0);
        f.intr(K::ThreadSpawn, &[z, z]);
        f.ret(0);
        M::default().module(vec![f])
    };
    assert!(elf_from_module(&build(4096)).is_ok());
    for err in [
        elf_from_module(&build(2 << 20)).expect_err("frame"),
        macho(&build(2 << 20), ApplePlatform::MacOS).expect_err("frame"),
    ] {
        assert!(err.contains("guard"), "{err}");
    }

    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let (s, l) = m.str(&mut f, "x");
    f.intr(K::IoWriteStr, &[s, l]);
    f.ret(0);
    let (mut clash, _) = F::new(1, "write", None);
    clash.func.is_pub = true;
    clash.ret(0);
    let err = macho(&m.module(vec![f, clash]), ApplePlatform::MacOS).expect_err("clash");
    assert!(err.contains("collides"), "{err}");

    let (mut f, _) = F::new(0, "main", None);
    let z = f.int(0);
    f.unit(K::MemFree, &[z, z]);
    f.ret(0);
    let (mut clash, _) = F::new(1, "free", None);
    clash.func.is_pub = true;
    clash.ret(0);
    let module = M::default().module(vec![f, clash]);
    let err = macho(&module, ApplePlatform::MacOS).expect_err("direct symbol clash");
    assert!(err.contains("collides"), "{err}");
}

#[test]
fn ios_objects_link_against_the_device_sdk() {
    let sdk = Command::new("xcrun")
        .args(["--sdk", "iphoneos", "--show-sdk-path"])
        .output()
        .ok()
        .filter(|o| o.status.success());
    if sdk.is_none() {
        eprintln!("SKIP: no iphoneos SDK; iOS objects compiled but not linked");
    }
    for module in [
        posix::files(),
        posix::clock_and_heap(),
        fs_module(Os::Mac),
        tcp_module(Os::Mac),
        env_module(Os::Mac),
        thread_module(Os::Mac),
        sync_module(Os::Mac),
    ] {
        let obj = macho(&module, ApplePlatform::IOS).expect("ios object");
        if sdk.is_none() {
            continue;
        }
        let dir = scratch();
        let o = dir.join("p.o");
        std::fs::write(&o, obj).expect("write");
        let cc = Command::new("xcrun")
            .args([
                "--sdk",
                "iphoneos",
                "clang",
                "-target",
                "arm64-apple-ios17.0",
            ])
            .arg(&o)
            .arg("-o")
            .arg(dir.join("p"))
            .output()
            .expect("clang");
        assert!(
            cc.status.success(),
            "{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

const SOURCE: &str = r#"
fn work(cell: i64) -> i64 eff { sync, raw_mem } {
    for i in 0..100000 {
        let old: i64 = atomic.fetch_add(cell, 0, 1);
    }
    ret 7;
}

fn main() -> i64 eff { mem, thread, sync, raw_mem, os, io } {
    let cell: i64 = mem.alloc(8);
    atomic.store(cell, 0, 0);
    let a = thread.spawn(work, cell);
    let b = thread.spawn(work, cell);
    let c = thread.spawn(work, cell);
    let d = thread.spawn(work, cell);
    let sum: i64 = thread.join(a) + thread.join(b) + thread.join(c) + thread.join(d);
    let total: i64 = atomic.load(cell, 0);
    let len: i64 = os.env_len("WORD_SRC");
    mem.move_bytes(cell, 1, cell, 0, 7);
    io.println(total);
    io.println(sum);
    os.exit(len);
    ret 1;
}
"#;

#[test]
fn source_program_threads_atomics_env_and_exit() {
    let tokens = word_parse::lexer::tokenize(SOURCE).expect("tokenize");
    let prog = word_parse::parser::Parser::new(tokens)
        .parse_program()
        .expect("parse");
    let module = |keep_pub_exports| {
        word_ir_lower::compile_to_ir(&prog, word_ir_lower::LowerOptions { keep_pub_exports })
            .expect("lower")
    };
    both(
        |os| module(os == Os::Mac),
        &["WORD_SRC=abc"],
        &[],
        |os, out| {
            assert_code(os, &out, 3);
            assert_eq!(String::from_utf8_lossy(&out.stdout), "400000\n28\n");
        },
    );
}

#[test]
fn parallel_loop_edges_preserve_registers_and_spills_across_wide_calls() {
    use word_ir::regalloc::{CopyOp, Location};
    use IrBinOp::{Add, Lt, WrappingAdd, WrappingMul};
    use IrType::{F32, F64, I64};

    let (mut main, _) = F::new(0, "main", None);
    let (mut digest, _) = F::new(1, "digest", None);
    let head = main.block();
    let exit = main.block();
    let buffer = main.slot(65544);
    let base = digest.int(37);
    let mut hash = digest.int(0);
    let mut initial = Vec::new();
    let mut values = Vec::new();
    let mut final_values = Vec::new();
    let types = [I64; 32].into_iter().chain([F64; 12]).chain([F32; 6]);
    for (i, ty) in types.enumerate() {
        let n = (i + 1) as i64;
        let arg = if ty == I64 {
            main.int(n)
        } else {
            let dst = main.value(ty);
            let bits = if ty == F64 {
                (n as f64).to_bits()
            } else {
                (n as f32).to_bits().into()
            };
            main.push(Inst::ConstFloat { dst, ty, bits });
            dst
        };
        initial.push(arg);
        let val = main.value(ty);
        main.func.blocks[head.0 as usize].params.push((val, ty));
        values.push(val);
        let last = main.value(ty);
        main.func.blocks[exit.0 as usize].params.push((last, ty));
        final_values.push(last);

        let val = digest.value(ty);
        digest.func.params.push(IrParam::Scalar {
            name: format!("p{i}"),
            val,
            ty,
        });
        let digit = if ty.is_float() {
            let dst = digest.value(I64);
            digest.push(Inst::Cast {
                dst,
                val,
                from: ty,
                to: I64,
            });
            dst
        } else {
            val
        };
        let product = digest.bin(WrappingMul, hash, base);
        hash = digest.bin(WrappingAdd, product, digit);
    }
    digest.ret_val(hash);
    let counter = main.value(I64);
    main.func.blocks[head.0 as usize]
        .params
        .push((counter, I64));
    initial.push(main.int(0));
    main.term(Terminator::Jump {
        target: head,
        args: initial,
    });
    main.cur = head.0 as usize;
    let mut rotated = values.clone();
    rotated[..32].rotate_left(1);
    rotated[32..44].rotate_right(1);
    rotated[44..].swap(0, 5);
    let result = main.call(1, &rotated);
    main.store(buffer, 65536, result);
    let one = main.int(1);
    let next = main.bin(Add, counter, one);
    let limit = main.int(4);
    let cond = main.bin(Lt, next, limit);
    rotated.push(next);
    values.swap(0, 1);
    values[2] = values[0];
    values.swap(32, 33);
    main.term(Terminator::Branch {
        cond,
        then_bb: head,
        then_args: rotated.clone(),
        else_bb: exit,
        else_args: values,
    });
    main.cur = exit.0 as usize;
    let last = main.call(1, &final_values);
    let saved = main.load(buffer, 65536, MemWidth::I64);
    let sum = main.bin(WrappingAdd, last, saved);
    main.intr(K::IoPrintI64, &[sum]);
    main.ret(0);

    let layout = crate::FnLayout::build(&main.func, true).unwrap();
    let a = &layout.allocation;
    assert_eq!(a.used_gprs, (19..=28).collect::<Vec<_>>());
    assert_eq!(a.used_fprs, (8..=15).collect::<Vec<_>>());
    assert!(a.spills >= 32);
    assert_eq!(
        layout.frame_size as usize,
        (65544 + (18 + a.spills) * 8).next_multiple_of(16)
    );
    let copies = a
        .edge_copies(&main.func.blocks[head.0 as usize], &rotated)
        .unwrap();
    assert!(copies.iter().any(|op| matches!(
        op,
        CopyOp::SaveToScratch {
            src: Location::Reg(_)
        }
    )));
    assert!(copies.iter().any(|op| matches!(
        op,
        CopyOp::SaveToScratch {
            src: Location::FReg(_)
        }
    )));
    assert!(copies.iter().any(|op| matches!(
        op,
        CopyOp::Move {
            src: Location::Stack(_),
            dst: Location::Stack(_)
        }
    )));

    let module = M::default().module(vec![main, digest]);
    word_ir::verify_module(&module).unwrap();
    let expected = word_ir_interp::interpret_entry(&module).unwrap();
    both(
        |_| module.clone(),
        &[],
        &[],
        |os, out| {
            assert_code(os, &out, 0);
            assert_eq!(out.stdout, expected.stdout);
        },
    );
}

fn instruction_words(code: &[u8]) -> Vec<u32> {
    let (words, tail) = code.as_chunks::<4>();
    assert!(tail.is_empty());
    words.iter().copied().map(u32::from_le_bytes).collect()
}

fn copy_function(id: u32, size: i32) -> F {
    let (mut f, dst) = F::new(id, &format!("copy_{size}"), Some(IrType::Ptr));
    f.func.is_pub = true;
    let dst = dst.unwrap();
    let src = f.value(IrType::Ptr);
    f.func.params.push(IrParam::Scalar {
        name: "src".into(),
        val: src,
        ty: IrType::Ptr,
    });
    f.push(Inst::MemCopy { dst, src, size });
    let result = f.bin(IrBinOp::WrappingAdd, dst, src);
    f.ret_val(result);
    f
}

#[test]
fn fixed_copies_match_memmove_and_preserve_addresses() {
    let mut driver = String::from(
        r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static int check(int n, int64_t (*copy)(void *, void *)) {
    _Alignas(16) unsigned char a[2*n+64], b[sizeof a];
    int gaps[] = {0, 1, 7, 31, 16, 32, n-1, n, n+3};
    for (size_t i=0; i<sizeof gaps/sizeof gaps[0]; ++i) for (int reverse=0; reverse<2; ++reverse) {
        int lo = 16 + i%4, hi = lo + gaps[i];
        int d = reverse ? hi : lo, s = reverse ? lo : hi;
        for (int j=0; j<2*n+64; ++j) a[j] = b[j] = j*37 + j/13;
        memmove(b+d, b+s, n);
        if (copy(a+d, a+s) != ((uintptr_t)(a+d) + (uintptr_t)(a+s)) ||
            memcmp(a, b, sizeof a)) {
            fprintf(stderr, "size %d dst %d src %d", n, d, s);
            return 1;
        }
    }
    return 0;
}
int main(void) {
"#,
    );
    let mut funcs = Vec::new();
    for size in (0..=97).chain([127, 128, 129, 4095, 4096, 4097, 65567]) {
        funcs.push(copy_function(funcs.len() as u32, size));
        driver.push_str(&format!(
            "extern int64_t copy_{size}(void *, void *); if (check({size}, copy_{size})) return 1;\n"
        ));
    }
    driver.push_str("return 0; }");
    let module = M::default().module(funcs);
    word_ir::verify_module(&module).unwrap();
    if let Some((dir, bin)) = link_macos(&module, Some(&driver)) {
        assert_code(Os::Mac, &run_native(dir, bin, &[], &[]), 0);
    }
}

#[test]
fn fixed_copies_inline_small_transfers_and_bound_large_loops() {
    let words = |size| {
        let module = M::default().module(vec![copy_function(0, size)]);
        let mut cg = crate::CodegenAArch64::new();
        cg.compile_fn(&module.functions[0], &module, true).unwrap();
        instruction_words(&cg.code)
    };
    let empty = words(0).len();
    for size in [1, 2, 4, 8, 16, 32] {
        assert_eq!(words(size).len(), empty + 2, "size {size}");
    }
    assert_eq!(words(64).len(), empty + 4);
    let large = words(i32::MAX);
    assert!(large.len() <= words(95).len() + 1);
    for pair in [0xacc0_0000, 0xac80_0000, 0xadc0_0000, 0xad80_0000] {
        assert!(large.iter().any(|w| w & 0xffc0_0000 == pair), "{pair:08x}");
    }
}

#[test]
fn release_loop_uses_direct_alu_fpu_and_flag_branches() {
    let source = r#"
        pub fn mix(seed: i64, n: i64, factor: i64, y: f64) -> i64 {
            let a: i64 = seed;
            let x: f64 = 0.0;
            let i: i64 = 0;
            while i < n {
                a = wrapping_add(wrapping_mul(a, factor), seed);
                a = a ^ (a >> 17);
                x = x + y;
                i = i + 1;
            }
            ret wrapping_add(a, x as i64);
        }
    "#;
    let tokens = word_parse::lexer::tokenize(source).unwrap();
    let prog = word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap();
    let artifact = crate::compile_to_object_artifact(&prog).unwrap();
    let words = instruction_words(&artifact.code);
    let end = words
        .iter()
        .position(|w| w & 0xFF80_001F == 0x5480_000B)
        .expect("backward b.lt");
    let displacement = (words[end] << 8) as i32 >> 13;
    let start = end.checked_add_signed(displacement as isize).unwrap();
    let body = &words[start..=end];
    assert!(
        body.iter().all(|w| w & 0x0A00_0000 != 0x0800_0000),
        "memory access: {body:08x?}"
    );
    assert!(body
        .windows(2)
        .any(|p| p[0] & 0xFFE0_FC1F == 0xEB00_001F && p[1] >> 24 == 0x54));
    assert!(body.iter().any(|w| w & 0xFFE0_FC00 == 0xCA80_4400));
    assert!(body.iter().any(|w| w & 0xFFFF_FC00 == 0x9100_0400));
    let madd = *body
        .iter()
        .find(|w| **w & 0xFFE0_8000 == 0x9B00_0000)
        .expect("madd");
    let fadd = *body
        .iter()
        .find(|w| **w & 0xFFE0_FC00 == 0x1E60_2800)
        .expect("fadd");
    assert!([0, 5, 10, 16]
        .iter()
        .all(|shift| matches!((madd >> shift) & 31, 0..=8 | 16..=17 | 19..=28)));
    assert!([0, 5, 16]
        .iter()
        .all(|shift| (8..=15).contains(&((fadd >> shift) & 31))));
}

#[test]
fn narrow_and_float_memory_operands_use_allocated_registers() {
    use word_ir::regalloc::Location;
    let (mut f, arg) = F::new(0, "copy", Some(IrType::Ptr));
    f.func.is_pub = true;
    let addr = arg.unwrap();
    let widths = [
        (MemWidth::I8, IrType::I8, 0x3980_0000, 0x3900_0000),
        (MemWidth::U8, IrType::U8, 0x3940_0000, 0x3900_0000),
        (MemWidth::I16, IrType::I16, 0x7980_0000, 0x7900_0000),
        (MemWidth::U16, IrType::U16, 0x7940_0000, 0x7900_0000),
        (MemWidth::I32, IrType::I32, 0xB980_0000, 0xB900_0000),
        (MemWidth::U32, IrType::U32, 0xB940_0000, 0xB900_0000),
        (MemWidth::F32, IrType::F32, 0xBD40_0000, 0xBD00_0000),
        (MemWidth::F64, IrType::F64, 0xFD40_0000, 0xFD00_0000),
    ];
    let mut pairs = Vec::new();
    for (width, ty, load, store) in widths {
        let val = f.value(ty);
        f.push(Inst::Load {
            dst: val,
            addr,
            offset: 0,
            width,
        });
        f.push(Inst::Store {
            val,
            addr,
            offset: width.bytes() as i32,
            width,
        });
        pairs.push((val, load, store));
    }
    f.ret(1);
    let layout = crate::FnLayout::build(&f.func, true).unwrap();
    assert_eq!(layout.allocation.spills, 0);
    assert_eq!(layout.frame_size, 16);
    let reg = |v| match layout.loc(v).unwrap() {
        Location::Reg(r) | Location::FReg(r) => u32::from(r),
        other => panic!("unexpected location {other:?}"),
    };
    let module = M::default().module(vec![f]);
    let art = apple_artifact(&module, ApplePlatform::MacOS).unwrap();
    let words = instruction_words(&art.code);
    for (v, load, store) in pairs {
        let operands = (reg(addr) << 5) | reg(v);
        assert!(words
            .windows(2)
            .any(|w| w == [load | operands, store | (1 << 10) | operands]));
    }
}

#[test]
fn output_helpers_follow_the_emitted_operand_shape() {
    use crate::macho64::compile_ir_to_macho_arm64_bytes;
    use word_ir::live::{capture, SpanKind};
    for (kind, arity, printer) in [
        (K::IoWrite, 1, Some("$stdio_integer")),
        (K::IoWrite, 2, Some("$stdio_write")),
        (K::IoWrite, 3, None),
        (K::IoPrintln, 1, Some("$stdio_integer")),
        (K::IoPrintln, 2, Some("$stdio_write")),
    ] {
        let mut m = M::default();
        let (mut f, _) = F::new(0, "main", None);
        let one = f.int(1);
        let args = if arity == 1 {
            vec![one]
        } else {
            let (p, n) = m.str(&mut f, "abc");
            if arity == 2 {
                vec![p, n]
            } else {
                vec![one, p, n]
            }
        };
        f.intr(kind, &args);
        f.ret(0);
        let module = m.module(vec![f]);
        for platform in [None, Some(ApplePlatform::MacOS), Some(ApplePlatform::IOS)] {
            let emit = || match platform {
                Some(p) => compile_ir_to_macho_arm64_bytes(&module, p).unwrap(),
                None => elf_from_module(&module).unwrap(),
            };
            let (bytes, plan) = capture(true, emit);
            assert_eq!(bytes, emit());
            let plan = plan.unwrap();
            let mut expected: BTreeSet<_> = printer.into_iter().map(str::to_owned).collect();
            if platform.is_some() && arity == 1 {
                expected = BTreeSet::from(["$rt_print_i64".into()]);
            } else if printer.is_some() {
                expected.insert("$stdio_write".into());
            }
            if platform.is_some() && arity != 1 {
                expected.insert(
                    if printer.is_some() {
                        "$rt_errno"
                    } else {
                        "$rt_write_all"
                    }
                    .into(),
                );
            }
            assert_eq!(plan.planned, expected);
            let emitted = plan
                .spans
                .iter()
                .filter(|s| s.kind == SpanKind::Helper)
                .map(|s| s.owner.clone())
                .collect::<BTreeSet<_>>();
            assert_eq!(emitted, expected);
            for owner in &expected {
                let target = plan.spans.iter().find(|s| &s.owner == owner).unwrap();
                let mut found = false;
                for edge in plan
                    .spans
                    .iter()
                    .flat_map(|s| &s.relocations)
                    .filter(|e| &e.target == owner)
                {
                    let at = edge.offset;
                    let op = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
                    assert_eq!(op >> 26, 0x25);
                    let delta = ((op << 6) as i32) >> 4;
                    assert_eq!(at as i64 + i64::from(delta), target.start as i64);
                    found = true;
                }
                assert!(found);
            }
        }
    }
}
