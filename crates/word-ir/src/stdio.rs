use crate::{
    BasicBlock, BlockId, FuncId, Inst, IntrinsicKind as K, IrBinOp,
    IrBinOp::*,
    IrFunc, IrModule, IrParam, IrRetTy,
    IrType::{self, *},
    MemWidth, SlotId, StackSlot, Terminator, ValueId as V,
};
use std::borrow::Cow;

pub const CAPACITY: usize = 32 * 1024;
const DATA: i64 = 24;
const STREAM: i64 = DATA + CAPACITY as i64;
pub const STATE_BYTES: u32 = (2 * STREAM) as u32;
const DRAIN: i64 = -1;
const FINISH: i64 = -2;
const PROMPT: i64 = -3;
const DESCRIPTOR: i64 = -4;

pub fn is_helper(name: &str) -> bool {
    matches!(name, "$stdio_read" | "$stdio_write" | "$stdio_integer")
}

pub fn emission_order(module: &IrModule) -> impl Iterator<Item = &IrFunc> {
    let start = module
        .functions
        .iter()
        .rposition(|f| !is_helper(&f.name))
        .map_or(0, |i| i + 1);
    let (user, runtime) = module.functions.split_at(start);
    runtime.iter().chain(user)
}

fn call(callee: FuncId, dst: Option<V>, args: &[V]) -> Inst {
    Inst::Call {
        dst,
        dst_len: None,
        callee,
        args: args.to_vec(),
        sret: None,
    }
}

fn value(types: &mut Vec<IrType>, ty: IrType) -> V {
    let v = V(types.len() as u32);
    types.push(ty);
    v
}

struct Builder {
    f: IrFunc,
    current: BlockId,
    threaded: bool,
}

impl Builder {
    fn new(name: &str, types: &[IrType], threaded: bool) -> Self {
        let mut b = Self {
            f: IrFunc {
                id: FuncId(0),
                name: format!("$stdio_{name}"),
                is_pub: false,
                crate_name: String::new(),
                params: types
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| IrParam::Scalar {
                        name: format!("p{i}"),
                        val: V(i as u32),
                        ty,
                    })
                    .collect(),
                ret_ty: IrRetTy::Scalar(I64),
                slots: vec![],
                blocks: vec![],
                value_types: types.to_vec(),
                leaf_const_ret: None,
                is_extern_c: false,
                export_name: None,
            },
            current: BlockId(0),
            threaded,
        };
        b.block();
        b
    }

    fn add(mut self, m: &mut IrModule) -> FuncId {
        let id = FuncId(m.functions.len() as u32);
        self.f.id = id;
        m.fn_index.insert(self.f.name.clone(), id);
        m.functions.push(self.f);
        id
    }

    fn block(&mut self) -> BlockId {
        let id = BlockId(self.f.blocks.len() as u32);
        self.f.blocks.push(BasicBlock {
            id,
            params: vec![],
            insts: vec![],
            term: Terminator::Unreachable,
        });
        id
    }

    fn join<const N: usize>(&mut self) -> (BlockId, [V; N]) {
        let id = self.block();
        let params = std::array::from_fn(|_| value(&mut self.f.value_types, I64));
        self.f.blocks[id.0 as usize].params = params.iter().map(|&v| (v, I64)).collect();
        (id, params)
    }

    fn at(&mut self, id: BlockId) {
        self.current = id;
    }
    fn bb(&mut self) -> &mut BasicBlock {
        &mut self.f.blocks[self.current.0 as usize]
    }
    fn jump(&mut self, target: BlockId, args: &[V]) {
        self.bb().term = Terminator::Jump {
            target,
            args: args.to_vec(),
        };
    }
    fn branch(&mut self, cond: V, then_bb: BlockId, else_bb: BlockId) {
        self.branch_with(cond, then_bb, &[], else_bb, &[]);
    }
    fn branch_with(&mut self, cond: V, then_bb: BlockId, yes: &[V], else_bb: BlockId, no: &[V]) {
        self.bb().term = Terminator::Branch {
            cond,
            then_bb,
            then_args: yes.to_vec(),
            else_bb,
            else_args: no.to_vec(),
        };
    }
    fn ret(&mut self, v: V) {
        self.bb().term = Terminator::Return {
            val: Some(v),
            len: None,
        };
    }
    fn emit(&mut self, ty: IrType, inst: impl FnOnce(V) -> Inst) -> V {
        let dst = value(&mut self.f.value_types, ty);
        self.bb().insts.push(inst(dst));
        dst
    }
    fn int(&mut self, val: i64) -> V {
        self.emit(I64, |dst| Inst::ConstInt { dst, val, ty: I64 })
    }
    fn bin(&mut self, op: IrBinOp, lhs: V, rhs: V) -> V {
        let ty = match op {
            Eq | Ne | Lt | Gt | Le | Ge => Bool,
            _ => I64,
        };
        self.emit(ty, |dst| Inst::BinOp { dst, op, lhs, rhs })
    }
    fn ptr(&mut self, lhs: V, rhs: V) -> V {
        self.emit(Ptr, |dst| Inst::BinOp {
            dst,
            op: Add,
            lhs,
            rhs,
        })
    }
    fn scratch(&mut self, size: i32) -> V {
        let slot = SlotId(self.f.slots.len() as u32);
        self.f.slots.push(StackSlot {
            id: slot,
            size,
            align: 8,
        });
        self.emit(Ptr, |dst| Inst::SlotAddr { dst, slot })
    }
    fn load(&mut self, addr: V, offset: i32, width: MemWidth) -> V {
        self.emit(I64, |dst| Inst::Load {
            dst,
            addr,
            offset,
            width,
        })
    }
    fn store(&mut self, addr: V, offset: i32, val: V, width: MemWidth) {
        self.bb().insts.push(Inst::Store {
            addr,
            offset,
            val,
            width,
        });
    }
    fn intr(&mut self, kind: K, args: &[V]) -> V {
        let ty = if kind == K::IoState { Ptr } else { I64 };
        self.emit(ty, |dst| Inst::Intrinsic {
            kind,
            args: args.to_vec(),
            dst: Some(dst),
            dst_len: None,
        })
    }
    fn unit(&mut self, kind: K, args: &[V]) {
        self.bb().insts.push(Inst::Intrinsic {
            kind,
            args: args.to_vec(),
            dst: None,
            dst_len: None,
        });
    }
    fn lock(&mut self, state: V, zero: V, one: V) {
        if self.threaded {
            let retry = self.block();
            let acquired = self.block();
            self.jump(retry, &[]);
            self.at(retry);
            let old = self.intr(K::AtomicCas, &[state, zero, one]);
            let free = self.bin(Eq, old, zero);
            self.branch(free, acquired, retry);
            self.at(acquired);
        }
    }
    fn unlock(&mut self, state: V, zero: V) {
        if self.threaded {
            self.unit(K::AtomicStore, &[state, zero]);
        }
    }
}

fn reader(threaded: bool, posix: bool) -> Builder {
    let mut b = Builder::new("read", &[Ptr, I64, I64], threaded);
    let (dst, len, line) = (V(0), V(1), V(2));
    let zero = b.int(0);
    let one = b.int(1);
    let cap = b.int(CAPACITY as i64);
    let lf = b.int(10);
    let base = b.intr(K::IoState, &[]);
    let offset = b.int(STREAM);
    let state = b.ptr(base, offset);
    let header = b.int(DATA);
    let buf = b.ptr(state, header);
    b.lock(state, zero, one);
    let (check, [pos]) = b.join();
    let available = b.block();
    let refill = b.block();
    let filled = b.block();
    let stopped = b.block();
    let (next, [i, j, end]) = b.join();
    let more = b.block();
    let chunk_end = b.block();
    let finish = b.block();
    let (done, [result]) = b.join();
    b.jump(check, &[zero]);
    b.at(check);
    let room = b.bin(Lt, pos, len);
    b.branch_with(room, available, &[], done, &[pos]);
    b.at(available);
    let start = b.load(state, 8, MemWidth::I64);
    let limit = b.load(state, 16, MemWidth::I64);
    let ready = b.bin(Lt, start, limit);
    b.branch_with(ready, next, &[pos, start, limit], refill, &[]);
    b.at(refill);
    let n = b.intr(K::FsRead, &[zero, buf, cap]);
    if posix {
        let interrupted = b.int(-4);
        let retry = b.bin(Eq, n, interrupted);
        let received = b.block();
        b.branch(retry, refill, received);
        b.at(received);
    }
    let got = b.bin(Gt, n, zero);
    b.branch(got, filled, stopped);
    b.at(stopped);
    let any = b.bin(Gt, pos, zero);
    b.branch_with(any, done, &[pos], done, &[n]);
    b.at(filled);
    b.store(state, 16, n, MemWidth::I64);
    b.jump(next, &[pos, zero, n]);
    b.at(next);
    let src = b.ptr(buf, j);
    let byte = b.load(src, 0, MemWidth::U8);
    let out = b.ptr(dst, i);
    b.store(out, 0, byte, MemWidth::U8);
    let ii = b.bin(Add, i, one);
    let jj = b.bin(Add, j, one);
    let newline = b.bin(Eq, byte, lf);
    let stop = b.bin(BitAnd, newline, line);
    let full = b.bin(Eq, ii, len);
    let halt = b.bin(BitOr, stop, full);
    b.branch(halt, finish, more);
    b.at(more);
    let exhausted = b.bin(Eq, jj, end);
    b.branch_with(exhausted, chunk_end, &[], next, &[ii, jj, end]);
    b.at(chunk_end);
    b.store(state, 8, jj, MemWidth::I64);
    let is_line = b.bin(Ne, line, zero);
    b.branch_with(is_line, check, &[ii], done, &[ii]);
    b.at(finish);
    b.store(state, 8, jj, MemWidth::I64);
    b.jump(done, &[ii]);
    b.at(done);
    b.unlock(state, zero);
    b.ret(result);
    b
}

fn writer(threaded: bool, posix: bool) -> Builder {
    let mut b = Builder::new("write", &[Ptr, I64, I64], threaded);
    let (src, len, mode) = (V(0), V(1), V(2));
    let zero = b.int(0);
    let one = b.int(1);
    let cap = b.int(CAPACITY as i64);
    let lf = b.int(10);
    let state = b.intr(K::IoState, &[]);
    let header = b.int(DATA);
    let buf = b.ptr(state, header);
    b.lock(state, zero, one);
    let init = b.block();
    let start = b.block();
    let append = b.block();
    let (next, [pos, used]) = b.join();
    let choose = b.block();
    let data = b.block();
    let (put, [byte]) = b.join();
    let (flush, [resume, count]) = b.join();
    let (write, [sent]) = b.join();
    let progress = b.block();
    let drained = b.block();
    let failed = b.block();
    let (done, [pending, result]) = b.join();
    let size = b.load(state, 8, MemWidth::I64);
    let ready = b.block();
    let broken = b.bin(Lt, size, zero);
    b.branch(broken, failed, ready);
    b.at(ready);
    let drain = b.block();
    let check_fd = b.block();
    let force = b.bin(Lt, mode, zero);
    let tty = b.load(state, 16, MemWidth::I64);
    b.branch(force, drain, start);
    b.at(drain);
    let prompt = b.int(PROMPT);
    let before_read = b.bin(Eq, mode, prompt);
    let buffered = b.bin(Le, tty, one);
    let defer = b.bin(BitAnd, before_read, buffered);
    b.branch_with(defer, done, &[size, zero], check_fd, &[]);
    b.at(check_fd);
    let descriptor = b.int(DESCRIPTOR);
    let direct = b.bin(Eq, mode, descriptor);
    let fd = if posix {
        let mask = b.int(u32::MAX as i64);
        b.bin(BitAnd, len, mask)
    } else {
        len
    };
    let other = b.bin(Ne, fd, one);
    let skip = b.bin(BitAnd, direct, other);
    b.branch_with(skip, done, &[size, zero], flush, &[zero, size]);
    b.at(start);
    let unknown = b.bin(Eq, tty, zero);
    b.branch(unknown, init, append);
    b.at(init);
    let scratch = b.scratch(64);
    let is_tty = b.intr(K::IoIsTty, &[scratch]);
    let detected = b.bin(Ne, is_tty, zero);
    let cached = b.bin(Add, detected, one);
    b.store(state, 16, cached, MemWidth::I64);
    b.jump(append, &[]);
    b.at(append);
    b.jump(next, &[zero, size]);
    b.at(next);
    let total = b.bin(Add, len, mode);
    let remaining = b.bin(Lt, pos, total);
    b.branch_with(remaining, choose, &[], done, &[used, total]);
    b.at(choose);
    let payload = b.bin(Lt, pos, len);
    b.branch_with(payload, data, &[], put, &[lf]);
    b.at(data);
    let ptr = b.ptr(src, pos);
    let ch = b.load(ptr, 0, MemWidth::U8);
    b.jump(put, &[ch]);
    b.at(put);
    let out = b.ptr(buf, used);
    b.store(out, 0, byte, MemWidth::U8);
    let i = b.bin(Add, pos, one);
    let n = b.bin(Add, used, one);
    let full = b.bin(Eq, n, cap);
    let eol = b.bin(Eq, byte, lf);
    let status = b.load(state, 16, MemWidth::I64);
    let terminal = b.bin(Gt, status, one);
    let line = b.bin(BitAnd, eol, terminal);
    let send = b.bin(BitOr, full, line);
    b.branch_with(send, flush, &[i, n], next, &[i, n]);
    b.at(flush);
    let empty = b.bin(Eq, count, zero);
    b.branch_with(empty, drained, &[], write, &[zero]);
    b.at(write);
    let ptr = b.ptr(buf, sent);
    let left = b.bin(Sub, count, sent);
    let n = b.intr(
        if posix { K::FsWrite } else { K::IoWrite },
        &[one, ptr, left],
    );
    if posix {
        let interrupted = b.int(-4);
        let again = b.bin(Eq, n, interrupted);
        let received = b.block();
        b.branch_with(again, write, &[sent], received, &[]);
        b.at(received);
    }
    let ok = b.bin(Gt, n, zero);
    b.branch(ok, progress, failed);
    b.at(progress);
    let written = b.bin(Add, sent, n);
    let complete = b.bin(Eq, written, count);
    b.branch_with(complete, drained, &[], write, &[written]);
    b.at(drained);
    b.branch_with(force, done, &[zero, zero], next, &[resume, zero]);
    b.at(failed);
    let err = b.int(-1);
    let final_mode = b.int(FINISH);
    let finishing = b.bin(Eq, mode, final_mode);
    let exit = b.block();
    b.branch_with(finishing, exit, &[], done, &[err, err]);
    b.at(exit);
    b.store(state, 8, err, MemWidth::I64);
    b.unlock(state, zero);
    let code = b.int(4);
    b.unit(K::OsExit, &[code]);
    b.at(done);
    b.store(state, 8, pending, MemWidth::I64);
    b.unlock(state, zero);
    b.ret(result);
    b
}

fn number(write: FuncId) -> Builder {
    let mut b = Builder::new("integer", &[I64, I64], false);
    let (num, lf) = (V(0), V(1));
    let buf = b.scratch(24);
    let end = b.int(24);
    let ten = b.int(10);
    let ascii = b.int(48);
    let minus = b.int(45);
    let zero = b.int(0);
    let one = b.int(1);
    let (digits, [val, pos]) = b.join();
    let sign = b.block();
    let negative = b.block();
    let (output, [start]) = b.join();
    b.jump(digits, &[num, end]);
    b.at(digits);
    let q = b.bin(Div, val, ten);
    let product = b.bin(Mul, q, ten);
    let d = b.bin(Sub, val, product);
    let neg = b.bin(Sub, zero, d);
    let magnitude = b.bin(Max, d, neg);
    let byte = b.bin(Add, ascii, magnitude);
    let i = b.bin(Sub, pos, one);
    let ptr = b.ptr(buf, i);
    b.store(ptr, 0, byte, MemWidth::U8);
    let last = b.bin(Eq, q, zero);
    b.branch_with(last, sign, &[], digits, &[q, i]);
    b.at(sign);
    let signed = b.bin(Lt, num, zero);
    b.branch_with(signed, negative, &[], output, &[i]);
    b.at(negative);
    let j = b.bin(Sub, i, one);
    let ptr = b.ptr(buf, j);
    b.store(ptr, 0, minus, MemWidth::U8);
    b.jump(output, &[j]);
    b.at(output);
    let ptr = b.ptr(buf, start);
    let len = b.bin(Sub, end, start);
    let written = b.emit(I64, |dst| call(write, Some(dst), &[ptr, len, lf]));
    b.ret(written);
    b
}

fn constant(types: &mut Vec<IrType>, insts: &mut Vec<Inst>, val: i64) -> V {
    let dst = value(types, I64);
    insts.push(Inst::ConstInt { dst, val, ty: I64 });
    dst
}

enum Flush {
    Drain,
    Finish,
    Prompt,
    Descriptor(V),
}

fn flush(write: FuncId, types: &mut Vec<IrType>, insts: &mut Vec<Inst>, action: Flush) {
    let zero = constant(types, insts, 0);
    let (arg, mode) = match action {
        Flush::Drain => (zero, DRAIN),
        Flush::Finish => (zero, FINISH),
        Flush::Prompt => (zero, PROMPT),
        Flush::Descriptor(fd) => (fd, DESCRIPTOR),
    };
    let mode = constant(types, insts, mode);
    insts.push(call(write, None, &[zero, arg, mode]));
}

fn output(kind: K, n: usize) -> bool {
    matches!(
        (kind, n),
        (K::IoPrintI64 | K::IoWrite | K::IoPrintln, 1 | 2) | (K::IoWriteStr | K::IoWriteFloat, 2)
    )
}

fn flush_before(kind: K, args: &[V]) -> Option<Flush> {
    match kind {
        K::IoRead | K::FsRead => Some(Flush::Prompt),
        K::FsWrite | K::FsSeek | K::FsClose => args.first().copied().map(Flush::Descriptor),
        K::OsExit => Some(Flush::Finish),
        K::IoWrite | K::OsExecSh | K::OsSyscall6 | K::Trap => Some(Flush::Drain),
        _ => None,
    }
}

pub enum Backend {
    Posix,
    LibSystem,
    Win32,
}

pub fn lower(module: &IrModule, backend: Backend) -> Result<Cow<'_, IrModule>, String> {
    let posix = !matches!(backend, Backend::Win32);
    let mut native_integers = matches!(backend, Backend::LibSystem)
        && module.entry.is_some()
        && module.externs.is_empty()
        && !module.fn_index.contains_key("printf")
        && !module.fn_index.contains_key("fflush");
    let mut read = false;
    let mut write = false;
    let mut integer = false;
    let mut threaded = module.entry.is_none();
    for f in &module.functions {
        threaded |= f.is_extern_c;
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::Intrinsic { kind, args, .. } = inst {
                read |= *kind == K::IoRead;
                if output(*kind, args.len()) {
                    let numeric = args.len() == 1 || *kind == K::IoPrintI64;
                    write = true;
                    integer |= numeric;
                    native_integers &= numeric;
                } else if *kind != K::Trap && flush_before(*kind, args).is_some() {
                    native_integers = false;
                }
                threaded |= *kind == K::ThreadSpawn;
            }
        }
    }
    if !read && (!write || native_integers) {
        return Ok(Cow::Borrowed(module));
    }
    let mut m = module.clone();
    let read = read.then(|| reader(threaded, posix).add(&mut m));
    let write = write.then(|| writer(threaded, posix).add(&mut m));
    let numeric = write.filter(|_| integer).map(|id| number(id).add(&mut m));
    for f in &mut m.functions[..module.functions.len()] {
        let entry = Some(f.id) == module.entry
            || (module.entry.is_none() && (f.is_pub || f.is_extern_c || f.name == "main"));
        for block in &mut f.blocks {
            let insts = &mut block.insts;
            let types = &mut f.value_types;
            for inst in std::mem::take(insts) {
                if let (Some(write), Inst::ExternCall { .. }) = (write, &inst) {
                    flush(write, types, insts, Flush::Drain);
                }
                if let Inst::Intrinsic {
                    kind,
                    ref args,
                    dst,
                    ..
                } = inst
                {
                    if let Some(write) = write {
                        if output(kind, args.len()) {
                            let mode = if kind == K::IoPrintI64 && args.len() == 2 {
                                let zero = constant(types, insts, 0);
                                let mode = value(types, Bool);
                                insts.push(Inst::BinOp {
                                    dst: mode,
                                    op: Ne,
                                    lhs: args[1],
                                    rhs: zero,
                                });
                                mode
                            } else {
                                constant(types, insts, i64::from(kind == K::IoPrintln))
                            };
                            insts.push(if args.len() == 1 || kind == K::IoPrintI64 {
                                call(numeric.unwrap(), dst, &[args[0], mode])
                            } else {
                                call(write, dst, &[args[0], args[1], mode])
                            });
                            continue;
                        }
                        if let Some(action) = flush_before(kind, args) {
                            flush(write, types, insts, action);
                        }
                    }
                    if kind == K::IoRead {
                        insts.push(call(read.unwrap(), dst, args));
                        continue;
                    }
                }
                insts.push(inst);
            }
            if let Some(write) = write {
                if entry && matches!(block.term, Terminator::Return { .. }) {
                    f.leaf_const_ret = None;
                    let action = if module.entry.is_some() {
                        Flush::Finish
                    } else {
                        Flush::Drain
                    };
                    flush(write, types, insts, action);
                }
            }
        }
    }
    m.used_intrinsics = m
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .filter_map(|i| match i {
            Inst::Intrinsic { kind, .. } => Some(*kind),
            _ => None,
        })
        .collect();
    crate::verify::verify_bodies(&m).map_err(|errors| errors.join("\n"))?;
    Ok(Cow::Owned(m))
}
