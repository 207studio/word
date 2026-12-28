use super::{Decision, Fragment, FragmentCache, Optimization, RelocFunc};
use crate::debug::{DebugEvent, DebugLocal, DebugType, InlineSite, SourceLocation};
use crate::ir::*;

const MAGIC: &[u8] = b"WIR\x03";
const MAX_BYTES: usize = 32 << 20;
const MAX_ITEMS: usize = 1 << 20;

struct Reader<'a> {
    rest: &'a [u8],
    budget: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.rest.split_at_checked(len)?;
        self.rest = tail;
        Some(head)
    }

    fn reserve<T>(&mut self, count: usize) -> Option<()> {
        self.budget = self
            .budget
            .checked_sub(count.checked_mul(size_of::<T>())?)?;
        Some(())
    }
}

trait Wire: Sized {
    fn put(&self, out: &mut Vec<u8>);
    fn get(r: &mut Reader<'_>) -> Option<Self>;
}

macro_rules! integers {
    ($($t:ty),*) => {$(
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) { out.extend(self.to_le_bytes()); }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                Some(Self::from_le_bytes(r.take(size_of::<Self>())?.try_into().ok()?))
            }
        }
    )*}
}

integers!(u8, u32, i32, u64, i64);

impl Wire for bool {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(u8::from(*self));
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        match u8::get(r)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Wire for IrLiteral {
    fn put(&self, out: &mut Vec<u8>) {
        (self.as_bytes().len() as u32).put(out);
        out.extend(self.as_bytes());
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let len = u32::get(r)? as usize;
        r.reserve::<u8>(len)?;
        Some(Self(r.take(len)?.into()))
    }
}

impl Wire for String {
    fn put(&self, out: &mut Vec<u8>) {
        (self.len() as u32).put(out);
        out.extend(self.as_bytes());
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let len = u32::get(r)? as usize;
        r.reserve::<u8>(len)?;
        Some(std::str::from_utf8(r.take(len)?).ok()?.to_owned())
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (self.len() as u32).put(out);
        for element in self {
            element.put(out);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        let len = u32::get(r)? as usize;
        if len > MAX_ITEMS || len > r.rest.len() {
            return None;
        }
        r.reserve::<T>(len)?;
        (0..len).map(|_| T::get(r)).collect()
    }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self, out: &mut Vec<u8>) {
        self.is_some().put(out);
        if let Some(value) = self {
            value.put(out);
        }
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some(if bool::get(r)? {
            Some(T::get(r)?)
        } else {
            None
        })
    }
}

impl<T: Wire> Wire for Box<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (**self).put(out);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        r.reserve::<T>(1)?;
        Some(Box::new(T::get(r)?))
    }
}

impl Wire for (ValueId, IrType) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }
    fn get(r: &mut Reader<'_>) -> Option<Self> {
        Some((Wire::get(r)?, Wire::get(r)?))
    }
}

macro_rules! ids {
    ($($t:ident),*) => {$(
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) { self.0.put(out); }
            fn get(r: &mut Reader<'_>) -> Option<Self> { Some(Self(u32::get(r)?)) }
        }
    )*}
}

ids!(FuncId, BlockId, SlotId, ValueId, StrId);

macro_rules! record {
    ($t:ident { $($field:ident),* }) => {
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) {
                let Self { $($field),* } = self;
                $($field.put(out);)*
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                Some(Self { $($field: Wire::get(r)?),* })
            }
        }
    }
}

record!(Fragment {
    function,
    optimization
});
record!(Optimization {
    before_inline,
    input_digest,
    retry,
    stable_before,
    stable_after,
    candidate,
    shared,
    decisions
});
record!(Decision {
    name,
    digest,
    visited,
    accepted
});
record!(RelocFunc {
    local_ir,
    callee_keys,
    address_keys,
    extern_sigs,
    literals,
    helpers,
    origin_keys
});
record!(IrFunc {
    id,
    name,
    is_pub,
    crate_name,
    params,
    ret_ty,
    slots,
    blocks,
    value_types,
    leaf_const_ret,
    is_extern_c,
    export_name
});
record!(IrExtern {
    name,
    arg_tys,
    ret_ty
});
record!(StackSlot { id, size, align });
record!(BasicBlock {
    id,
    params,
    insts,
    term
});
record!(DebugType {
    name,
    size,
    encoding
});
record!(DebugLocal {
    name,
    slot,
    ty,
    parameter,
    indirect
});
record!(InlineSite {
    name,
    call,
    instance
});
record!(SourceLocation { file_id, line });

macro_rules! tags {
    ($t:ident { $($v:ident),* }) => {
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) {
                out.push(match self { $(Self::$v => Self::$v as u8),* });
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                match u8::get(r)? {
                    $(x if x == Self::$v as u8 => Some(Self::$v),)*
                    _ => None,
                }
            }
        }
    }
}

tags!(IrType {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
    Ptr,
    Unit
});
tags!(MemWidth {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64
});
tags!(IrBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Min,
    Max,
    SatSub,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    FAdd,
    FSub,
    FMul,
    FDiv,
    FEq,
    FNe,
    FLt,
    FLe,
    FGt,
    FGe
});
tags!(IrUnOp {
    Neg,
    Not,
    FNeg,
    SqrtF64,
    Popcount,
    Clz,
    Ctz
});
tags!(IntrinsicKind {
    IoWriteStr,
    IoWrite,
    IoPrintI64,
    IoPrintln,
    ClockNowNs,
    MemAlloc,
    MemRealloc,
    MemFree,
    OsArgc,
    OsArgv,
    OsExecSh,
    FsOpen,
    FsRead,
    FsWrite,
    FsClose,
    NetTcpListen,
    NetTcpAccept,
    NetTcpConnect,
    NetSend,
    NetRecv,
    NetClose,
    HwOut,
    HwIn,
    MemMove,
    Trap,
    AtomicLoad,
    AtomicStore,
    AtomicCas,
    AtomicFetchAdd,
    ThreadSpawn,
    ThreadJoin,
    OsExit,
    OsEnvLen,
    OsEnv,
    OsSyscall6,
    SyncWait,
    SyncWakeOne,
    IoWriteFloat,
    TimeSleepMs,
    OsCwd,
    FsSeek,
    FsRemoveFile,
    FsStat,
    FsReadDir,
    NetSetReadTimeout,
    NetSetWriteTimeout,
    NetPollReadable,
    MemTryAlloc,
    IoRead,
    IoState,
    IoIsTty
});

macro_rules! variants {
    ($t:ident { $($tag:literal => $v:ident $({ $($field:ident),* })? $(($val:ident))?),* $(,)? }) => {
        impl Wire for $t {
            fn put(&self, out: &mut Vec<u8>) {
                match self {
                    $(Self::$v $({$($field),*})? $(($val))? => {
                        out.push($tag);
                        $($($field.put(out);)*)?
                        $($val.put(out);)?
                    })*
                }
            }
            fn get(r: &mut Reader<'_>) -> Option<Self> {
                match u8::get(r)? {
                    $($tag => Some(Self::$v $({$($field: Wire::get(r)?),*})? $(({let $val = Wire::get(r)?; $val}))?),)*
                    _ => None,
                }
            }
        }
    }
}

variants!(DebugEvent { 0 => Scope(stack), 1 => Local(local) });
variants!(IrRetTy { 0 => Unit, 1 => Scalar(ty), 2 => Slice, 3 => SRet(size) });
variants!(IrParam {
    0 => Scalar { name, val, ty },
    1 => Slice { name, ptr, len },
    2 => AggPtr { name, ptr, size },
});
variants!(Terminator {
    0 => Jump { target, args },
    1 => Branch { cond, then_bb, then_args, else_bb, else_args },
    2 => Return { val, len },
    3 => Unreachable,
});
variants!(Inst {
    0 => Debug(event),
    1 => SourceLine(loc),
    2 => ConstInt { dst, val, ty },
    3 => StrPtr { dst, str_id },
    4 => BinOp { dst, op, lhs, rhs },
    5 => UnOp { dst, op, val },
    6 => MaskU8 { dst, val },
    7 => ConstFloat { dst, bits, ty },
    8 => Cast { dst, val, from, to },
    9 => ExternCall { dst, name, args, arg_tys, ret_ty },
    10 => SlotAddr { dst, slot },
    11 => SRetAddr { dst },
    12 => Load { dst, addr, offset, width },
    13 => Store { addr, offset, val, width },
    14 => MemCopy { dst, src, size },
    15 => MemZero { dst, size },
    16 => FuncAddr { dst, func },
    17 => Call { dst, dst_len, callee, args, sret },
    18 => Intrinsic { dst, dst_len, kind, args },
    19 => CallTable { dst, dst_len, index, callees, args, sret },
});

impl RelocFunc {
    pub fn bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        self.put(&mut bytes);
        bytes
    }
}

impl Fragment {
    pub fn encode(&self, cache: &dyn FragmentCache, domain: &str, key: &str) -> Option<Vec<u8>> {
        let mut out = MAGIC.to_vec();
        self.put(&mut out);
        if out.len() > MAX_BYTES {
            return None;
        }
        let checksum = cache.digest(domain, &[key.as_bytes(), &out]);
        out.extend(checksum.as_bytes());
        Some(out)
    }

    pub fn load(cache: &dyn FragmentCache, domain: &str, key: &str) -> Option<Self> {
        let bytes = cache.load(domain, key)?;
        if bytes.len() > MAX_BYTES + 64 {
            return None;
        }
        let (body, check) = bytes.split_at_checked(bytes.len().checked_sub(64)?)?;
        let rest = body.strip_prefix(MAGIC)?;
        if cache.digest(domain, &[key.as_bytes(), body]).as_bytes() != check {
            return None;
        }
        let mut r = Reader {
            rest,
            budget: 2 * MAX_BYTES,
        };
        let entry = Self::get(&mut r)?;
        if !r.rest.is_empty() || !entry.function.valid() {
            return None;
        }
        if let Some(opt) = &entry.optimization {
            if !opt
                .before_inline
                .iter()
                .chain(&opt.retry)
                .all(RelocFunc::valid)
            {
                return None;
            }
        }
        Some(entry)
    }
}

#[test]
fn table_targets_round_trip_by_name_in_selector_order() {
    let func = IrFunc {
        id: FuncId(3),
        name: "caller".into(),
        is_pub: false,
        crate_name: String::new(),
        params: vec![],
        ret_ty: IrRetTy::Unit,
        slots: vec![],
        value_types: vec![IrType::I64],
        blocks: vec![BasicBlock {
            id: BlockId(0),
            params: vec![],
            insts: vec![
                Inst::ConstInt {
                    dst: ValueId(0),
                    ty: IrType::I64,
                    val: 1,
                },
                Inst::CallTable {
                    dst: None,
                    dst_len: None,
                    index: ValueId(0),
                    callees: vec![FuncId(1), FuncId(0), FuncId(1)],
                    args: vec![],
                    sret: None,
                },
            ],
            term: Terminator::Return {
                val: None,
                len: None,
            },
        }],
        leaf_const_ret: None,
        is_extern_c: false,
        export_name: None,
    };
    let bytes = RelocFunc::capture(&func, &["a".into(), "b".into()], &[], &[], &[], vec![]).bytes();
    let mut reader = Reader {
        rest: &bytes,
        budget: MAX_BYTES,
    };
    let decoded = RelocFunc::get(&mut reader).unwrap();
    assert!(decoded.valid() && reader.rest.is_empty());
    let resolved = decoded
        .resolve(
            "caller",
            FuncId(0),
            |name| match name {
                "a" => Some(FuncId(2)),
                "b" => Some(FuncId(1)),
                _ => None,
            },
            |_| None,
            |_, _| None,
        )
        .unwrap();
    assert_eq!(
        resolved.blocks[0].insts[1].callees(),
        &[FuncId(1), FuncId(2), FuncId(1)]
    );
}
