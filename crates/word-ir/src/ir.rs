use std::collections::{BTreeMap, BTreeSet};

use crate::layout::{ConstEnv, TypeLayouts};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StrId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IrLiteral(pub std::sync::Arc<[u8]>);

impl IrLiteral {
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

impl From<&str> for IrLiteral {
    fn from(value: &str) -> Self {
        Self(value.as_bytes().into())
    }
}

impl PartialEq<str> for IrLiteral {
    fn eq(&self, other: &str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl PartialEq<&str> for IrLiteral {
    fn eq(&self, other: &&str) -> bool {
        self == *other
    }
}

/// Scalar SSA value type. All aggregates and slices live in explicit `StackSlot`s
/// or pass as scalar pointer / `(ptr, len)` pairs across function boundaries.
///
/// Value invariant: every SSA value is a 64-bit register. Integers hold the
/// sign-extended (`I*`) or zero-extended (`U*`, `Usize`) canonical value of their
/// type, `Bool` is 0 or 1, `F64` holds raw IEEE-754 bits and `F32` holds its
/// 32 raw bits in the low half with the upper half zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrType {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    /// 64-bit unsigned (`size_t`).
    Usize,
    F32,
    F64,
    Bool,
    Ptr,
    Unit,
}

impl IrType {
    /// `F32` or `F64`.
    pub fn is_float(self) -> bool {
        matches!(self, IrType::F32 | IrType::F64)
    }

    /// `U64` or `Usize`: the only types whose `Div`, `Mod`, `Shr`, `Lt`, `Le`,
    /// `Gt`, `Ge`, `Min` and `Max` must use unsigned machine operations.
    pub fn is_unsigned64(self) -> bool {
        matches!(self, IrType::U64 | IrType::Usize)
    }

    /// Value width in bits (`Ptr`, `Unit` count as 64, `Bool` as 1).
    pub fn bits(self) -> u32 {
        match self {
            IrType::Bool => 1,
            IrType::I8 | IrType::U8 => 8,
            IrType::I16 | IrType::U16 => 16,
            IrType::I32 | IrType::U32 | IrType::F32 => 32,
            _ => 64,
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, IrType::I8 | IrType::I16 | IrType::I32 | IrType::I64)
    }
}

/// Re-establishes the canonical register form of an integer (or `Bool`) value:
/// truncate to `ty`'s width, then sign- or zero-extend. `Bool` keeps bit 0.
pub fn canonical_int(val: i64, ty: IrType) -> i64 {
    match ty {
        IrType::Bool => val & 1,
        IrType::I8 => val as i8 as i64,
        IrType::I16 => val as i16 as i64,
        IrType::I32 => val as i32 as i64,
        IrType::U8 => val as u8 as i64,
        IrType::U16 => val as u16 as i64,
        IrType::U32 => val as u32 as i64,
        _ => val,
    }
}

/// Reference semantics of `Inst::Cast` on raw register values.
///
/// * int/bool -> int: `canonical_int(val, to)`.
/// * int -> float: round to nearest; `U64`/`Usize` sources convert unsigned.
/// * float -> int: truncate toward zero, saturating at `to`'s bounds, NaN -> 0.
/// * `F64` -> `F32` rounds to nearest; `F32` -> `F64` is exact.
pub fn eval_cast(val: i64, from: IrType, to: IrType) -> i64 {
    let as_f64 = |v: i64| match from {
        IrType::F32 => f32::from_bits(v as u32) as f64,
        _ => f64::from_bits(v as u64),
    };
    match (from.is_float(), to) {
        (false, IrType::F32) => {
            let f = if from.is_unsigned64() {
                val as u64 as f32
            } else {
                val as f32
            };
            f.to_bits() as i64
        }
        (false, IrType::F64) => {
            let f = if from.is_unsigned64() {
                val as u64 as f64
            } else {
                val as f64
            };
            f.to_bits() as i64
        }
        (false, _) => canonical_int(val, to),
        (true, IrType::F32) => {
            if from == IrType::F32 {
                val as u32 as i64
            } else {
                (as_f64(val) as f32).to_bits() as i64
            }
        }
        (true, IrType::F64) => as_f64(val).to_bits() as i64,
        (true, IrType::I8) => as_f64(val) as i8 as i64,
        (true, IrType::I16) => as_f64(val) as i16 as i64,
        (true, IrType::I32) => as_f64(val) as i32 as i64,
        (true, IrType::U8) => as_f64(val) as u8 as i64,
        (true, IrType::U16) => as_f64(val) as u16 as i64,
        (true, IrType::U32) => as_f64(val) as u32 as i64,
        (true, IrType::U64 | IrType::Usize | IrType::Ptr) => as_f64(val) as u64 as i64,
        (true, IrType::Bool) => (as_f64(val) != 0.0) as i64,
        (true, IrType::I64 | IrType::Unit) => as_f64(val) as i64,
    }
}

/// Memory access width of `Load`/`Store`. Signed widths sign-extend on load,
/// unsigned widths zero-extend; stores write the low bytes. `F32` moves 4 raw
/// bytes, `F64` 8.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
}

impl MemWidth {
    pub fn bytes(self) -> usize {
        match self {
            MemWidth::I8 | MemWidth::U8 => 1,
            MemWidth::I16 | MemWidth::U16 => 2,
            MemWidth::I32 | MemWidth::U32 | MemWidth::F32 => 4,
            MemWidth::I64 | MemWidth::U64 | MemWidth::F64 => 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrBinOp {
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
    /// IEEE add on two operands of the same float type; result has that type.
    FAdd,
    /// IEEE subtract.
    FSub,
    /// IEEE multiply.
    FMul,
    /// IEEE divide (division by zero yields inf/NaN, never traps).
    FDiv,
    /// Ordered equality, result `Bool`; false if either is NaN.
    FEq,
    /// Unordered inequality, result `Bool`; the only compare that is true on NaN.
    FNe,
    /// Ordered less-than, result `Bool`.
    FLt,
    /// Ordered less-or-equal, result `Bool`.
    FLe,
    /// Ordered greater-than, result `Bool`.
    FGt,
    /// Ordered greater-or-equal, result `Bool`.
    FGe,
}

impl IrBinOp {
    pub fn is_float(self) -> bool {
        matches!(
            self,
            IrBinOp::FAdd | IrBinOp::FSub | IrBinOp::FMul | IrBinOp::FDiv
        ) || self.is_float_compare()
    }

    pub fn is_float_compare(self) -> bool {
        matches!(
            self,
            IrBinOp::FEq | IrBinOp::FNe | IrBinOp::FLt | IrBinOp::FLe | IrBinOp::FGt | IrBinOp::FGe
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrUnOp {
    Neg,
    Not,
    /// Flips the sign bit of an `F32`/`F64` value (NaN included).
    FNeg,
    SqrtF64,
    Popcount,
    Clz,
    Ctz,
}

impl IrUnOp {
    pub fn accepts(self, ty: IrType) -> bool {
        match self {
            Self::Neg | Self::Not => !ty.is_float(),
            Self::FNeg => ty.is_float(),
            Self::SqrtF64 => ty == IrType::F64,
            Self::Popcount | Self::Clz | Self::Ctz => matches!(ty, IrType::I64 | IrType::U64),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntrinsicKind {
    IoWriteStr, // (ptr, len) -> i64
    IoWrite,    // (val_i64) -> i64
    IoPrintI64, // (val_i64) -> i64
    IoPrintln,  // (ptr, len) -> i64
    ClockNowNs, // () -> i64
    MemAlloc,   // (size_i64) -> ptr
    MemRealloc,
    MemFree,        // (ptr, size_i64) -> unit
    OsArgc,         // () -> i64
    OsArgv,         // (idx_i64) -> (ptr, len)
    OsExecSh,       // (ptr, len) -> i64
    FsOpen,         // (path_ptr, path_len, flags, mode) -> raw_fd_i64
    FsRead,         // (fd, buf_ptr, buf_len) -> i64
    FsWrite,        // (fd, buf_ptr, buf_len) -> i64
    FsClose,        // (fd) -> i64
    NetTcpListen,   // (port) -> raw_fd_i64
    NetTcpAccept,   // (lfd) -> raw_fd_i64
    NetTcpConnect,  // (ip, port) -> raw_fd_i64
    NetSend,        // (fd, buf_ptr, buf_len) -> i64
    NetRecv,        // (fd, buf_ptr, buf_len) -> i64
    NetClose,       // (fd) -> i64
    HwOut,          // (port, val) -> unit
    HwIn,           // (port) -> i64
    MemMove,        // (dst_ptr, src_ptr, len) -> unit
    Trap,           // () -> unit
    AtomicLoad,     // (ptr) -> i64
    AtomicStore,    // (ptr, val) -> unit
    AtomicCas,      // (ptr, expected, new) -> old_i64
    AtomicFetchAdd, // (ptr, delta) -> old_i64
    ThreadSpawn,    // (fn_ptr, cell_ptr) -> handle_i64
    ThreadJoin,     // (handle) -> i64
    OsExit,         // (code) -> unit
    OsEnvLen,       // (ptr, len) -> i64
    OsEnv,          // (ptr, len) -> (ptr, len)
    OsSyscall6,     // (n, a, b, c, d, e, f) -> i64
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
    IoIsTty,
}

impl IntrinsicKind {
    pub fn has_side_effects(self) -> bool {
        true
    }
}

/// Function parameter. A by-reference scalar (`inout`, or `view` on an
/// `is_extern_c` function) is `Scalar { ty: IrType::Ptr }`; `inout` aggregates and
/// `inout Slice<T>` (pointing at a 16-byte `{ptr, len}`) are `AggPtr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrParam {
    Scalar {
        name: String,
        val: ValueId,
        ty: IrType,
    },
    Slice {
        name: String,
        ptr: ValueId,
        len: ValueId,
    },
    AggPtr {
        name: String,
        ptr: ValueId,
        size: i32,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IrRetTy {
    Unit,
    Scalar(IrType),
    Slice,
    SRet(i32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StackSlot {
    pub id: SlotId,
    pub size: i32,
    pub align: i32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Inst {
    Debug(Box<crate::debug::DebugEvent>),
    SourceLine(crate::debug::SourceLocation),
    ConstInt {
        dst: ValueId,
        val: i64,
        ty: IrType,
    },
    StrPtr {
        dst: ValueId,
        str_id: StrId,
    },
    BinOp {
        dst: ValueId,
        op: IrBinOp,
        lhs: ValueId,
        rhs: ValueId,
    },
    UnOp {
        dst: ValueId,
        op: IrUnOp,
        val: ValueId,
    },
    MaskU8 {
        dst: ValueId,
        val: ValueId,
    },
    /// Float constant. `bits` are raw IEEE-754 bits; for `ty == F32` the low 32
    /// bits are the `f32` and the upper 32 are zero. `ty` is `F32` or `F64`.
    ConstFloat {
        dst: ValueId,
        bits: u64,
        ty: IrType,
    },
    /// Conversion with the semantics of `eval_cast(val, from, to)`.
    /// `from == value_types[val]` and `to == value_types[dst]`. With `from == to`
    /// on a narrow integer it re-canonicalises the register.
    Cast {
        dst: ValueId,
        val: ValueId,
        from: IrType,
        to: IrType,
    },
    /// Call of an imported C symbol (never mangled; listed in `IrModule::externs`
    /// with the same signature). `args[i]` has type `arg_tys[i]`; pointers are
    /// `Ptr`, a `view Slice<T>` is `(Ptr, Usize)`. Arguments use the C ABI
    /// (narrow integers extended as C `int`s). `dst` is `None` iff
    /// `ret_ty == Unit`. Backends must canonicalise the returned register per
    /// `ret_ty` (bool to 0/1). Side effecting: never folded, removed, duplicated
    /// or reordered against memory operations or other calls.
    ExternCall {
        dst: Option<ValueId>,
        name: String,
        args: Vec<ValueId>,
        arg_tys: Vec<IrType>,
        ret_ty: IrType,
    },
    SlotAddr {
        dst: ValueId,
        slot: SlotId,
    },
    SRetAddr {
        dst: ValueId,
    },
    Load {
        dst: ValueId,
        addr: ValueId,
        offset: i32,
        width: MemWidth,
    },
    Store {
        addr: ValueId,
        offset: i32,
        val: ValueId,
        width: MemWidth,
    },
    MemCopy {
        dst: ValueId,
        src: ValueId,
        size: i32,
    },
    MemZero {
        dst: ValueId,
        size: i32,
    },
    /// Address of `func`, whose signature is `(Ptr) -> I64`. `dst` is `Ptr`.
    FuncAddr {
        dst: ValueId,
        func: FuncId,
    },
    Call {
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        callee: FuncId,
        args: Vec<ValueId>,
        sret: Option<ValueId>,
    },
    CallTable {
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        index: ValueId,
        callees: Vec<FuncId>,
        args: Vec<ValueId>,
        sret: Option<ValueId>,
    },
    Intrinsic {
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        kind: IntrinsicKind,
        args: Vec<ValueId>,
    },
}

impl Inst {
    pub fn callees(&self) -> &[FuncId] {
        match self {
            Self::Call { callee, .. } => std::slice::from_ref(callee),
            Self::CallTable { callees, .. } => callees,
            _ => &[],
        }
    }

    pub(crate) fn callees_mut(&mut self) -> &mut [FuncId] {
        match self {
            Self::Call { callee, .. } => std::slice::from_mut(callee),
            Self::CallTable { callees, .. } => callees,
            _ => &mut [],
        }
    }

    pub fn defs(&self) -> Vec<ValueId> {
        match self {
            Inst::ConstInt { dst, .. }
            | Inst::StrPtr { dst, .. }
            | Inst::BinOp { dst, .. }
            | Inst::UnOp { dst, .. }
            | Inst::MaskU8 { dst, .. }
            | Inst::SlotAddr { dst, .. }
            | Inst::SRetAddr { dst }
            | Inst::Load { dst, .. }
            | Inst::FuncAddr { dst, .. }
            | Inst::ConstFloat { dst, .. }
            | Inst::Cast { dst, .. } => vec![*dst],
            Inst::ExternCall { dst, .. } => dst.iter().copied().collect(),
            Inst::Debug(_)
            | Inst::SourceLine(_)
            | Inst::Store { .. }
            | Inst::MemCopy { .. }
            | Inst::MemZero { .. } => Vec::new(),
            Inst::Call { dst, dst_len, .. }
            | Inst::CallTable { dst, dst_len, .. }
            | Inst::Intrinsic { dst, dst_len, .. } => {
                let mut out = Vec::new();
                if let Some(d) = dst {
                    out.push(*d);
                }
                if let Some(dl) = dst_len {
                    out.push(*dl);
                }
                out
            }
        }
    }

    pub fn uses(&self) -> Vec<ValueId> {
        match self {
            Inst::Debug(_)
            | Inst::SourceLine(_)
            | Inst::ConstInt { .. }
            | Inst::StrPtr { .. }
            | Inst::SlotAddr { .. }
            | Inst::SRetAddr { .. }
            | Inst::ConstFloat { .. }
            | Inst::FuncAddr { .. } => Vec::new(),
            Inst::Cast { val, .. } => vec![*val],
            Inst::ExternCall { args, .. } => args.clone(),
            Inst::BinOp { lhs, rhs, .. } => vec![*lhs, *rhs],
            Inst::UnOp { val, .. } | Inst::MaskU8 { val, .. } => vec![*val],
            Inst::Load { addr, .. } => vec![*addr],
            Inst::Store { addr, val, .. } => vec![*addr, *val],
            Inst::MemCopy { dst, src, .. } => vec![*dst, *src],
            Inst::MemZero { dst, .. } => vec![*dst],
            Inst::CallTable {
                index, args, sret, ..
            } => std::iter::once(index)
                .chain(args)
                .chain(sret)
                .copied()
                .collect(),
            Inst::Call { args, sret, .. } => {
                let mut out = args.clone();
                if let Some(s) = sret {
                    out.push(*s);
                }
                out
            }
            Inst::Intrinsic { args, .. } => args.clone(),
        }
    }

    pub fn is_pure(&self) -> bool {
        matches!(
            self,
            Inst::ConstInt { .. }
                | Inst::StrPtr { .. }
                | Inst::BinOp { .. }
                | Inst::UnOp { .. }
                | Inst::MaskU8 { .. }
                | Inst::ConstFloat { .. }
                | Inst::Cast { .. }
                | Inst::SlotAddr { .. }
                | Inst::SRetAddr { .. }
                | Inst::FuncAddr { .. }
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Jump {
        target: BlockId,
        args: Vec<ValueId>,
    },
    Branch {
        cond: ValueId,
        then_bb: BlockId,
        then_args: Vec<ValueId>,
        else_bb: BlockId,
        else_args: Vec<ValueId>,
    },
    Return {
        val: Option<ValueId>,
        len: Option<ValueId>,
    },
    Unreachable,
}

impl Terminator {
    pub fn uses(&self) -> Vec<ValueId> {
        match self {
            Terminator::Jump { args, .. } => args.clone(),
            Terminator::Branch {
                cond,
                then_args,
                else_args,
                ..
            } => {
                let mut out = vec![*cond];
                out.extend_from_slice(then_args);
                out.extend_from_slice(else_args);
                out
            }
            Terminator::Return { val, len } => {
                let mut out = Vec::new();
                if let Some(v) = val {
                    out.push(*v);
                }
                if let Some(l) = len {
                    out.push(*l);
                }
                out
            }
            Terminator::Unreachable => Vec::new(),
        }
    }

    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Terminator::Jump { target, .. } => vec![*target],
            Terminator::Branch {
                then_bb, else_bb, ..
            } => vec![*then_bb, *else_bb],
            Terminator::Return { .. } | Terminator::Unreachable => Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub params: Vec<(ValueId, IrType)>,
    pub insts: Vec<Inst>,
    pub term: Terminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrFunc {
    pub id: FuncId,
    pub name: String,
    pub is_pub: bool,
    pub crate_name: String,
    pub params: Vec<IrParam>,
    pub ret_ty: IrRetTy,
    pub slots: Vec<StackSlot>,
    pub blocks: Vec<BasicBlock>,
    pub value_types: Vec<IrType>,
    /// Populated by `opt`: if this function is a pure frameless constant return `ret c`,
    /// backends may emit their minimal leaf fast-path.
    pub leaf_const_ret: Option<i64>,
    /// Declared `extern "C"` with a body: follows the C ABI, is never mangled and
    /// is an optimisation/DCE root.
    pub is_extern_c: bool,
    /// Raw C symbol name for `is_extern_c` functions, `None` otherwise.
    pub export_name: Option<String>,
}

/// An imported C symbol that the module calls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrExtern {
    pub name: String,
    pub arg_tys: Vec<IrType>,
    /// `Unit` for `void`.
    pub ret_ty: IrType,
}

impl IrFunc {
    pub fn use_counts(&self) -> Vec<usize> {
        let mut counts = vec![0; self.value_types.len()];
        for block in &self.blocks {
            for v in block
                .insts
                .iter()
                .flat_map(Inst::uses)
                .chain(block.term.uses())
            {
                counts[v.0 as usize] += 1;
            }
        }
        counts
    }

    pub fn abi_param_count(&self) -> usize {
        let sret = if matches!(self.ret_ty, IrRetTy::SRet(_)) {
            1
        } else {
            0
        };
        sret + self
            .params
            .iter()
            .map(|p| match p {
                IrParam::Slice { .. } => 2,
                IrParam::Scalar { .. } | IrParam::AggPtr { .. } => 1,
            })
            .sum::<usize>()
    }
}

#[derive(Debug, Clone)]
pub struct IrModule {
    pub functions: Vec<IrFunc>,
    pub fn_index: BTreeMap<String, FuncId>,
    pub entry: Option<FuncId>,
    pub strings: Vec<IrLiteral>,
    pub layouts: TypeLayouts,
    pub consts: ConstEnv,
    pub used_intrinsics: BTreeSet<IntrinsicKind>,
    /// Imported C symbols referenced by some `Inst::ExternCall`, sorted by name.
    pub externs: Vec<IrExtern>,
}

impl IrModule {
    pub fn has_slice_return(&self) -> bool {
        self.functions
            .iter()
            .any(|f| matches!(f.ret_ty, IrRetTy::Slice))
    }

    pub fn uses_intrinsic(&self, kind: IntrinsicKind) -> bool {
        self.used_intrinsics.contains(&kind)
    }

    pub fn uses_any_intrinsic(&self, kinds: &[IntrinsicKind]) -> bool {
        kinds.iter().any(|k| self.used_intrinsics.contains(k))
    }
}
