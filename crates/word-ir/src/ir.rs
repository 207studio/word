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

/// Scalar SSA value type. All aggregates and slices live in explicit `StackSlot`s
/// or pass as scalar pointer / `(ptr, len)` pairs across function boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrType {
    I64,
    U8,
    Bool,
    Ptr,
    Unit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    U8,
    I64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrUnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntrinsicKind {
    IoWriteStr,   // (ptr, len) -> i64
    IoWrite,      // (val_i64) -> i64
    IoPrintI64,   // (val_i64) -> i64
    IoPrintln,    // (ptr, len) -> i64
    ClockNowNs,   // () -> i64
    MemAlloc,     // (size_i64) -> ptr
    MemFree,      // (ptr, size_i64) -> unit
    OsArgc,       // () -> i64
    OsArgv,       // (idx_i64) -> (ptr, len)
    OsExecSh,     // (ptr, len) -> i64
    FsOpen,       // (path_ptr, path_len, flags, mode) -> raw_fd_i64
    FsRead,       // (fd, buf_ptr, buf_len) -> i64
    FsWrite,      // (fd, buf_ptr, buf_len) -> i64
    FsClose,      // (fd) -> i64
    NetTcpListen, // (port) -> raw_fd_i64
    NetTcpAccept, // (lfd) -> raw_fd_i64
    NetTcpConnect,// (ip, port) -> raw_fd_i64
    NetSend,      // (fd, buf_ptr, buf_len) -> i64
    NetRecv,      // (fd, buf_ptr, buf_len) -> i64
    NetClose,     // (fd) -> i64
    HwOut,        // (port, val) -> unit
    HwIn,         // (port) -> i64
}

impl IntrinsicKind {
    pub fn has_side_effects(self) -> bool {
        true
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrParam {
    Scalar { name: String, val: ValueId, ty: IrType },
    Slice { name: String, ptr: ValueId, len: ValueId },
    AggPtr { name: String, ptr: ValueId, size: i32 },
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
    Call {
        dst: Option<ValueId>,
        dst_len: Option<ValueId>,
        callee: FuncId,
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
    pub fn defs(&self) -> Vec<ValueId> {
        match self {
            Inst::ConstInt { dst, .. }
            | Inst::StrPtr { dst, .. }
            | Inst::BinOp { dst, .. }
            | Inst::UnOp { dst, .. }
            | Inst::MaskU8 { dst, .. }
            | Inst::SlotAddr { dst, .. }
            | Inst::SRetAddr { dst }
            | Inst::Load { dst, .. } => vec![*dst],
            Inst::Store { .. } | Inst::MemCopy { .. } | Inst::MemZero { .. } => Vec::new(),
            Inst::Call { dst, dst_len, .. } | Inst::Intrinsic { dst, dst_len, .. } => {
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
            Inst::ConstInt { .. }
            | Inst::StrPtr { .. }
            | Inst::SlotAddr { .. }
            | Inst::SRetAddr { .. } => Vec::new(),
            Inst::BinOp { lhs, rhs, .. } => vec![*lhs, *rhs],
            Inst::UnOp { val, .. } | Inst::MaskU8 { val, .. } => vec![*val],
            Inst::Load { addr, .. } => vec![*addr],
            Inst::Store { addr, val, .. } => vec![*addr, *val],
            Inst::MemCopy { dst, src, .. } => vec![*dst, *src],
            Inst::MemZero { dst, .. } => vec![*dst],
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
                | Inst::SlotAddr { .. }
                | Inst::SRetAddr { .. }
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

#[derive(Debug, Clone)]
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
}

impl IrFunc {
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
    pub strings: Vec<String>,
    pub layouts: TypeLayouts,
    pub consts: ConstEnv,
    pub used_intrinsics: BTreeSet<IntrinsicKind>,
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
