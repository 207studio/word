use word_ast::ast::{BinOp, Ownership, Span, UnOp};

pub use crate::build::build_hir;
use crate::const_eval::ConstTable;
use crate::ids::{CrateId, DefId, DefKind, DefTable, LocalId, Visibility};
use crate::summary::SummaryStore;
use crate::ty::HirTy;

#[derive(Debug, Clone)]
pub struct HirError {
    pub code: &'static str,
    pub owner_crate: String,
    pub function: String,
    pub span: Span,
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntrinsicKind {
    SliceGet,
    SliceSet,
    SliceSub,
    SliceFromArray,
    SliceFromBuf,
    SliceFromStr,
    SliceLen,
    SliceLoad,
    SliceStore,
    SlicePtr,
    StrPtr,
    MemAlloc,
    MemRealloc,
    MemFree,
    MemPut,
    MemTake,
    MemCopy,
    MemSlice,
    MemPlace,
    MemSizeOf,
    MemLoad,
    MemStore,
    MemMove,
    Io,
    Os,
    Fs,
    Net,
    Hw,
    Atomic,
    Thread,
    Clock,
    Trap,
    Min,
    Max,
    SatSub,
    Wrapping,
    Old,
    Other,
}

#[derive(Debug, Clone)]
pub enum HirCallTarget {
    Direct(DefId, Vec<HirTy>),
    Iface {
        iface: DefId,
        method_name: String,
        type_args: Vec<HirTy>,
    },
    Intrinsic(IntrinsicKind, String, Vec<HirTy>),
    Unresolved(String, Vec<HirTy>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HirVarRef {
    Local(LocalId),
    Const(DefId),
    Ret,
    Unresolved,
}

#[derive(Debug, Clone)]
pub struct HirExpr {
    pub kind: HirExprKind,
    pub ty: HirTy,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum HirExprKind {
    Int(i64),
    Float(u64),
    Bool(bool),
    Str(String),
    Unit,
    Var {
        name: String,
        res: HirVarRef,
    },
    UnOp(UnOp, Box<HirExpr>),
    BinOp(BinOp, Box<HirExpr>, Box<HirExpr>),
    Cast(Box<HirExpr>, HirTy),
    FieldAccess(Box<HirExpr>, String),
    ElemLoad {
        container: Box<HirExpr>,
        index: Box<HirExpr>,
    },
    Call {
        target: HirCallTarget,
        args: Vec<HirExpr>,
    },
    MethodCall {
        receiver: Box<HirExpr>,
        method: String,
        target: HirCallTarget,
        args: Vec<HirExpr>,
    },
    ArrayLit(Vec<HirExpr>),
    ArrayRepeat(Box<HirExpr>, usize),
    ArrayRepeatConst {
        value: Box<HirExpr>,
        len: usize,
        const_name: String,
    },
    StructLit {
        def: Option<DefId>,
        name: String,
        fields: Vec<(String, HirExpr)>,
    },
    EnumVariant {
        def: Option<DefId>,
        enum_name: String,
        variant: String,
        payload: Option<Box<HirExpr>>,
    },
    NewResource {
        def: Option<DefId>,
        name: String,
        state: String,
    },
    If {
        cond: Box<HirExpr>,
        then_body: Vec<HirStmt>,
        else_body: Vec<HirStmt>,
    },
    Match {
        scrutinee: Box<HirExpr>,
        arms: Vec<HirMatchArm>,
    },
    Try(Box<HirExpr>),
    Opaque,
}

#[derive(Debug, Clone)]
pub struct HirMatchArm {
    pub pattern: Option<HirExpr>,
    pub binding: Option<(String, LocalId, HirTy)>,
    pub body: Vec<HirStmt>,
}

#[derive(Debug, Clone)]
pub struct HirStmt {
    pub kind: HirStmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum HirStmtKind {
    Let {
        local: LocalId,
        name: String,
        ownership: Ownership,
        ty: HirTy,
        refinement: Option<HirExpr>,
        value: HirExpr,
    },
    LetMatch {
        local: LocalId,
        name: String,
        ownership: Ownership,
        ty: HirTy,
        refinement: Option<HirExpr>,
        scrutinee: HirExpr,
        arms: Vec<HirMatchArm>,
    },
    Assign {
        name: String,
        target: HirVarRef,
        value: HirExpr,
    },
    FieldAssign {
        target: String,
        root: HirVarRef,
        fields: Vec<String>,
        field_ty: HirTy,
        value: HirExpr,
    },
    ElemStore {
        container: String,
        root: HirVarRef,
        elem_ty: HirTy,
        index: HirExpr,
        value: HirExpr,
    },
    If {
        cond: HirExpr,
        then_body: Vec<HirStmt>,
        else_body: Vec<HirStmt>,
    },
    Match {
        scrutinee: HirExpr,
        arms: Vec<HirMatchArm>,
    },
    While {
        cond: HirExpr,
        invariants: Vec<HirExpr>,
        decreases: Option<HirExpr>,
        body: Vec<HirStmt>,
    },
    Break,
    Return(HirExpr),
    Expr(HirExpr),
    Transition {
        var: String,
        root: HirVarRef,
        new_state: String,
    },
    Consume {
        var: String,
        root: HirVarRef,
    },
}

#[derive(Debug, Clone)]
pub struct HirStruct {
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<(String, HirTy)>,
    pub drop: Option<DefId>,
    pub models: Vec<HirModel>,
    pub invariants: Vec<HirExpr>,
    pub defaults: Vec<Option<HirExpr>>,
    pub locals: Vec<HirLocal>,
}

#[derive(Debug, Clone)]
pub struct HirModel {
    pub name: String,
    pub ty: HirTy,
    pub expr: Option<HirExpr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HirIface {
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub type_params: Vec<String>,
    pub methods: Vec<HirIfaceMethod>,
}

#[derive(Debug, Clone)]
pub struct HirIfaceMethod {
    pub name: String,
    pub params: Vec<HirParam>,
    pub ret_ty: HirTy,
    pub requires: Vec<HirExpr>,
    pub ensures: Vec<HirExpr>,
    pub decreases: Option<HirExpr>,
    pub ret_refinement: Option<HirExpr>,
    pub locals: Vec<HirLocal>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HirEnum {
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<HirVariant>,
    pub drop: Option<DefId>,
}

#[derive(Debug, Clone)]
pub struct HirVariant {
    pub name: String,
    pub discriminant: i64,
    pub payload: Option<HirTy>,
}

#[derive(Debug, Clone)]
pub struct HirResource {
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub states: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct HirParam {
    pub name: String,
    pub ownership: Ownership,
    pub ty: HirTy,
    pub local: LocalId,
    pub span: Span,
    pub refinement: Option<HirExpr>,
}

#[derive(Debug, Clone)]
pub struct HirExternFn {
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub params: Vec<HirParam>,
    pub ret_ty: HirTy,
}

#[derive(Debug, Clone)]
pub struct HirLocal {
    pub id: LocalId,
    pub name: String,
    pub ty: HirTy,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HirFn {
    pub def_id: DefId,
    pub owner_crate: CrateId,
    pub crate_name: String,
    pub name: String,
    pub vis: Visibility,
    pub type_params: Vec<String>,
    pub params: Vec<HirParam>,
    pub ret_ty: HirTy,
    pub ret_ownership: Ownership,
    pub requires: Vec<HirExpr>,
    pub ensures: Vec<HirExpr>,
    pub decreases: Option<HirExpr>,
    pub ret_refinement: Option<HirExpr>,
    pub locals: Vec<HirLocal>,
    pub body: Vec<HirStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HirDrop {
    pub def: DefId,
    pub target: Option<DefId>,
    pub crate_name: String,
    pub type_name: String,
    pub self_local: LocalId,
    pub locals: Vec<HirLocal>,
    pub body: Vec<HirStmt>,
}

#[derive(Debug, Clone)]
pub struct HirProgram {
    pub defs: DefTable,
    pub consts: ConstTable,
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub resources: Vec<HirResource>,
    pub externs: Vec<HirExternFn>,
    pub fns: Vec<HirFn>,
    pub drops: Vec<HirDrop>,
    pub ifaces: Vec<HirIface>,
    pub summaries: SummaryStore,
    pub errors: Vec<HirError>,
    pub program_enum_count: usize,
    pub program_resource_count: usize,
}

fn by_def<T>(items: &[T], id: DefId, def: impl Fn(&T) -> DefId) -> Option<&T> {
    let index = items.binary_search_by_key(&id, def).ok()?;
    items.get(index)
}

impl HirProgram {
    pub fn fn_by_def(&self, id: DefId) -> Option<&HirFn> {
        by_def(&self.fns, id, |f| f.def_id)
    }

    pub fn fn_by_name(&self, context_crate: &str, name: &str) -> Option<&HirFn> {
        self.fn_by_def(self.defs.lookup(DefKind::Fn, context_crate, name)?)
    }

    pub fn struct_by_def(&self, id: DefId) -> Option<&HirStruct> {
        by_def(&self.structs, id, |s| s.def)
    }

    pub fn enum_by_def(&self, id: DefId) -> Option<&HirEnum> {
        by_def(&self.enums, id, |e| e.def)
    }

    pub fn resource_by_def(&self, id: DefId) -> Option<&HirResource> {
        by_def(&self.resources, id, |r| r.def)
    }

    pub fn extern_by_def(&self, id: DefId) -> Option<&HirExternFn> {
        by_def(&self.externs, id, |e| e.def)
    }

    pub fn drop_for_type(&self, id: DefId) -> Option<&HirDrop> {
        self.drops.iter().find(|d| d.target == Some(id))
    }

    pub fn user_enums(&self) -> &[HirEnum] {
        &self.enums[..self.program_enum_count.min(self.enums.len())]
    }

    pub fn builtin_enums(&self) -> &[HirEnum] {
        &self.enums[self.program_enum_count.min(self.enums.len())..]
    }

    pub fn builtin_resources(&self) -> &[HirResource] {
        &self.resources[self.program_resource_count.min(self.resources.len())..]
    }
}

pub fn iface_impl_effective_visibility(
    iface_is_pub: bool,
    target_ty: &HirTy,
    iface_args: &[HirTy],
    defs: &DefTable,
) -> Visibility {
    let all_pub = iface_is_pub
        && target_ty.is_public(defs)
        && iface_args.iter().all(|a| a.is_public(defs));
    Visibility::from_bool(all_pub)
}
