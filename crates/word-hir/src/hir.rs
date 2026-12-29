use word_ast::ast::{BinOp, Ownership, Span, UnOp};

pub use crate::build::build_hir;
use crate::const_eval::ConstTable;
use crate::ids::{CrateId, DefId, DefKind, DefTable, LocalId, Visibility};
use crate::summary::SummaryStore;
use crate::ty::HirTy;

pub type Subject = word_ast::Subject<LocalId, DefId>;
pub type RefinementOrigin = word_ast::RefinementOrigin<Subject>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TryPlan {
    pub source_enum: DefId,
    pub return_enum: DefId,
    pub family_def: DefId,
    pub success_variant: String,
    pub residual_variant: String,
    pub payload_ty: HirTy,
    pub residual_ty: Option<HirTy>,
    pub mode: Ownership,
    pub return_owner: DefId,
    pub origin: Span,
}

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
    FloatByte,
    Old,
    Other,
    SqrtF64,
    BitCount,
}

#[derive(Debug, Clone)]
pub enum HirCallTarget {
    Direct(DefId, Vec<HirTy>),
    Static(LocalId),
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

impl HirExpr {
    pub(crate) fn place_base(&self) -> &Self {
        let mut base = self;
        while let HirExprKind::FieldAccess(inner, _)
        | HirExprKind::ElemLoad {
            container: inner, ..
        } = &base.kind
        {
            base = inner;
        }
        base
    }

    pub(crate) fn binding_ownership(
        &self,
        written: Ownership,
        lookup: impl FnOnce(DefId) -> Option<Ownership>,
    ) -> Ownership {
        if written != Ownership::Copy {
            return written;
        }
        match &self.kind {
            HirExprKind::Call {
                target: HirCallTarget::Direct(id, _),
                ..
            }
            | HirExprKind::MethodCall {
                target: HirCallTarget::Direct(id, _),
                ..
            } => lookup(*id)
                .filter(|mode| matches!(mode, Ownership::View | Ownership::Inout))
                .unwrap_or(written),
            _ => written,
        }
    }
}

#[derive(Debug, Clone)]
pub enum HirClosureBody {
    Expr(Box<HirExpr>),
    Block(Vec<HirStmt>),
}

#[derive(Debug, Clone)]
pub enum HirExprKind {
    Quantifier {
        forall: bool,
        binder: String,
        local: LocalId,
        lower: Box<HirExpr>,
        upper: Box<HirExpr>,
        inclusive: bool,
        body: Box<HirExpr>,
    },
    Int(i64),
    SpecInt(word_ast::BoundLit),
    RefSubject(Subject),
    Float(u64),
    Bool(bool),
    Str(String),
    Unit,
    Closure {
        plan: Box<crate::ClosurePlan>,
        body: HirClosureBody,
    },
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
    pub inout: bool,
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
    GhostLet {
        update: bool,
        name: String,
        local: LocalId,
        ty: HirTy,
        value: HirExpr,
    },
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
    PlaceAssign {
        target: HirExpr,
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
        fields: Vec<String>,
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
        test_prefix: Vec<HirStmt>,
        cond: HirExpr,
        invariants: Vec<HirExpr>,
        decreases: Option<HirExpr>,
        body: Vec<HirStmt>,
    },
    Break,
    Continue,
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
    pub view_fields: Vec<String>,
    pub def: DefId,
    pub name: String,
    pub crate_name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<(String, HirTy)>,
    pub drop: Option<DefId>,
    pub models: Vec<HirModel>,
    pub invariants: Vec<HirExpr>,
    pub defaults: Vec<Option<HirExpr>>,
    pub field_ranges: Vec<Option<HirExpr>>,
    pub locals: Vec<HirLocal>,
}

#[derive(Debug, Clone)]
pub struct HirModel {
    pub is_ghost: bool,
    pub is_key: bool,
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
    pub def: DefId,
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

impl HirEnum {
    pub(crate) fn payload_ty(&self, args: &[HirTy], variant: &str) -> Option<HirTy> {
        let payload = self
            .variants
            .iter()
            .find(|v| v.name == variant)?
            .payload
            .as_ref()?;
        Some(crate::typeck::substitute(
            payload,
            &crate::typeck::zip_subst(&self.type_params, args),
        ))
    }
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
    pub requires: Vec<HirExpr>,
    pub ensures: Vec<HirExpr>,
    pub locals: Vec<HirLocal>,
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
    pub is_lemma: bool,
    pub is_ghost: bool,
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

impl HirFn {
    pub fn is_proof(&self) -> bool {
        self.is_lemma || self.is_ghost
    }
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
    pub refinements: crate::RefinementIndex,
    pub defs: DefTable,
    pub consts: ConstTable,
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub resources: Vec<HirResource>,
    pub externs: Vec<HirExternFn>,
    pub fns: Vec<HirFn>,
    pub drops: Vec<HirDrop>,
    pub ifaces: Vec<HirIface>,
    pub summaries: std::sync::Arc<SummaryStore>,
    pub errors: Vec<HirError>,
    pub program_enum_count: usize,
    pub program_resource_count: usize,
}

fn by_def<T>(items: &[T], id: DefId, def: impl Fn(&T) -> DefId) -> Option<&T> {
    let index = items.binary_search_by_key(&id, def).ok()?;
    items.get(index)
}

impl HirProgram {
    pub fn retain_declarations(&mut self, program: &word_ast::Program) {
        fn retain<'a, T>(
            items: &mut Vec<T>,
            user_count: usize,
            mut names: impl Iterator<Item = &'a str>,
            name: impl Fn(&T) -> &str,
        ) {
            let mut next = names.next();
            let mut index = 0;
            items.retain(|item| {
                let builtin = index >= user_count;
                index += 1;
                if builtin {
                    true
                } else if next == Some(name(item)) {
                    next = names.next();
                    true
                } else {
                    false
                }
            });
            debug_assert!(next.is_none());
        }
        retain(
            &mut self.fns,
            usize::MAX,
            program.functions.iter().map(|f| f.name.as_str()),
            |f| &f.name,
        );
        retain(
            &mut self.drops,
            usize::MAX,
            program.drops.iter().map(|d| d.type_name.as_str()),
            |d| &d.type_name,
        );
        retain(
            &mut self.externs,
            usize::MAX,
            program.extern_fns.iter().map(|f| f.name.as_str()),
            |f| &f.name,
        );
        retain(
            &mut self.structs,
            usize::MAX,
            program.structs.iter().map(|s| s.name.as_str()),
            |s| &s.name,
        );
        retain(
            &mut self.ifaces,
            usize::MAX,
            program.ifaces.iter().map(|i| i.name.as_str()),
            |i| &i.name,
        );
        retain(
            &mut self.enums,
            self.program_enum_count,
            program.enums.iter().map(|e| e.name.as_str()),
            |e| &e.name,
        );
        retain(
            &mut self.resources,
            self.program_resource_count,
            program.resources.iter().map(|r| r.name.as_str()),
            |r| &r.name,
        );
        self.program_enum_count = program.enums.len();
        self.program_resource_count = program.resources.len();
    }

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
    let all_pub =
        iface_is_pub && target_ty.is_public(defs) && iface_args.iter().all(|a| a.is_public(defs));
    Visibility::from_bool(all_pub)
}
