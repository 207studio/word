use word_ast::ast::{BinOp, Expr, ExprKind, Ownership, Program, Span, Stmt, StmtKind, UnOp};

use crate::const_eval::{eval_program_consts, ConstTable};
use crate::ids::{CrateId, DefId, DefKind, DefTable, Visibility};
use crate::summary::SummaryStore;
use crate::ty::HirTy;

#[derive(Debug, Clone)]
pub struct HirError {
    pub code: &'static str,
    pub owner_crate: String,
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
    MemAlloc,
    MemFree,
    MemPut,
    MemTake,
    MemCopy,
    MemSlice,
    Other,
}

impl IntrinsicKind {
    pub fn from_name(name: &str) -> Self {
        match name {
            "slice.get" => Self::SliceGet,
            "slice.set" | "slice.store_u8" => Self::SliceSet,
            "slice.sub" | "slice.subslice" => Self::SliceSub,
            "slice.from_array" => Self::SliceFromArray,
            "slice.from_buf" => Self::SliceFromBuf,
            "slice.from_str" => Self::SliceFromStr,
            "slice.len" | "str.len" => Self::SliceLen,
            "mem.alloc" => Self::MemAlloc,
            "mem.free" => Self::MemFree,
            "mem.put" => Self::MemPut,
            "mem.take" => Self::MemTake,
            "mem.copy" => Self::MemCopy,
            "mem.slice" => Self::MemSlice,
            _ => Self::Other,
        }
    }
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
    Var(String),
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
    ArrayLit(Vec<HirExpr>),
    ArrayRepeat(Box<HirExpr>, usize),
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
    Opaque,
}

#[derive(Debug, Clone)]
pub struct HirStmt {
    pub kind: HirStmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum HirStmtKind {
    Let {
        name: String,
        ownership: Ownership,
        ty: HirTy,
        value: HirExpr,
    },
    Assign {
        name: String,
        value: HirExpr,
    },
    FieldAssign {
        target: String,
        fields: Vec<String>,
        value: HirExpr,
    },
    ElemStore {
        container: String,
        index: HirExpr,
        value: HirExpr,
    },
    If {
        cond: HirExpr,
        then_body: Vec<HirStmt>,
        else_body: Vec<HirStmt>,
    },
    While {
        cond: HirExpr,
        body: Vec<HirStmt>,
    },
    Return(HirExpr),
    Expr(HirExpr),
    Break,
    Other,
}

#[derive(Debug, Clone)]
pub struct HirFn {
    pub def_id: DefId,
    pub owner_crate: CrateId,
    pub name: String,
    pub vis: Visibility,
    pub params: Vec<(String, Ownership, HirTy)>,
    pub ret_ty: HirTy,
    pub ret_ownership: Ownership,
    pub body: Vec<HirStmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct HirProgram {
    pub defs: DefTable,
    pub consts: ConstTable,
    pub fns: Vec<HirFn>,
    pub summaries: SummaryStore,
    pub errors: Vec<HirError>,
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

pub fn build_hir(program: &Program) -> HirProgram {
    let defs = DefTable::from_program(program);
    let consts = eval_program_consts(program);
    let mut errors = Vec::new();
    let mut fns = Vec::with_capacity(program.functions.len());

    for f in &program.functions {
        let def_id = defs
            .lookup(DefKind::Fn, &f.crate_name, &f.name)
            .unwrap_or(DefId(0));
        let owner_crate = defs.get(def_id).owner_crate;
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let pty = HirTy::from_ast(&p.ty, &f.crate_name, &defs, &consts)
                .unwrap_or_else(|msg| {
                    errors.push(HirError {
                        code: "E_HIR_TYPE",
                        owner_crate: f.crate_name.clone(),
                        span: p.span,
                        message: msg,
                    });
                    HirTy::Unknown(p.ty.display())
                });
            params.push((p.name.clone(), p.ownership, pty));
        }
        let ret_ty = HirTy::from_ast(&f.ret_ty, &f.crate_name, &defs, &consts)
            .unwrap_or_else(|msg| {
                errors.push(HirError {
                    code: "E_HIR_TYPE",
                    owner_crate: f.crate_name.clone(),
                    span: f.span,
                    message: msg,
                });
                HirTy::Unknown(f.ret_ty.display())
            });
        let body = lower_stmts(&f.body, &f.crate_name, &defs, &consts);
        fns.push(HirFn {
            def_id,
            owner_crate,
            name: f.name.clone(),
            vis: Visibility::from_bool(f.is_pub),
            params,
            ret_ty,
            ret_ownership: f.ret_ownership,
            body,
            span: f.span,
        });
    }

    let summaries = SummaryStore::compute(program, &defs, &consts);
    HirProgram {
        defs,
        consts,
        fns,
        summaries,
        errors,
    }
}

fn lower_stmts(stmts: &[Stmt], crate_name: &str, defs: &DefTable, consts: &ConstTable) -> Vec<HirStmt> {
    stmts
        .iter()
        .map(|s| lower_stmt(s, crate_name, defs, consts))
        .collect()
}

fn lower_stmt(s: &Stmt, crate_name: &str, defs: &DefTable, consts: &ConstTable) -> HirStmt {
    let kind = match &s.kind {
        StmtKind::Let {
            name,
            ownership,
            ty,
            value,
            ..
        } => HirStmtKind::Let {
            name: name.clone(),
            ownership: *ownership,
            ty: HirTy::from_ast(ty, crate_name, defs, consts).unwrap_or(HirTy::Unknown("_".to_string())),
            value: lower_expr(value, crate_name, defs, consts),
        },
        StmtKind::Assign { name, value } => HirStmtKind::Assign {
            name: name.clone(),
            value: lower_expr(value, crate_name, defs, consts),
        },
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } => HirStmtKind::FieldAssign {
            target: target.clone(),
            fields: fields.clone(),
            value: lower_expr(value, crate_name, defs, consts),
        },
        StmtKind::IndexAssign {
            array,
            index,
            value,
        } => HirStmtKind::ElemStore {
            container: array.clone(),
            index: lower_expr(index, crate_name, defs, consts),
            value: lower_expr(value, crate_name, defs, consts),
        },
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => HirStmtKind::If {
            cond: lower_expr(cond, crate_name, defs, consts),
            then_body: lower_stmts(then_body, crate_name, defs, consts),
            else_body: lower_stmts(else_body, crate_name, defs, consts),
        },
        StmtKind::While { cond, body, .. } => HirStmtKind::While {
            cond: lower_expr(cond, crate_name, defs, consts),
            body: lower_stmts(body, crate_name, defs, consts),
        },
        StmtKind::Return(e) => HirStmtKind::Return(lower_expr(e, crate_name, defs, consts)),
        StmtKind::Expr(e) => {
            if let ExprKind::Call { callee, args, .. } = &e.kind {
                if matches!(callee.as_str(), "slice.set" | "slice.store_u8") && args.len() == 3 {
                    if let ExprKind::Var(container) = &args[0].kind {
                        return HirStmt {
                            kind: HirStmtKind::ElemStore {
                                container: container.clone(),
                                index: lower_expr(&args[1], crate_name, defs, consts),
                                value: lower_expr(&args[2], crate_name, defs, consts),
                            },
                            span: s.span,
                        };
                    }
                }
            }
            HirStmtKind::Expr(lower_expr(e, crate_name, defs, consts))
        }
        StmtKind::Break => HirStmtKind::Break,
        _ => HirStmtKind::Other,
    };
    HirStmt { kind, span: s.span }
}

fn lower_expr(e: &Expr, crate_name: &str, defs: &DefTable, consts: &ConstTable) -> HirExpr {
    let (kind, ty) = match &e.kind {
        ExprKind::Int(n) => (HirExprKind::Int(*n), HirTy::I64),
        ExprKind::Float(b) => (HirExprKind::Float(*b), HirTy::F64),
        ExprKind::Bool(b) => (HirExprKind::Bool(*b), HirTy::Bool),
        ExprKind::Str(s) => (HirExprKind::Str(s.clone()), HirTy::Slice(Box::new(HirTy::U8))),
        ExprKind::Unit => (HirExprKind::Unit, HirTy::Unit),
        ExprKind::Var(v) => (HirExprKind::Var(v.clone()), HirTy::Unknown(v.clone())),
        ExprKind::UnOp(op, x) => (
            HirExprKind::UnOp(*op, Box::new(lower_expr(x, crate_name, defs, consts))),
            HirTy::Unknown("unop".to_string()),
        ),
        ExprKind::BinOp(op, l, r) => (
            HirExprKind::BinOp(
                *op,
                Box::new(lower_expr(l, crate_name, defs, consts)),
                Box::new(lower_expr(r, crate_name, defs, consts)),
            ),
            HirTy::Unknown("binop".to_string()),
        ),
        ExprKind::Cast(x, to) => {
            let hty = HirTy::from_ast(to, crate_name, defs, consts).unwrap_or(HirTy::Unknown(to.display()));
            (
                HirExprKind::Cast(Box::new(lower_expr(x, crate_name, defs, consts)), hty.clone()),
                hty,
            )
        }
        ExprKind::FieldAccess(b, f) => (
            HirExprKind::FieldAccess(Box::new(lower_expr(b, crate_name, defs, consts)), f.clone()),
            HirTy::Unknown(f.clone()),
        ),
        ExprKind::Index(c, i) => (
            HirExprKind::ElemLoad {
                container: Box::new(lower_expr(c, crate_name, defs, consts)),
                index: Box::new(lower_expr(i, crate_name, defs, consts)),
            },
            HirTy::Unknown("elem".to_string()),
        ),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            if callee == "slice.get" && args.len() == 2 {
                return HirExpr {
                    kind: HirExprKind::ElemLoad {
                        container: Box::new(lower_expr(&args[0], crate_name, defs, consts)),
                        index: Box::new(lower_expr(&args[1], crate_name, defs, consts)),
                    },
                    ty: HirTy::Unknown("elem".to_string()),
                    span: e.span,
                };
            }
            let hargs: Vec<HirExpr> = args.iter().map(|a| lower_expr(a, crate_name, defs, consts)).collect();
            let htargs: Vec<HirTy> = type_args
                .iter()
                .map(|t| HirTy::from_ast(t, crate_name, defs, consts).unwrap_or(HirTy::Unknown(t.display())))
                .collect();
            let target = if let Some(rest) = callee.strip_prefix("__iface::") {
                if let Some((iname, mname)) = rest.rsplit_once("::") {
                    if let Some(id) = defs.lookup(DefKind::Iface, crate_name, iname) {
                        HirCallTarget::Iface {
                            iface: id,
                            method_name: mname.to_string(),
                            type_args: htargs,
                        }
                    } else {
                        HirCallTarget::Unresolved(callee.clone(), htargs)
                    }
                } else {
                    HirCallTarget::Unresolved(callee.clone(), htargs)
                }
            } else if callee.contains('.') {
                HirCallTarget::Intrinsic(IntrinsicKind::from_name(callee), callee.clone(), htargs)
            } else if let Some(id) = defs.lookup_fn(crate_name, callee) {
                HirCallTarget::Direct(id, htargs)
            } else {
                HirCallTarget::Unresolved(callee.clone(), htargs)
            };
            (HirExprKind::Call { target, args: hargs }, HirTy::Unknown(callee.clone()))
        }
        ExprKind::ArrayLit(xs) => (
            HirExprKind::ArrayLit(xs.iter().map(|x| lower_expr(x, crate_name, defs, consts)).collect()),
            HirTy::Unknown("arr".to_string()),
        ),
        ExprKind::ArrayRepeat(x, n) => (
            HirExprKind::ArrayRepeat(Box::new(lower_expr(x, crate_name, defs, consts)), *n),
            HirTy::Unknown("arr".to_string()),
        ),
        ExprKind::ArrayRepeatConst(x, c) => {
            let n = consts.get_usize(crate_name, c).unwrap_or(0);
            (
                HirExprKind::ArrayRepeat(Box::new(lower_expr(x, crate_name, defs, consts)), n),
                HirTy::Unknown("arr".to_string()),
            )
        }
        ExprKind::StructLit { name, fields, .. } => {
            let def = defs.lookup(DefKind::Struct, crate_name, name);
            let hfields = fields
                .iter()
                .map(|(k, v)| (k.clone(), lower_expr(v, crate_name, defs, consts)))
                .collect();
            (
                HirExprKind::StructLit {
                    def,
                    name: name.clone(),
                    fields: hfields,
                },
                def.map_or_else(|| HirTy::Unknown(name.clone()), |id| HirTy::Struct(id, Vec::new())),
            )
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            ..
        } => {
            let def = defs.lookup(DefKind::Enum, crate_name, enum_name);
            (
                HirExprKind::EnumVariant {
                    def,
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    payload: payload.as_ref().map(|p| Box::new(lower_expr(p, crate_name, defs, consts))),
                },
                def.map_or_else(|| HirTy::Unknown(enum_name.clone()), |id| HirTy::Enum(id, Vec::new())),
            )
        }
        ExprKind::NewResource { name, state } => {
            let def = defs.lookup(DefKind::Resource, crate_name, name);
            (
                HirExprKind::NewResource {
                    def,
                    name: name.clone(),
                    state: state.clone(),
                },
                def.map_or_else(
                    || HirTy::Unknown(name.clone()),
                    |id| HirTy::Resource {
                        def: id,
                        state: state.clone(),
                    },
                ),
            )
        }
        _ => (HirExprKind::Opaque, HirTy::Unknown("opaque".to_string())),
    };
    HirExpr {
        kind,
        ty,
        span: e.span,
    }
}
