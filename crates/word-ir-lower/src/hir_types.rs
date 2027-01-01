use crate::nodes::{Expr, ExprKind, Nodes, Stmt, StmtKind};
use std::borrow::Cow;
use std::collections::BTreeMap;

use word_ast::ast::{ExternFnDecl, FnDecl, Ownership, Program, StructDecl, Type};
use word_hir::{
    DefId, DefKind, HirCallTarget, HirError, HirMatchArm, HirNodeIndex, HirProgram, HirStmtKind,
    HirTy, HirVarRef,
};

use word_ir::ir::{IrType, ValueId};
use word_ir::layout::ir_type_of;

use crate::lower::FnLowerCtx;

pub(crate) struct BodyTypes<'p> {
    hir: &'p HirProgram,
    program: &'p Program,
    callees: &'p Callees<'p>,
    pub(crate) owner: DefId,
    pub(crate) body: Vec<Stmt<'p>>,
    defaults: std::rc::Rc<Defaults<'p>>,
}

#[derive(Default)]
struct Defaults<'p> {
    values: BTreeMap<String, Vec<Option<Expr<'p>>>>,
}

pub(crate) struct HirBodies<'p> {
    pub(crate) functions: Vec<BodyTypes<'p>>,
    pub(crate) drops: Vec<BodyTypes<'p>>,
    pub(crate) glue: BodyTypes<'p>,
}

#[derive(Default)]
pub(crate) struct Callees<'p> {
    functions: BTreeMap<DefId, Cow<'p, FnDecl>>,
    externs: BTreeMap<DefId, &'p ExternFnDecl>,
}

fn mirror_error(e: HirError) -> String {
    format!(
        "lower: {}: {} ('{}' at {}:{})",
        e.code, e.message, e.function, e.span.line, e.span.col
    )
}

fn check_count(what: &str, program: usize, hir: usize) -> Result<(), String> {
    if program == hir {
        return Ok(());
    }
    Err(format!(
        "lower: E_HIR_MIRROR: the HIR has {} {}, the program has {}",
        hir, what, program
    ))
}

fn has_unknown(ty: &HirTy) -> bool {
    match ty {
        HirTy::Unknown(_) => true,
        HirTy::Array(e, _) | HirTy::Slice(e) => has_unknown(e),
        HirTy::Struct(_, args) | HirTy::Enum(_, args) => args.iter().any(has_unknown),
        _ => false,
    }
}

impl<'p> HirBodies<'p> {
    pub(crate) fn new(
        hir: &'p HirProgram,
        program: &'p Program,
        callees: &'p Callees<'p>,
    ) -> Result<Self, String> {
        if let Some(error) = hir.errors.iter().find(|e| e.code.starts_with("E_PROOF")) {
            return Err(mirror_error(error.clone()));
        }
        check_count("functions", program.functions.len(), hir.fns.len())?;
        check_count("drops", program.drops.len(), hir.drops.len())?;
        check_count(
            "extern functions",
            program.extern_fns.len(),
            hir.externs.len(),
        )?;
        check_count("structs", program.structs.len(), hir.structs.len())?;
        for (decl, e) in program.extern_fns.iter().zip(&hir.externs) {
            if decl.name != e.name
                || decl.crate_name != e.crate_name
                || decl.params.len() != e.params.len()
            {
                return Err(format!(
                    "lower: E_HIR_MIRROR: HIR does not mirror extern function '{}'",
                    decl.name
                ));
            }
        }
        let mut defaults = Defaults::default();
        for (decl, s) in program.structs.iter().zip(&hir.structs) {
            let mut index = HirNodeIndex::empty();
            index.include_defaults(decl, s).map_err(mirror_error)?;
            let nodes = Nodes::new(s.def, index.expressions(), index.statements());
            defaults
                .values
                .insert(decl.name.clone(), nodes.defaults(s)?);
        }
        let defaults = std::rc::Rc::new(defaults);
        let body = |owner, body| BodyTypes {
            hir,
            program,
            callees,
            owner,
            body,
            defaults: defaults.clone(),
        };
        let functions = program
            .functions
            .iter()
            .zip(&hir.fns)
            .map(|(decl, f)| {
                let index = HirNodeIndex::for_fn(decl, f).map_err(mirror_error)?;
                let nodes = Nodes::new(f.def_id, index.expressions(), index.statements());
                Ok(body(f.def_id, nodes.function(f)?))
            })
            .collect::<Result<_, String>>()?;
        let drops = program
            .drops
            .iter()
            .zip(&hir.drops)
            .map(|(decl, d)| {
                let index = HirNodeIndex::for_drop(decl, d).map_err(mirror_error)?;
                let nodes = Nodes::new(d.def, index.expressions(), index.statements());
                Ok(body(d.def, nodes.body(&d.body)?))
            })
            .collect::<Result<_, String>>()?;
        Ok(Self {
            functions,
            drops,
            glue: body(DefId(u32::MAX), Vec::new()),
        })
    }
}

impl<'p> BodyTypes<'p> {
    pub(crate) fn known(&self, ty: &HirTy) -> Option<Type> {
        (!has_unknown(ty)).then(|| ty.to_ast(&self.hir.defs))
    }

    pub(crate) fn ty(&self, e: &Expr) -> Option<Type> {
        self.known(&e.hir.ty)
    }

    pub(crate) fn target<'a>(&self, call: &Expr<'a>) -> Option<&'a HirCallTarget> {
        match &call.hir.kind {
            word_hir::HirExprKind::Call { target, .. } => Some(target),
            _ => None,
        }
    }

    pub(crate) fn proof_call(&self, expr: &Expr) -> bool {
        let ExprKind::Call { callee, .. } = &expr.kind else {
            return false;
        };
        match self.target(expr) {
            Some(HirCallTarget::Direct(id, _)) => self.function(*id).is_some_and(|f| {
                f.is_proof()
                    && (f.name == *callee
                        || word_hir::canonical_key(&f.crate_name, &f.name) == *callee)
            }),
            Some(HirCallTarget::Intrinsic(word_hir::IntrinsicKind::Other, name, _)) => {
                name == "assert" && name == callee
            }
            _ => false,
        }
    }

    pub(crate) fn proof_stmt(&self, stmt: &Stmt) -> bool {
        match &stmt.kind {
            StmtKind::GhostLet { .. } => true,
            StmtKind::Expr(e) => self.proof_call(e),
            _ => false,
        }
    }

    pub(crate) fn local_ty(&self, s: &Stmt) -> Option<Type> {
        match &s.hir.kind {
            HirStmtKind::Let { ty, .. } | HirStmtKind::LetMatch { ty, .. } => self.known(ty),
            _ => None,
        }
    }

    pub(crate) fn arms<'a>(&self, s: &Stmt<'a>) -> Result<&'a [HirMatchArm], String> {
        match &s.hir.kind {
            HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } => Ok(arms),
            _ => Err("lower: E_HIR_MIRROR: a `match` has no HIR arms".to_string()),
        }
    }

    pub(crate) fn binding(&self, arm: &HirMatchArm) -> Option<(String, Type)> {
        let (name, _, ty) = arm.binding.as_ref()?;
        Some((name.clone(), self.known(ty)?))
    }

    pub(crate) fn defaults(&self, name: &str) -> Option<&[Option<Expr<'p>>]> {
        self.defaults.values.get(name).map(Vec::as_slice)
    }

    pub(crate) fn struct_decl(&self, name: &str) -> Option<&'p StructDecl> {
        self.program.structs.iter().rfind(|s| s.name == name)
    }
}

impl FnLowerCtx<'_> {
    pub(crate) fn ty_of(&self, expr: &Expr) -> Option<Type> {
        self.types.ty(expr)
    }

    pub(crate) fn check_hir_agreement(
        &self,
        name: &str,
        value: ValueId,
        local: &Type,
    ) -> Result<(), String> {
        let found = match self.val_type(value) {
            IrType::U8 if *local == Type::I64 => IrType::I64,
            IrType::Ptr => IrType::I64,
            other => other,
        };
        if !self.cur_terminated && found != ir_type_of(local) {
            return Err(format!(
                "lower: internal: HIR/IR type disagreement for 'let {}': the value is {:?}, the HIR says `{}`",
                name,
                found,
                local.display()
            ));
        }
        Ok(())
    }
}

fn extern_signature(e: &ExternFnDecl) -> FnDecl {
    FnDecl {
        is_pub: e.is_pub,
        crate_name: e.crate_name.clone(),
        name: e.name.clone(),
        params: e.params.clone(),
        ret_ty: e.ret_ty.clone(),
        ret_ownership: Ownership::Copy,
        ret_refinement: None,
        effects: e.effects.clone(),
        requires: e.requires.clone(),
        ensures: e.ensures.clone(),
        decreases: None,
        body: Vec::new(),
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_lemma: false,
        is_ghost: false,
        is_extern_c: true,
        span: e.span,
    }
}

impl<'p> Callees<'p> {
    pub(crate) fn new(hir: &HirProgram, program: &'p Program) -> Self {
        let mut out = Self::default();
        for (decl, f) in program.functions.iter().zip(&hir.fns) {
            out.functions.insert(f.def_id, Cow::Borrowed(decl));
        }
        for (decl, e) in program.extern_fns.iter().zip(&hir.externs) {
            out.functions
                .insert(e.def, Cow::Owned(extern_signature(decl)));
            out.externs.insert(e.def, decl);
        }
        out
    }
}

impl<'p> BodyTypes<'p> {
    pub(crate) fn callee(&self, call: &Expr) -> Option<&'p FnDecl> {
        let ExprKind::Call { callee, .. } = &call.kind else {
            return None;
        };
        let HirCallTarget::Direct(id, _) = self.target(call)? else {
            return None;
        };
        self.function(*id).filter(|f| f.name == *callee)
    }

    pub(crate) fn extern_callee(&self, call: &Expr) -> Option<&'p ExternFnDecl> {
        let HirCallTarget::Direct(id, _) = self.target(call)? else {
            return None;
        };
        if self.hir.defs.get(*id).kind != DefKind::ExternFn {
            return None;
        }
        self.callees.externs.get(id).copied()
    }

    pub(crate) fn thread_target(&self, arg: &Expr, name: &str) -> Option<(DefId, &'p FnDecl)> {
        let id = match &arg.hir.kind {
            word_hir::HirExprKind::Var {
                res: HirVarRef::Const(id),
                ..
            } if self.callees.functions.contains_key(id) => *id,
            _ => self.hir.defs.lookup_fn("", name)?,
        };
        let decl = self.function(id)?;
        (decl.name == name).then_some((id, decl))
    }

    pub(crate) fn function(&self, id: DefId) -> Option<&'p FnDecl> {
        self.callees.functions.get(&id).map(Cow::as_ref)
    }
}
