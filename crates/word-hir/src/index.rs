use std::collections::HashMap;

use word_ast::ast::{
    DropDecl, Expr, ExprKind, FnDecl, MatchArm, Span, Stmt, StmtKind, StructDecl,
};

use crate::hir::{
    HirDrop, HirError, HirExpr, HirExprKind, HirFn, HirMatchArm, HirStmt, HirStmtKind, HirStruct,
};
use crate::ty::HirTy;

pub struct HirNodeIndex<'a> {
    exprs: HashMap<usize, &'a HirExpr>,
    stmts: HashMap<usize, &'a HirStmt>,
}

enum Pair<'a> {
    Expr(&'a Expr, &'a HirExpr),
    Stmt(&'a Stmt, &'a HirStmt),
}

struct Mirror<'a> {
    index: HirNodeIndex<'a>,
    pending: Vec<Pair<'a>>,
}

impl<'a> Mirror<'a> {
    fn new() -> Self {
        Self {
            index: HirNodeIndex::empty(),
            pending: Vec::new(),
        }
    }

    fn expr(&mut self, ast: &'a Expr, hir: &'a HirExpr) -> Option<()> {
        self.pending.push(Pair::Expr(ast, hir));
        Some(())
    }

    fn exprs<'e: 'a>(
        &mut self,
        ast: impl ExactSizeIterator<Item = &'a Expr>,
        hir: impl ExactSizeIterator<Item = &'e HirExpr>,
    ) -> Option<()> {
        (ast.len() == hir.len()).then_some(())?;
        self.pending
            .extend(ast.zip(hir).map(|(a, h)| Pair::Expr(a, h)));
        Some(())
    }

    fn optional(&mut self, ast: Option<&'a Expr>, hir: Option<&'a HirExpr>) -> Option<()> {
        match (ast, hir) {
            (Some(a), Some(h)) => self.expr(a, h),
            (None, None) => Some(()),
            _ => None,
        }
    }

    fn block(&mut self, ast: &'a [Stmt], hir: &'a [HirStmt]) -> Option<()> {
        (ast.len() == hir.len()).then_some(())?;
        self.pending
            .extend(ast.iter().zip(hir).map(|(a, h)| Pair::Stmt(a, h)));
        Some(())
    }

    fn arms(&mut self, ast: &'a [MatchArm], hir: &'a [HirMatchArm]) -> Option<()> {
        (ast.len() == hir.len()).then_some(())?;
        for (a, h) in ast.iter().zip(hir) {
            (a.binding.as_ref() == h.binding.as_ref().map(|b| &b.0)).then_some(())?;
            self.optional(a.pattern.as_ref(), h.pattern.as_ref())?;
            self.block(&a.body, &h.body)?;
        }
        Some(())
    }

    fn run(mut self) -> Result<HirNodeIndex<'a>, Span> {
        while let Some(pair) = self.pending.pop() {
            match pair {
                Pair::Expr(a, h) => {
                    (a.span == h.span).then_some(()).ok_or(a.span)?;
                    self.expr_pair(a, h).ok_or(a.span)?;
                    self.index
                        .exprs
                        .insert(std::ptr::from_ref(a) as usize, h);
                }
                Pair::Stmt(a, h) => {
                    (a.span == h.span).then_some(()).ok_or(a.span)?;
                    self.stmt_pair(a, h).ok_or(a.span)?;
                    self.index
                        .stmts
                        .insert(std::ptr::from_ref(a) as usize, h);
                }
            }
        }
        Ok(self.index)
    }

    fn expr_pair(&mut self, a: &'a Expr, h: &'a HirExpr) -> Option<()> {
        use ExprKind as A;
        use HirExprKind as H;
        let same = |ok: bool| ok.then_some(());
        match (&a.kind, &h.kind) {
            (A::Int(x), H::Int(y)) => same(x == y),
            (A::Float(x), H::Float(y)) => same(x == y),
            (A::Bool(x), H::Bool(y)) => same(x == y),
            (A::Str(x), H::Str(y)) => same(x == y),
            (A::Unit, H::Unit) => Some(()),
            (A::Var(x), H::Var { name, .. }) => same(x == name),
            (A::UnOp(x, v), H::UnOp(y, w)) => {
                same(x == y)?;
                self.expr(v, w)
            }
            (A::BinOp(x, l, r), H::BinOp(y, hl, hr)) => {
                same(x == y)?;
                self.expr(l, hl)?;
                self.expr(r, hr)
            }
            (A::Cast(v, _), H::Cast(w, _)) | (A::Try(v), H::Try(w)) => self.expr(v, w),
            (A::FieldAccess(v, x), H::FieldAccess(w, y)) => {
                same(x == y)?;
                self.expr(v, w)
            }
            (A::Index(b, i), H::ElemLoad { container, index }) => {
                self.expr(b, container)?;
                self.expr(i, index)
            }
            _ => self.compound_pair(a, h),
        }
    }

    fn compound_pair(&mut self, a: &'a Expr, h: &'a HirExpr) -> Option<()> {
        use ExprKind as A;
        use HirExprKind as H;
        let same = |ok: bool| ok.then_some(());
        match (&a.kind, &h.kind) {
            (A::Call { args, .. }, H::Call { args: hargs, .. }) => {
                self.exprs(args.iter(), hargs.iter())
            }
            (
                A::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                },
                H::MethodCall {
                    receiver: hr,
                    method: hm,
                    args: hargs,
                    ..
                },
            ) => {
                same(method == hm)?;
                self.expr(receiver, hr)?;
                self.exprs(args.iter(), hargs.iter())
            }
            (A::ArrayLit(x), H::ArrayLit(y)) => self.exprs(x.iter(), y.iter()),
            (A::ArrayRepeat(v, n), H::ArrayRepeat(w, m)) => {
                same(n == m)?;
                self.expr(v, w)
            }
            (
                A::ArrayRepeatConst(v, n),
                H::ArrayRepeatConst {
                    value, const_name, ..
                },
            ) => {
                same(n == const_name)?;
                self.expr(v, value)
            }
            (
                A::StructLit { name, fields, .. },
                H::StructLit {
                    name: hn,
                    fields: hf,
                    ..
                },
            ) => {
                same(name == hn && fields.iter().map(|f| &f.0).eq(hf.iter().map(|f| &f.0)))?;
                self.exprs(fields.iter().map(|f| &f.1), hf.iter().map(|f| &f.1))
            }
            (
                A::EnumVariant {
                    enum_name,
                    variant,
                    payload,
                    ..
                },
                H::EnumVariant {
                    enum_name: he,
                    variant: hv,
                    payload: hp,
                    ..
                },
            ) => {
                same(enum_name == he && variant == hv)?;
                self.optional(payload.as_deref(), hp.as_deref())
            }
            (
                A::NewResource { name, state },
                H::NewResource {
                    name: hn,
                    state: hs,
                    ..
                },
            ) => same(name == hn && state == hs),
            (
                A::IfExpr {
                    cond,
                    then_body,
                    else_body,
                },
                H::If {
                    cond: hc,
                    then_body: ht,
                    else_body: he,
                },
            ) => {
                self.expr(cond, hc)?;
                self.block(then_body, ht)?;
                self.block(else_body, he)
            }
            (
                A::MatchExpr { scrutinee, arms },
                H::Match {
                    scrutinee: hs,
                    arms: ha,
                },
            ) => {
                self.expr(scrutinee, hs)?;
                self.arms(arms, ha)
            }
            _ => None,
        }
    }

    fn stmt_pair(&mut self, a: &'a Stmt, h: &'a HirStmt) -> Option<()> {
        use HirStmtKind as H;
        use StmtKind as A;
        let same = |ok: bool| ok.then_some(());
        match (&a.kind, &h.kind) {
            (
                A::Let {
                    name,
                    refinement,
                    value,
                    ..
                },
                H::Let {
                    name: hn,
                    refinement: hr,
                    value: hv,
                    ..
                },
            ) => {
                same(name == hn)?;
                self.optional(refinement.as_ref(), hr.as_ref())?;
                self.expr(value, hv)
            }
            (
                A::LetMatch {
                    name,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                },
                H::LetMatch {
                    name: hn,
                    refinement: hr,
                    scrutinee: hs,
                    arms: ha,
                    ..
                },
            ) => {
                same(name == hn)?;
                self.optional(refinement.as_ref(), hr.as_ref())?;
                self.expr(scrutinee, hs)?;
                self.arms(arms, ha)
            }
            (
                A::Assign { name, value },
                H::Assign {
                    name: hn,
                    value: hv,
                    ..
                },
            ) => {
                same(name == hn)?;
                self.expr(value, hv)
            }
            (
                A::FieldAssign {
                    target,
                    fields,
                    value,
                },
                H::FieldAssign {
                    target: ht,
                    fields: hf,
                    value: hv,
                    ..
                },
            ) => {
                same(target == ht && fields == hf)?;
                self.expr(value, hv)
            }
            (
                A::IndexAssign {
                    array,
                    index,
                    value,
                },
                H::ElemStore {
                    container,
                    index: hi,
                    value: hv,
                    ..
                },
            ) => {
                same(array == container)?;
                self.expr(index, hi)?;
                self.expr(value, hv)
            }
            _ => self.control_pair(a, h),
        }
    }

    fn control_pair(&mut self, a: &'a Stmt, h: &'a HirStmt) -> Option<()> {
        use HirStmtKind as H;
        use StmtKind as A;
        let same = |ok: bool| ok.then_some(());
        match (&a.kind, &h.kind) {
            (
                A::If {
                    cond,
                    then_body,
                    else_body,
                },
                H::If {
                    cond: hc,
                    then_body: ht,
                    else_body: he,
                },
            ) => {
                self.expr(cond, hc)?;
                self.block(then_body, ht)?;
                self.block(else_body, he)
            }
            (
                A::Match { scrutinee, arms },
                H::Match {
                    scrutinee: hs,
                    arms: ha,
                },
            ) => {
                self.expr(scrutinee, hs)?;
                self.arms(arms, ha)
            }
            (
                A::While {
                    cond,
                    invariants,
                    decreases,
                    body,
                },
                H::While {
                    cond: hc,
                    invariants: hi,
                    decreases: hd,
                    body: hb,
                },
            ) => {
                self.expr(cond, hc)?;
                self.exprs(invariants.iter(), hi.iter())?;
                self.optional(decreases.as_ref(), hd.as_ref())?;
                self.block(body, hb)
            }
            (A::Break, H::Break) => Some(()),
            (A::Return(x), H::Return(y)) | (A::Expr(x), H::Expr(y)) => self.expr(x, y),
            (
                A::Transition { var, new_state },
                H::Transition {
                    var: hv,
                    new_state: hn,
                    ..
                },
            ) => same(var == hv && new_state == hn),
            (A::Consume { var }, H::Consume { var: hv, .. }) => same(var == hv),
            _ => None,
        }
    }
}

fn mismatch(crate_name: &str, function: &str, span: Span) -> HirError {
    HirError {
        code: "E_HIR_MIRROR",
        owner_crate: crate_name.to_string(),
        function: function.to_string(),
        span,
        message: "HIR does not mirror this declaration".to_string(),
    }
}

impl<'a> HirNodeIndex<'a> {
    pub fn for_fn(decl: &'a FnDecl, hir: &'a HirFn) -> Result<Self, HirError> {
        let fail = |span| mismatch(&decl.crate_name, &decl.name, span);
        let mut walk = Mirror::new();
        let headers = |walk: &mut Mirror<'a>| {
            (decl.name == hir.name && decl.crate_name == hir.crate_name).then_some(())?;
            (decl.params.len() == hir.params.len()).then_some(())?;
            for (a, h) in decl.params.iter().zip(&hir.params) {
                (a.name == h.name).then_some(())?;
                walk.optional(a.refinement.as_ref(), h.refinement.as_ref())?;
            }
            walk.exprs(decl.requires.iter(), hir.requires.iter())?;
            walk.exprs(decl.ensures.iter(), hir.ensures.iter())?;
            walk.optional(decl.decreases.as_ref(), hir.decreases.as_ref())?;
            walk.optional(decl.ret_refinement.as_ref(), hir.ret_refinement.as_ref())?;
            walk.block(&decl.body, &hir.body)
        };
        headers(&mut walk).ok_or_else(|| fail(decl.span))?;
        walk.run().map_err(fail)
    }

    pub fn for_drop(decl: &'a DropDecl, hir: &'a HirDrop) -> Result<Self, HirError> {
        let fail = |span| mismatch(&decl.crate_name, &decl.type_name, span);
        let mut walk = Mirror::new();
        (decl.type_name == hir.type_name && decl.crate_name == hir.crate_name)
            .then_some(())
            .and_then(|()| walk.block(&decl.body, &hir.body))
            .ok_or_else(|| fail(decl.span))?;
        walk.run().map_err(fail)
    }

    pub fn empty() -> Self {
        Self {
            exprs: HashMap::new(),
            stmts: HashMap::new(),
        }
    }

    pub fn include_defaults(
        &mut self,
        decl: &'a StructDecl,
        hir: &'a HirStruct,
    ) -> Result<(), HirError> {
        let fail = |span| mismatch(&decl.crate_name, &decl.name, span);
        let mut walk = Mirror::new();
        (decl.name == hir.name
            && decl.crate_name == hir.crate_name
            && decl.defaults.len() == hir.defaults.len())
        .then_some(())
        .and_then(|()| {
            decl.defaults
                .iter()
                .zip(&hir.defaults)
                .try_for_each(|(a, h)| walk.optional(a.as_ref(), h.as_ref()))
        })
        .ok_or_else(|| fail(decl.span))?;
        let found = walk.run().map_err(fail)?;
        self.exprs.extend(found.exprs);
        self.stmts.extend(found.stmts);
        Ok(())
    }

    pub fn expr(&self, e: &Expr) -> Option<&'a HirExpr> {
        self.exprs.get(&(std::ptr::from_ref(e) as usize)).copied()
    }

    pub fn stmt(&self, s: &Stmt) -> Option<&'a HirStmt> {
        self.stmts.get(&(std::ptr::from_ref(s) as usize)).copied()
    }

    pub fn expr_ty(&self, e: &Expr) -> Option<&'a HirTy> {
        self.expr(e).map(|h| &h.ty)
    }
}
