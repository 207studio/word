use crate::{HirExprId, HirStmtId};

use word_ast::ast::{DropDecl, Expr, ExprKind, FnDecl, MatchArm, Span, Stmt, StmtKind, StructDecl};

use crate::hir::{
    HirDrop, HirError, HirExpr, HirExprKind, HirFn, HirMatchArm, HirStmt, HirStmtKind, HirStruct,
    Subject,
};
use crate::ty::HirTy;

mod try_exit;

pub struct HirNodeIndex<'a> {
    refinements: Vec<(Subject, &'a Expr, &'a HirExpr)>,
    exprs: Vec<(&'a Expr, &'a HirExpr)>,
    stmts: Vec<(&'a Stmt, &'a HirStmt)>,
}

#[derive(Clone, Copy)]
enum Context<'a> {
    Plain,
    Predicate(Subject, &'a HirTy),
    Comparison(Subject, &'a HirTy),
    Bound(Subject, &'a HirTy),
}

enum Pair<'a> {
    Expr(&'a Expr, &'a HirExpr, Context<'a>),
    Stmt(&'a Stmt, &'a HirStmt),
}

struct Mirror<'a> {
    index: HirNodeIndex<'a>,
    locals: &'a [crate::HirLocal],
    pending: Vec<Pair<'a>>,
}

impl<'a> Mirror<'a> {
    fn new(locals: &'a [crate::HirLocal]) -> Self {
        Self {
            locals,
            index: HirNodeIndex::empty(),
            pending: Vec::new(),
        }
    }

    fn expr(&mut self, ast: &'a Expr, hir: &'a HirExpr) -> Option<()> {
        self.pending.push(Pair::Expr(ast, hir, Context::Plain));
        Some(())
    }

    fn exprs<'e: 'a>(
        &mut self,
        ast: impl ExactSizeIterator<Item = &'a Expr>,
        hir: impl ExactSizeIterator<Item = &'e HirExpr>,
    ) -> Option<()> {
        (ast.len() == hir.len()).then_some(())?;
        self.pending
            .extend(ast.zip(hir).map(|(a, h)| Pair::Expr(a, h, Context::Plain)));
        Some(())
    }

    fn optional(&mut self, ast: Option<&'a Expr>, hir: Option<&'a HirExpr>) -> Option<()> {
        match (ast, hir) {
            (Some(a), Some(h)) => self.expr(a, h),
            (None, None) => Some(()),
            _ => None,
        }
    }

    fn refinement(
        &mut self,
        ast: Option<&'a Expr>,
        hir: Option<&'a HirExpr>,
        subject: Subject,
        ty: &'a HirTy,
    ) -> Option<()> {
        if let (Some(a), Some(h)) = (ast, hir) {
            self.index.refinements.push((subject, a, h));
            self.pending
                .push(Pair::Expr(a, h, Context::Predicate(subject, ty)));
            Some(())
        } else {
            self.optional(ast, hir)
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
            (a.inout == h.inout && a.binding.as_ref() == h.binding.as_ref().map(|b| &b.0))
                .then_some(())?;
            self.optional(a.pattern.as_ref(), h.pattern.as_ref())?;
            self.block(&a.body, &h.body)?;
        }
        Some(())
    }

    fn run(mut self) -> Result<HirNodeIndex<'a>, Span> {
        self.pending.reverse();
        while let Some(pair) = self.pending.pop() {
            let start = self.pending.len();
            match pair {
                Pair::Expr(a, h, context) => {
                    (a.span == h.span).then_some(()).ok_or(a.span)?;
                    self.expr_pair(a, h, context).ok_or(a.span)?;
                    self.index.exprs.push((a, h));
                }
                Pair::Stmt(a, h) => {
                    (a.span == h.span).then_some(()).ok_or(a.span)?;
                    self.stmt_pair(a, h).ok_or(a.span)?;
                    self.index.stmts.push((a, h));
                }
            }
            self.pending[start..].reverse();
        }
        Ok(self.index)
    }

    fn expr_pair(&mut self, a: &'a Expr, h: &'a HirExpr, context: Context<'a>) -> Option<()> {
        let bound = match context {
            Context::Bound(subject, ty) => Some((subject, ty)),
            _ => None,
        };
        use ExprKind as A;
        use HirExprKind as H;
        let same = |ok: bool| ok.then_some(());
        match (&a.kind, &h.kind) {
            (A::Closure(c), H::Closure { plan, body }) => {
                use crate::hir::HirClosureBody;
                use word_ast::ClosureBody;
                same(c.origin == plan.origin && plan.signature.inputs.len() == c.params.len())?;
                match (&c.body, body) {
                    (ClosureBody::Expr(a), HirClosureBody::Expr(h)) => {
                        self.pending.push(Pair::Expr(a, h, Context::Plain));
                        Some(())
                    }
                    (ClosureBody::Block(a), HirClosureBody::Block(h)) => self.block(a, h),
                    _ => None,
                }
            }
            (
                A::Quantifier {
                    forall,
                    binder,
                    lower,
                    upper,
                    inclusive,
                    body,
                },
                H::Quantifier {
                    forall: hf,
                    binder: hb,
                    local,
                    lower: hl,
                    upper: hu,
                    inclusive: hi,
                    body: hx,
                },
            ) => {
                let bound = self.locals.get(local.0 as usize)?;
                same(
                    forall == hf
                        && inclusive == hi
                        && binder == hb
                        && &bound.name == binder
                        && bound.ty == HirTy::I64
                        && h.ty == HirTy::Bool,
                )?;
                self.expr(lower, hl)?;
                self.expr(upper, hu)?;
                self.expr(body, hx)
            }
            (A::Int(x), H::Int(y)) => same(x == y),
            (A::SpecInt(x), H::SpecInt(y)) => same(
                x == y
                    && match bound {
                        Some((_, ty)) => ty == &h.ty,
                        None => h.ty == HirTy::U64 && crate::typeck::wide_literal(x.0),
                    },
            ),
            (A::RefSubject(site), H::RefSubject(actual)) => {
                let (expected, ty) = bound?;
                same(
                    *actual == expected
                        && ty == &h.ty
                        && matches!(
                            (site.subject, expected),
                            (word_ast::Subject::AliasParam, _)
                                | (word_ast::Subject::Param(()), Subject::Param(_))
                                | (word_ast::Subject::Binding(()), Subject::Binding(_))
                                | (word_ast::Subject::Return(()), Subject::Return(_))
                        ),
                )
            }
            (
                A::EnumVariant {
                    enum_name,
                    variant,
                    payload: None,
                    type_args,
                },
                H::Var {
                    name,
                    res: crate::HirVarRef::Const(_),
                },
            ) => same(
                bound.is_some()
                    && type_args.is_empty()
                    && *name == format!("{enum_name}::{variant}"),
            ),
            (A::Float(x), H::Float(y)) => same(x == y),
            (A::Bool(x), H::Bool(y)) => same(x == y),
            (A::Str(x), H::Str(y)) => same(x == y),
            (A::Unit, H::Unit) => Some(()),
            (A::Var(x), H::Var { name, res }) => {
                same(x == name)?;
                if let Some((subject, _)) = bound {
                    match res {
                        crate::HirVarRef::Local(id) => {
                            if let Subject::Param(before) | Subject::Binding(before) = subject {
                                same(*id < before)?;
                            }
                            if !self.locals.is_empty() {
                                let local = self.locals.get(id.0 as usize)?;
                                same(local.id == *id && local.name == *name && local.ty == h.ty)?;
                            }
                        }
                        crate::HirVarRef::Const(_) => {}
                        _ => return None,
                    }
                }
                Some(())
            }
            (A::UnOp(x, v), H::UnOp(y, w)) => {
                same(x == y)?;
                self.expr(v, w)
            }
            (A::BinOp(x, l, r), H::BinOp(y, hl, hr)) => {
                same(x == y)?;
                let next = match context {
                    Context::Predicate(subject, ty) if a.range_spec().is_some() => {
                        Context::Comparison(subject, ty)
                    }
                    Context::Predicate(..) if *x == word_ast::BinOp::And => context,
                    Context::Comparison(subject, ty) => Context::Bound(subject, ty),
                    _ => Context::Plain,
                };
                self.pending.push(Pair::Expr(l, hl, next));
                self.pending.push(Pair::Expr(r, hr, next));
                Some(())
            }
            (A::Cast(v, _), H::Cast(w, _)) | (A::Try(v), H::Try(w)) => self.expr(v, w),
            (A::FieldAccess(v, x), H::FieldAccess(w, y)) => {
                same(x == y)?;
                self.pending.push(Pair::Expr(
                    v,
                    w,
                    if bound.is_some() {
                        context
                    } else {
                        Context::Plain
                    },
                ));
                Some(())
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
                A::GhostLet {
                    name,
                    value,
                    update,
                    ..
                },
                H::GhostLet {
                    update: hu,
                    name: hn,
                    local,
                    ty,
                    value: hv,
                },
            ) => {
                let bound = self.locals.get(local.0 as usize)?;
                same(name == hn && update == hu && ty == &hv.ty)?;
                if let Some((root, _)) = name.split_once('.') {
                    same(*update && root == bound.name)?;
                } else {
                    same(name == &bound.name && ty == &bound.ty)?;
                }
                self.expr(value, hv)
            }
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
                    local,
                    ty,
                    value: hv,
                    ..
                },
            ) => {
                same(name == hn)?;
                self.refinement(
                    refinement.as_ref(),
                    hr.as_ref(),
                    Subject::Binding(*local),
                    ty,
                )?;
                self.expr(value, hv)
            }
            (
                A::LetMatch {
                    name,
                    ownership,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                },
                H::LetMatch {
                    name: hn,
                    ownership: ho,
                    refinement: hr,
                    local,
                    ty,
                    scrutinee: hs,
                    arms: ha,
                    ..
                },
            ) => {
                same(name == hn && ownership == ho)?;
                self.refinement(
                    refinement.as_ref(),
                    hr.as_ref(),
                    Subject::Binding(*local),
                    ty,
                )?;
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
                A::PlaceAssign { target, value },
                H::PlaceAssign {
                    target: ht,
                    value: hv,
                },
            ) => {
                self.expr(target, ht)?;
                self.expr(value, hv)
            }
            (
                A::IndexAssign {
                    fields,
                    array,
                    index,
                    value,
                },
                H::ElemStore {
                    fields: hf,
                    container,
                    index: hi,
                    value: hv,
                    ..
                },
            ) => {
                same(array == container && fields == hf)?;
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
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                },
                H::While {
                    test_prefix: hp,
                    cond: hc,
                    invariants: hi,
                    decreases: hd,
                    body: hb,
                },
            ) => {
                self.block(test_prefix, hp)?;
                self.expr(cond, hc)?;
                self.exprs(invariants.iter(), hi.iter())?;
                self.optional(decreases.as_ref(), hd.as_ref())?;
                self.block(body, hb)
            }
            (A::Break, H::Break) | (A::Continue, H::Continue) => Some(()),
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
        let mut walk = Mirror::new(&hir.locals);
        let headers = |walk: &mut Mirror<'a>| {
            (decl.name == hir.name
                && decl.crate_name == hir.crate_name
                && decl.is_lemma == hir.is_lemma
                && decl.is_ghost == hir.is_ghost)
                .then_some(())?;
            (decl.params.len() == hir.params.len()).then_some(())?;
            for (a, h) in decl.params.iter().zip(&hir.params) {
                (a.name == h.name).then_some(())?;
                walk.refinement(
                    a.refinement.as_ref(),
                    h.refinement.as_ref(),
                    Subject::Param(h.local),
                    &h.ty,
                )?;
            }
            walk.exprs(decl.requires.iter(), hir.requires.iter())?;
            walk.exprs(decl.ensures.iter(), hir.ensures.iter())?;
            walk.optional(decl.decreases.as_ref(), hir.decreases.as_ref())?;
            walk.refinement(
                decl.ret_refinement.as_ref(),
                hir.ret_refinement.as_ref(),
                Subject::Return(hir.def_id),
                &hir.ret_ty,
            )?;
            walk.block(&decl.body, &hir.body)
        };
        headers(&mut walk).ok_or_else(|| fail(decl.span))?;
        walk.run().map_err(fail)
    }

    pub fn for_drop(decl: &'a DropDecl, hir: &'a HirDrop) -> Result<Self, HirError> {
        let fail = |span| mismatch(&decl.crate_name, &decl.type_name, span);
        let mut walk = Mirror::new(&hir.locals);
        (decl.type_name == hir.type_name && decl.crate_name == hir.crate_name)
            .then_some(())
            .and_then(|()| walk.block(&decl.body, &hir.body))
            .ok_or_else(|| fail(decl.span))?;
        walk.run().map_err(fail)
    }

    pub fn empty() -> Self {
        Self {
            refinements: Vec::new(),
            exprs: Vec::new(),
            stmts: Vec::new(),
        }
    }

    pub fn include_defaults(
        &mut self,
        decl: &'a StructDecl,
        hir: &'a HirStruct,
    ) -> Result<(), HirError> {
        let fail = |span| mismatch(&decl.crate_name, &decl.name, span);
        let mut walk = Mirror::new(&hir.locals);
        (decl.name == hir.name
            && decl.crate_name == hir.crate_name
            && decl.defaults.len() == hir.defaults.len()
            && decl.field_ranges.len() == hir.field_ranges.len())
        .then_some(())
        .and_then(|()| {
            for (i, (a, h)) in decl.field_ranges.iter().zip(&hir.field_ranges).enumerate() {
                if a.is_some() || h.is_some() {
                    let local = hir.locals.get(i)?;
                    let (name, ty) = hir.fields.get(i)?;
                    (local.name == *name && local.ty == *ty).then_some(())?;
                    walk.refinement(a.as_ref(), h.as_ref(), Subject::Binding(local.id), ty)?;
                }
            }
            decl.defaults
                .iter()
                .zip(&hir.defaults)
                .try_for_each(|(a, h)| walk.optional(a.as_ref(), h.as_ref()))
        })
        .ok_or_else(|| fail(decl.span))?;
        let found = walk.run().map_err(fail)?;
        self.refinements.extend(found.refinements);
        self.exprs.extend(found.exprs);
        self.stmts.extend(found.stmts);
        Ok(())
    }

    pub fn expr(&self, id: HirExprId) -> Option<&'a HirExpr> {
        self.exprs.get(id.0).map(|pair| pair.1)
    }

    pub fn stmt(&self, id: HirStmtId) -> Option<&'a HirStmt> {
        self.stmts.get(id.0).map(|pair| pair.1)
    }

    pub fn expressions(&self) -> impl DoubleEndedIterator<Item = (&'a Expr, &'a HirExpr)> + '_ {
        self.exprs.iter().copied()
    }

    pub fn statements(&self) -> impl Iterator<Item = (&'a Stmt, &'a HirStmt)> + '_ {
        self.stmts.iter().copied()
    }
}

impl crate::HirProgram {
    pub fn validate_structure(&self, program: &word_ast::Program) -> Result<(), HirError> {
        use crate::DefKind;
        if let Some(error) = self.errors.iter().find(|e| {
            e.code.starts_with("E_RANGE_")
                || e.code.starts_with("E_PROOF")
                || matches!(
                    e.code,
                    "E_OLD_POSITION"
                        | "E_CONTRACT_UNDECIDABLE"
                        | "E_POSTCOND_UNPROVEN"
                        | "E_TYPE_MISMATCH"
                )
        }) {
            return Err(error.clone());
        }
        let invalid = || mismatch("", "<program>", Span::new(0, 0));
        if self.program_enum_count != program.enums.len()
            || self.program_resource_count != program.resources.len()
            || !self
                .enums
                .iter()
                .map(|h| h.def)
                .eq(self.defs.ids_of_kind(DefKind::Enum))
            || !self
                .resources
                .iter()
                .map(|h| h.def)
                .eq(self.defs.ids_of_kind(DefKind::Resource))
        {
            return Err(invalid());
        }
        let enums = self
            .enums
            .get(..self.program_enum_count)
            .ok_or_else(invalid)?;
        let resources = self
            .resources
            .get(..self.program_resource_count)
            .ok_or_else(invalid)?;
        macro_rules! declarations {
            ($kind:ident, $ast:expr, $hir:expr, $name:ident, $id:ident) => {{
                let typed = $hir;
                if $ast.len() != typed.len() {
                    return Err(invalid());
                }
                let mut previous = None;
                for (d, h) in $ast.iter().zip(typed) {
                    let id = h.$id;
                    if d.crate_name != h.crate_name
                        || d.$name != h.$name
                        || previous.is_some_and(|last| last >= id)
                        || id.0 as usize >= self.defs.len()
                    {
                        return Err(mismatch(&d.crate_name, &d.$name, d.span));
                    }
                    let entry = self.defs.get(id);
                    if entry.kind != DefKind::$kind
                        || entry.crate_name != d.crate_name
                        || entry.name != d.$name
                        || entry.id != id
                    {
                        return Err(mismatch(&d.crate_name, &d.$name, d.span));
                    }
                    previous = Some(id);
                }
            }};
        }
        declarations!(Struct, program.structs, &self.structs, name, def);
        declarations!(Enum, program.enums, enums, name, def);
        declarations!(Resource, program.resources, resources, name, def);
        declarations!(Iface, program.ifaces, &self.ifaces, name, def);
        declarations!(ExternFn, program.extern_fns, &self.externs, name, def);
        declarations!(Fn, program.functions, &self.fns, name, def_id);
        declarations!(Drop, program.drops, &self.drops, type_name, def);
        for alias in &program.type_aliases {
            if let Some(pred) = &alias.refinement {
                let def = self
                    .defs
                    .lookup(DefKind::TypeAlias, &alias.crate_name, &alias.name);
                if !def.is_some_and(|id| {
                    self.refinements
                        .matches(id, Subject::AliasParam, pred, None)
                }) {
                    return Err(mismatch(&alias.crate_name, &alias.name, pred.span));
                }
            }
        }
        for (d, h) in program.functions.iter().zip(&self.fns) {
            if h.owner_crate != self.defs.get(h.def_id).owner_crate
                || d.type_params != h.type_params
                || h.params
                    .iter()
                    .any(|p| !has_local(&h.locals, p.local, &p.name))
            {
                return Err(mismatch(&d.crate_name, &d.name, d.span));
            }
            HirNodeIndex::for_fn(d, h)?.validate_references(self, program, h.def_id, &h.locals)?;
        }
        for (d, h) in program.drops.iter().zip(&self.drops) {
            if !has_local(&h.locals, h.self_local, &d.self_name)
                || h.target
                    != self
                        .defs
                        .lookup(DefKind::Struct, &d.crate_name, &d.type_name)
                        .or_else(|| self.defs.lookup(DefKind::Enum, &d.crate_name, &d.type_name))
            {
                return Err(mismatch(&d.crate_name, &d.type_name, d.span));
            }
            HirNodeIndex::for_drop(d, h)?.validate_references(self, program, h.def, &h.locals)?;
        }
        for (d, h) in program.structs.iter().zip(&self.structs) {
            let fail = |span| mismatch(&d.crate_name, &d.name, span);
            if d.type_params != h.type_params
                || d.view_fields != h.view_fields
                || !d
                    .fields
                    .iter()
                    .map(|f| &f.0)
                    .eq(h.fields.iter().map(|f| &f.0))
                || !d
                    .models
                    .iter()
                    .map(|m| (&m.name, m.is_ghost, m.is_key))
                    .eq(h.models.iter().map(|m| (&m.name, m.is_ghost, m.is_key)))
            {
                return Err(fail(d.span));
            }
            let mut walk = Mirror::new(&h.locals);
            walk.exprs(d.invariants.iter(), h.invariants.iter())
                .ok_or_else(|| fail(d.span))?;
            for (model, typed) in d.models.iter().zip(&h.models) {
                walk.optional(Some(&model.expr), typed.expr.as_ref())
                    .ok_or_else(|| fail(model.span))?;
            }
            let mut index = walk.run().map_err(fail)?;
            index.include_defaults(d, h)?;
            index.validate_references(self, program, h.def, &h.locals)?;
        }
        for (d, h) in program.enums.iter().zip(enums) {
            if d.type_params != h.type_params
                || !d
                    .variants
                    .iter()
                    .map(|v| (&v.name, v.payload.is_some()))
                    .eq(h.variants.iter().map(|v| (&v.name, v.payload.is_some())))
            {
                return Err(mismatch(&d.crate_name, &d.name, d.span));
            }
        }
        for (d, h) in program.ifaces.iter().zip(&self.ifaces) {
            if d.type_params != h.type_params
                || !d
                    .methods
                    .iter()
                    .map(|m| (&m.name, m.params.len()))
                    .eq(h.methods.iter().map(|m| (&m.name, m.params.len())))
            {
                return Err(mismatch(&d.crate_name, &d.name, d.span));
            }
            for (method, typed) in d.methods.iter().zip(&h.methods) {
                let fail = |span| mismatch(&d.crate_name, &method.name, span);
                let mut walk = Mirror::new(&typed.locals);
                if typed.def.0 as usize >= self.defs.len()
                    || self.defs.get(typed.def).kind != DefKind::IfaceMethod
                    || self.defs.get(typed.def).crate_name != d.crate_name
                    || self.defs.get(typed.def).name != format!("{}.{}", d.name, method.name)
                {
                    return Err(fail(method.span));
                }
                for (a, p) in method.params.iter().zip(&typed.params) {
                    if a.name != p.name || !has_local(&typed.locals, p.local, &p.name) {
                        return Err(fail(a.span));
                    }
                    walk.refinement(
                        a.refinement.as_ref(),
                        p.refinement.as_ref(),
                        Subject::Param(p.local),
                        &p.ty,
                    )
                    .ok_or_else(|| fail(a.span))?;
                }
                walk.refinement(
                    method.ret_refinement.as_ref(),
                    typed.ret_refinement.as_ref(),
                    Subject::Return(typed.def),
                    &typed.ret_ty,
                )
                .ok_or_else(|| fail(method.span))?;
                walk.exprs(method.requires.iter(), typed.requires.iter())
                    .ok_or_else(|| fail(method.span))?;
                walk.exprs(method.ensures.iter(), typed.ensures.iter())
                    .ok_or_else(|| fail(method.span))?;
                walk.optional(method.decreases.as_ref(), typed.decreases.as_ref())
                    .ok_or_else(|| fail(method.span))?;
                walk.run().map_err(fail)?.validate_references(
                    self,
                    program,
                    typed.def,
                    &typed.locals,
                )?;
            }
        }
        for (d, h) in program.extern_fns.iter().zip(&self.externs) {
            if !d
                .params
                .iter()
                .map(|p| &p.name)
                .eq(h.params.iter().map(|p| &p.name))
            {
                return Err(mismatch(&d.crate_name, &d.name, d.span));
            }
            let fail = |span| mismatch(&d.crate_name, &d.name, span);
            let mut walk = Mirror::new(&h.locals);
            for (a, p) in d.params.iter().zip(&h.params) {
                if !has_local(&h.locals, p.local, &p.name) {
                    return Err(fail(a.span));
                }
                walk.refinement(
                    a.refinement.as_ref(),
                    p.refinement.as_ref(),
                    Subject::Param(p.local),
                    &p.ty,
                )
                .ok_or_else(|| fail(a.span))?;
            }
            walk.exprs(d.requires.iter(), h.requires.iter())
                .ok_or_else(|| fail(d.span))?;
            walk.exprs(d.ensures.iter(), h.ensures.iter())
                .ok_or_else(|| fail(d.span))?;
            walk.run()
                .map_err(fail)?
                .validate_references(self, program, h.def, &h.locals)?;
        }
        Ok(())
    }
}

fn has_local(locals: &[crate::HirLocal], id: crate::LocalId, name: &str) -> bool {
    locals
        .get(id.0 as usize)
        .is_some_and(|l| l.id == id && l.name == name)
}

impl HirNodeIndex<'_> {
    fn validate_references(
        &self,
        hir: &crate::HirProgram,
        program: &word_ast::Program,
        def: crate::DefId,
        locals: &[crate::HirLocal],
    ) -> Result<(), HirError> {
        use crate::HirCallTarget;
        let entry = hir.defs.get(def);
        let (owner, name) = (&entry.crate_name, &entry.name);
        for &(subject, pred, typed) in &self.refinements {
            if !hir.refinements.matches(def, subject, pred, Some(typed)) {
                return Err(mismatch(owner, name, pred.span));
            }
        }
        fn valid(hir: &crate::HirProgram, ty: &HirTy) -> bool {
            match ty {
                HirTy::Array(elem, _) | HirTy::Slice(elem) | HirTy::Seq(elem) => valid(hir, elem),
                HirTy::Map(k, v) => valid(hir, k) && valid(hir, v),
                HirTy::Struct(id, args) => {
                    hir.struct_by_def(*id).is_some() && args.iter().all(|a| valid(hir, a))
                }
                HirTy::Enum(id, args) => {
                    hir.enum_by_def(*id).is_some() && args.iter().all(|a| valid(hir, a))
                }
                HirTy::Resource { def, .. } => hir.resource_by_def(*def).is_some(),
                _ => true,
            }
        }
        let bindings_valid = |arms: &[HirMatchArm]| {
            arms.iter().all(|a| a.inout == arms[0].inout)
                && arms
                    .iter()
                    .filter_map(|a| a.binding.as_ref())
                    .all(|(n, id, ty)| has_local(locals, *id, n) && valid(hir, ty))
        };
        for &(_, e) in &self.exprs {
            let ok = match &e.kind {
                HirExprKind::Try(_) if !program.has_generics() => {
                    return Err(HirError {
                        code: "E_HIR_TRY",
                        message: "unexpanded `?` in executable HIR".into(),
                        ..mismatch(owner, name, e.span)
                    });
                }
                HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                    match target {
                        HirCallTarget::Direct(id, _) => {
                            hir.fn_by_def(*id).is_some() || hir.extern_by_def(*id).is_some()
                        }
                        HirCallTarget::Iface { iface, .. } => {
                            hir.ifaces.iter().any(|h| h.def == *iface)
                        }
                        _ => true,
                    }
                }
                HirExprKind::Match { arms, .. } => bindings_valid(arms),
                _ => true,
            };
            if !ok || !valid(hir, &e.ty) {
                return Err(mismatch(owner, name, e.span));
            }
        }
        for &(a, s) in &self.stmts {
            if let (
                StmtKind::Let {
                    ownership: written, ..
                },
                HirStmtKind::Let {
                    ownership, value, ..
                },
            ) = (&a.kind, &s.kind)
            {
                if *ownership
                    != value.binding_ownership(*written, |id| {
                        hir.fn_by_def(id).map(|f| f.ret_ownership)
                    })
                {
                    return Err(mismatch(owner, name, s.span));
                }
            }
            if let HirStmtKind::Let {
                ty,
                local,
                name: binding,
                ..
            }
            | HirStmtKind::LetMatch {
                ty,
                local,
                name: binding,
                ..
            } = &s.kind
            {
                if !valid(hir, ty) || !has_local(locals, *local, binding) {
                    return Err(mismatch(owner, name, s.span));
                }
            }
            if let HirStmtKind::Match { scrutinee, arms }
            | HirStmtKind::LetMatch {
                scrutinee, arms, ..
            } = &s.kind
            {
                if !bindings_valid(arms) || !try_exit::valid(hir, def, s, scrutinee, arms) {
                    return Err(mismatch(owner, name, s.span));
                }
            }
        }
        Ok(())
    }
}
