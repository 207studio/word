use std::collections::HashMap;

use word_ast::ast::{DropDecl, Expr, ExprKind, FnDecl, MatchArm, Span, Stmt, StmtKind, StructDecl};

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
                    self.index.exprs.insert(std::ptr::from_ref(a) as usize, h);
                }
                Pair::Stmt(a, h) => {
                    (a.span == h.span).then_some(()).ok_or(a.span)?;
                    self.stmt_pair(a, h).ok_or(a.span)?;
                    self.index.stmts.insert(std::ptr::from_ref(a) as usize, h);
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

impl crate::HirProgram {
    pub fn validate_structure(&self, program: &word_ast::Program) -> Result<(), HirError> {
        use crate::DefKind;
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
        for (d, h) in program.functions.iter().zip(&self.fns) {
            if h.owner_crate != self.defs.get(h.def_id).owner_crate
                || d.type_params != h.type_params
                || h.params
                    .iter()
                    .any(|p| !has_local(&h.locals, p.local, &p.name))
            {
                return Err(mismatch(&d.crate_name, &d.name, d.span));
            }
            HirNodeIndex::for_fn(d, h)?.validate_references(
                self,
                &d.crate_name,
                &d.name,
                &h.locals,
            )?;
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
            HirNodeIndex::for_drop(d, h)?.validate_references(
                self,
                &d.crate_name,
                &d.type_name,
                &h.locals,
            )?;
        }
        for (d, h) in program.structs.iter().zip(&self.structs) {
            let fail = |span| mismatch(&d.crate_name, &d.name, span);
            if d.type_params != h.type_params
                || !d
                    .fields
                    .iter()
                    .map(|f| &f.0)
                    .eq(h.fields.iter().map(|f| &f.0))
                || !d
                    .models
                    .iter()
                    .map(|m| &m.name)
                    .eq(h.models.iter().map(|m| &m.name))
            {
                return Err(fail(d.span));
            }
            let mut walk = Mirror::new();
            walk.exprs(d.invariants.iter(), h.invariants.iter())
                .ok_or_else(|| fail(d.span))?;
            for (model, typed) in d.models.iter().zip(&h.models) {
                walk.optional(Some(&model.expr), typed.expr.as_ref())
                    .ok_or_else(|| fail(model.span))?;
            }
            let mut index = walk.run().map_err(fail)?;
            index.include_defaults(d, h)?;
            index.validate_references(self, &d.crate_name, &d.name, &h.locals)?;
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
        owner: &str,
        name: &str,
        locals: &[crate::HirLocal],
    ) -> Result<(), HirError> {
        use crate::HirCallTarget;
        fn valid(hir: &crate::HirProgram, ty: &HirTy) -> bool {
            match ty {
                HirTy::Array(elem, _) | HirTy::Slice(elem) => valid(hir, elem),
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
            arms.iter()
                .filter_map(|a| a.binding.as_ref())
                .all(|(n, id, ty)| has_local(locals, *id, n) && valid(hir, ty))
        };
        for e in self.exprs.values() {
            let ok = match &e.kind {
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
        for s in self.stmts.values() {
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
            if let HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } = &s.kind {
                if !bindings_valid(arms) {
                    return Err(mismatch(owner, name, s.span));
                }
            }
        }
        Ok(())
    }
}
