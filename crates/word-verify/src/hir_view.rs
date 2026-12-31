use std::borrow::Cow;
use std::collections::HashMap;

use word_ast::ast::*;
use word_hir::{
    canonical_key, DefId, DefTable, HirCallTarget, HirExpr, HirExprKind, HirNodeIndex, HirProgram,
    HirStmt, HirStmtKind, HirTy,
};

use crate::state::ConstVal;
use crate::unit::UnitId;
use crate::{Owner, UnitCx};

#[derive(Default, Clone)]
pub(crate) struct FnFacts<'s> {
    checks: Option<std::rc::Rc<CheckSites>>,
    pub(crate) exits: Option<std::rc::Rc<word_own::ExitIndex>>,
    pub(crate) params: HashMap<String, word_hir::LocalId>,
    pub(crate) inout_argument: bool,
    pub(crate) path: word_own::HirPath,
    body: &'s [HirStmt],
    pub(crate) expr: Option<&'s HirExpr>,
}

struct CheckSites {
    owner: DefId,
    ids: HashMap<*const HirExpr, word_hir::HirExprId>,
    files: Vec<u32>,
}

#[derive(Clone, Copy)]
pub(crate) enum CheckAt {
    Arithmetic,
    Index,
    VecIndex,
    Store,
    SliceRange,
    Narrow {
        id: Option<word_hir::HirExprId>,
        min: i64,
        max: u64,
    },
}

impl UnitCx<'_, '_> {
    pub(crate) fn defer_check(&mut self, site: CheckAt, span: &Span) -> bool {
        use word_hir::RuntimeCheck;
        let Some(sites) = &self.facts.checks else {
            return false;
        };
        let Some(stmt) = self.facts.stmt(&self.facts.path) else {
            return false;
        };
        if self.discovery.in_trial() || matches!(stmt, HirStmtKind::GhostLet { .. }) {
            return false;
        }
        if let HirStmtKind::Expr(HirExpr {
            kind: HirExprKind::Call { target, .. },
            ..
        }) = stmt
        {
            let proof = match target {
                HirCallTarget::Intrinsic(_, name, _) | HirCallTarget::Unresolved(name, _) => {
                    name == "assert"
                }
                HirCallTarget::Direct(id, _) => self
                    .frozen
                    .view
                    .program
                    .fns
                    .iter()
                    .any(|f| f.def_id == *id && f.is_proof()),
                _ => false,
            };
            if proof {
                return false;
            }
        }
        let expr = self.facts.expr.filter(|node| node.span == *span);
        let id = |node: Option<&HirExpr>| sites.ids.get(&std::ptr::from_ref(node?)).copied();
        let (id, kind) = match site {
            CheckAt::Arithmetic => (id(expr), RuntimeCheck::Arithmetic),
            CheckAt::Index => (id(child(expr, 1)), RuntimeCheck::Index),
            CheckAt::VecIndex => (id(expr), RuntimeCheck::VecIndex),
            CheckAt::SliceRange => (id(expr), RuntimeCheck::SliceRange),
            CheckAt::Narrow { id, min, max } => (id, RuntimeCheck::Narrow { min, max }),
            CheckAt::Store => match stmt {
                HirStmtKind::ElemStore { index, .. } => (id(Some(index)), RuntimeCheck::Index),
                _ => return false,
            },
        };
        let Some(id) = id else {
            return false;
        };
        let Some(&file) = sites.files.get(id.0) else {
            return false;
        };
        self.runtime_checks
            .insert((sites.owner, id, kind), self.frozen.check_file(file));
        true
    }
}

impl<'s> FnFacts<'s> {
    pub(crate) fn expr_id(&self, span: Span) -> Option<word_hir::HirExprId> {
        let checks = self.checks.as_ref()?;
        let expr = self.expr.filter(|node| node.span == span)?;
        checks.ids.get(&std::ptr::from_ref(expr)).copied()
    }

    pub(crate) fn stmt(&self, path: &word_own::HirPath) -> Option<&'s HirStmtKind> {
        let mut steps = path.ordinals().iter().copied();
        let mut body = self.body;
        loop {
            let stmt = &body.get(steps.next()? as usize)?.kind;
            let Some(branch) = steps.next() else {
                return Some(stmt);
            };
            body = match stmt {
                HirStmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => [then_body, else_body].get(branch as usize)?,
                HirStmtKind::While {
                    test_prefix, body, ..
                } => [test_prefix, body].get(branch as usize)?,
                HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } => {
                    &arms.get(branch as usize)?.body
                }
                _ => return None,
            };
        }
    }

    pub(crate) fn root_expr(&self, path: &word_own::HirPath) -> Option<&'s HirExpr> {
        Some(match self.stmt(path)? {
            HirStmtKind::GhostLet { value, .. }
            | HirStmtKind::Let { value, .. }
            | HirStmtKind::Assign { value, .. }
            | HirStmtKind::FieldAssign { value, .. }
            | HirStmtKind::PlaceAssign { value, .. }
            | HirStmtKind::ElemStore { value, .. }
            | HirStmtKind::Return(value)
            | HirStmtKind::Expr(value) => value,
            HirStmtKind::LetMatch { scrutinee, .. } | HirStmtKind::Match { scrutinee, .. } => {
                scrutinee
            }
            HirStmtKind::If { cond, .. } | HirStmtKind::While { cond, .. } => cond,
            _ => return None,
        })
    }

    pub(crate) fn binding(&self) -> Option<(word_hir::LocalId, &'s HirTy)> {
        match self.stmt(&self.path)? {
            HirStmtKind::GhostLet { local, ty, .. }
            | HirStmtKind::Let { local, ty, .. }
            | HirStmtKind::LetMatch { local, ty, .. } => Some((*local, ty)),
            _ => None,
        }
    }

    pub(crate) fn payload_ty(&self, i: usize) -> Option<&'s HirTy> {
        match self.stmt(&self.path)? {
            HirStmtKind::LetMatch { arms, .. } | HirStmtKind::Match { arms, .. } => {
                Some(&arms.get(i)?.binding.as_ref()?.2)
            }
            _ => None,
        }
    }
}

pub(crate) fn child(node: Option<&HirExpr>, i: usize) -> Option<&HirExpr> {
    use HirExprKind::*;
    match &node?.kind {
        BinOp(_, l, r)
        | ElemLoad {
            container: l,
            index: r,
        } => [l.as_ref(), r.as_ref()].get(i).copied(),
        UnOp(_, e)
        | Cast(e, _)
        | FieldAccess(e, _)
        | ArrayRepeat(e, _)
        | ArrayRepeatConst { value: e, .. }
        | Try(e)
            if i == 0 =>
        {
            Some(e)
        }
        Call { args, .. } | ArrayLit(args) => args.get(i),
        MethodCall { receiver, args, .. } => {
            if i == 0 {
                Some(receiver)
            } else {
                args.get(i - 1)
            }
        }
        If { cond, .. } if i == 0 => Some(cond),
        Match { scrutinee, .. } if i == 0 => Some(scrutinee),
        StructLit { fields, .. } => Some(&fields.get(i)?.1),
        EnumVariant { payload, .. } if i == 0 => payload.as_deref(),
        _ => None,
    }
}

impl<'s> UnitCx<'s, '_> {
    pub(crate) fn with_expr<R>(
        &mut self,
        node: Option<&'s HirExpr>,
        visit: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let previous = std::mem::replace(&mut self.facts.expr, node);
        let result = visit(self);
        self.facts.expr = previous;
        result
    }

    pub(crate) fn with_child<R>(&mut self, i: usize, visit: impl FnOnce(&mut Self) -> R) -> R {
        self.with_expr(child(self.facts.expr, i), visit)
    }
}

pub(crate) enum Callee {
    Direct(DefId),
    Static,
    Iface,
    Builtin,
    Unresolved,
}

pub(crate) use word_verify_contracts::Signature;

pub(crate) struct HirView<'a> {
    pub(crate) program: Cow<'a, HirProgram>,
    pub(crate) contracts: Result<word_verify_contracts::ContractIndex<'a>, word_hir::HirError>,
}

impl<'a> HirView<'a> {
    pub(crate) fn new(
        source: &'a Program,
        externs: impl IntoIterator<Item = std::sync::Arc<FnDecl>>,
        program: Cow<'a, HirProgram>,
        layouts: Option<&crate::TypeLayouts>,
    ) -> Self {
        let mut program = program;
        if program
            .errors
            .iter()
            .any(|e| matches!(e.code, "E_PROOF_PURITY" | "E_PROOF_TYPE"))
        {
            let errors = program
                .errors
                .iter()
                .cloned()
                .filter_map(|mut error| {
                    if crate::proof_match::validate(source, &program, layouts, &mut error) {
                        None
                    } else {
                        Some(error)
                    }
                })
                .collect();
            program.to_mut().errors = errors;
        }
        let contracts = word_verify_contracts::prepare(&program, source)
            .map(|index| index.with_externs(&program, externs));
        Self { program, contracts }
    }

    pub(crate) fn contracts(&self) -> word_verify_contracts::Contracts<'_, 'a> {
        self.contracts
            .as_ref()
            .expect("validated HIR")
            .bind(&self.program)
    }

    pub(crate) fn sig_named(&self, crate_name: &str, callee: &str) -> Option<Signature<'a>> {
        let id = self.program.defs.lookup_fn(crate_name, callee)?;
        self.contracts.as_ref().ok()?.signature(id)
    }

    fn function_facts(&self, at: usize, f: &FnDecl, runtime: bool) -> Option<FnFacts<'_>> {
        let typed = self.program.fns.get(at)?;
        let index = HirNodeIndex::for_fn(f, typed).ok()?;
        Some(FnFacts {
            checks: (runtime && !f.is_proof()).then(|| {
                std::rc::Rc::new(CheckSites {
                    owner: typed.def_id,
                    files: index
                        .expressions()
                        .map(|(_, node)| node.span.file_id)
                        .collect(),
                    ids: index
                        .expressions()
                        .enumerate()
                        .map(|(i, (_, node))| (std::ptr::from_ref(node), word_hir::HirExprId(i)))
                        .collect(),
                })
            }),
            params: typed
                .params
                .iter()
                .map(|p| (p.name.clone(), p.local))
                .collect(),
            body: &typed.body,
            ..FnFacts::default()
        })
    }

    fn drop_facts(&self, source: &Program, type_name: &str, unit: &FnDecl) -> Option<FnFacts<'_>> {
        let at = source
            .drops
            .iter()
            .position(|d| d.crate_name == unit.crate_name && d.type_name == type_name);
        let Some(at) = at else {
            return unit.body.is_empty().then(FnFacts::default);
        };
        let typed = self.program.drops.get(at)?;
        HirNodeIndex::for_drop(&source.drops[at], typed).ok()?;
        Some(FnFacts {
            params: unit
                .params
                .first()
                .map(|p| (p.name.clone(), typed.self_local))
                .into_iter()
                .collect(),
            body: &typed.body,
            ..FnFacts::default()
        })
    }
}

pub(crate) fn summary_key(defs: &DefTable, crate_name: &str, callee: &str) -> Option<String> {
    let entry = defs.get(defs.lookup_fn(crate_name, callee)?);
    Some(canonical_key(&entry.crate_name, &entry.name))
}

impl<'a> crate::Verifier<'a> {
    pub fn hir(&self) -> &HirProgram {
        &self.frozen.view.program
    }

    pub fn into_checked_parts(self) -> (HirProgram, crate::ExitPlans) {
        let plans = self
            .frozen
            .items
            .own
            .into_iter()
            .map(|(key, report)| (key, report.exits))
            .collect();
        (self.frozen.view.program.into_owned(), plans)
    }

    pub fn into_hir(self) -> HirProgram {
        self.frozen.view.program.into_owned()
    }

    pub fn hir_fallbacks(&self) -> usize {
        self.fallbacks
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn enter_hir(&mut self, unit: UnitId, walked: &[Stmt]) {
        let f = unit.declaration(self.frozen);
        let view = &self.frozen.view;
        let facts = match unit {
            UnitId::Drop { index, .. } => {
                view.drop_facts(self.program, &self.items.units[index].type_name, f)
            }
            UnitId::Function(i) => view.function_facts(i, f, self.options.runtime_checks),
            UnitId::Modular(i) => view.function_facts(i, f, false),
        };
        if facts.is_none() {
            self.fallbacks += 1;
        }
        self.facts = facts.unwrap_or_default();
        self.facts.exits = (!f.is_proof())
            .then(|| std::rc::Rc::new(word_own::ExitIndex::for_body(f.span, walked)));
    }

    pub(crate) fn callee_of(&self, f: &FnDecl, node: Option<&HirExpr>, callee: &str) -> Callee {
        if f.params.iter().any(|p| p.name == callee) {
            return Callee::Static;
        }
        let target = node.and_then(|e| match &e.kind {
            HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                Some(target)
            }
            _ => None,
        });
        match target {
            Some(HirCallTarget::Direct(def, _)) => Callee::Direct(*def),
            Some(HirCallTarget::Static(_)) => Callee::Static,
            Some(HirCallTarget::Iface { .. }) => Callee::Iface,
            Some(HirCallTarget::Intrinsic(..)) => Callee::Builtin,
            Some(HirCallTarget::Unresolved(..)) => Callee::Unresolved,
            None => self
                .view
                .program
                .defs
                .lookup_fn(&f.crate_name, callee)
                .map_or(Callee::Unresolved, Callee::Direct),
        }
    }

    pub(crate) fn target_sig(
        &self,
        f: &FnDecl,
        target: &Callee,
        callee: &str,
        type_args: &[Type],
    ) -> Option<Signature<'a>> {
        if !f.type_bounds.is_empty() {
            if let Some(callback) = crate::closures::parameter_signature(f, callee) {
                return Some(Signature::Generated(std::sync::Arc::new(callback)));
            }
        }
        match target {
            Callee::Direct(def) => self.view.contracts.as_ref().ok()?.signature(*def),
            Callee::Static => None,
            Callee::Iface | Callee::Builtin | Callee::Unresolved => self
                .contracts()
                .iface_method_sig_for_fn(f, callee, type_args)
                .map(Signature::Generated),
        }
    }

    pub(crate) fn resolve_callee_sig(&self, f: &FnDecl, callee: &str) -> Option<Signature<'a>> {
        if f.params.iter().any(|p| p.name == callee) {
            return self.target_sig(f, &Callee::Static, callee, &[]);
        }
        self.view.sig_named(&f.crate_name, callee)
    }

    pub(crate) fn resolve_call_sig(&self, f: &FnDecl, call: &Expr) -> Option<Signature<'a>> {
        self.signature_at(f, call, None)
    }

    pub(crate) fn signature_at(
        &self,
        f: &FnDecl,
        call: &Expr,
        node: Option<&HirExpr>,
    ) -> Option<Signature<'a>> {
        let ExprKind::Call {
            callee, type_args, ..
        } = &call.kind
        else {
            return None;
        };
        self.target_sig(f, &self.callee_of(f, node, callee), callee, type_args)
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn report_hir_disagreement(&mut self, owner: Owner<'_>, span: &Span, what: String) {
        self.emit_diag(
            "E_HIR_DISAGREE",
            owner,
            span,
            format!("the verifier and the typed program disagree on {what}"),
            None,
            "this is an internal compiler inconsistency; the program cannot be certified"
                .to_string(),
        );
    }

    pub(crate) fn check_const_agreement(&mut self) {
        let program = self.program;
        for c in &program.consts {
            let key = canonical_key(&c.crate_name, &c.name);
            let ours = match self.const_env.get(&key) {
                Some(ConstVal::Int(n)) => word_hir::ConstVal::Int(*n),
                Some(ConstVal::Bool(b)) => word_hir::ConstVal::Bool(*b),
                Some(ConstVal::Float(_)) | None => continue,
            };
            let theirs = self.view.program.consts.values.get(&key);
            if theirs != Some(&ours) {
                let what = format!("const `{}`", c.name);
                let owner = Owner {
                    function: &format!("const {}", c.name),
                    crate_hint: &c.crate_name,
                };
                self.report_hir_disagreement(owner, &c.span, what);
            }
        }
    }
}

fn concrete(ty: &HirTy) -> bool {
    match ty {
        HirTy::Unknown(_) | HirTy::TypeParam(_) => false,
        HirTy::Array(elem, _) | HirTy::Slice(elem) => concrete(elem),
        HirTy::Struct(_, args) | HirTy::Enum(_, args) => args.iter().all(concrete),
        _ => true,
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn backend_type(
        &self,
        crate_name: &str,
        ours: Option<&Type>,
        hir: Option<&HirTy>,
    ) -> Option<Type> {
        let hir = hir.filter(|t| concrete(t))?;
        let view = &self.view.program;
        let lowered =
            ours.and_then(|t| HirTy::from_ast(t, crate_name, &view.defs, &view.consts).ok());
        match ours {
            Some(ty) if lowered.as_ref() == Some(hir) => Some(ty.clone()),
            _ => Some(hir.to_ast_in(&view.defs, crate_name)),
        }
    }
}

impl crate::Frozen<'_> {
    pub(crate) fn check_file(&self, file_id: u32) -> Option<String> {
        (!matches!(self.target.as_str(), "wasm32" | "baremetal-x64")).then(|| {
            self.sourcemap
                .as_ref()
                .and_then(|sm| sm.get(file_id))
                .map_or_else(|| format!("file#{file_id}"), |(_, path)| path.to_owned())
        })
    }

    pub(crate) fn typed_body(
        &self,
        unit: UnitId,
        input: &mut word_hash::ProofBody<'_>,
    ) -> Option<()> {
        let f = unit.declaration(self);
        let hir = &self.view.program;
        match unit {
            UnitId::Function(i) | UnitId::Modular(i) => {
                let typed = hir.fns.get(i)?;
                input.locals(&typed.locals);
                input.ty(&typed.ret_ty);
                HirNodeIndex::for_fn(f, typed).ok()?;
                typed.visit_proof_expressions(|e| input.expression(e));
            }
            UnitId::Drop { index, .. } => {
                let ty = &self.items.units[index].type_name;
                let Some((i, decl)) = self.program.drops.iter().enumerate().find(|(_, d)| {
                    d.span == f.span && d.crate_name == f.crate_name && d.type_name == *ty
                }) else {
                    return f.body.is_empty().then_some(());
                };
                let typed = hir.drops.get(i)?;
                input.locals(&typed.locals);
                HirNodeIndex::for_drop(decl, typed).ok()?;
                typed.visit_proof_expressions(|e| input.expression(e));
            }
        }
        Some(())
    }
}
