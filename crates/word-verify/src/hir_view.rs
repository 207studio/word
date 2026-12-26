use std::borrow::Cow;
use std::collections::HashMap;

use word_ast::ast::*;
use word_hir::{
    canonical_key, DefId, DefTable, HirCallTarget, HirExprKind, HirMatchArm, HirNodeIndex,
    HirProgram, HirStmtKind, HirTy,
};

use crate::state::ConstVal;
use crate::unit::UnitId;
use crate::{Owner, UnitCx};

#[derive(Default, Clone)]
pub(crate) struct FnFacts {
    pub(crate) exits: Option<std::rc::Rc<word_own::ExitIndex>>,
    pub(crate) params: HashMap<String, word_hir::LocalId>,
    locals: HashMap<usize, word_hir::LocalId>,
    calls: HashMap<usize, HirCallTarget>,
    exprs: HashMap<usize, HirTy>,
    bindings: HashMap<usize, HirTy>,
    payloads: HashMap<usize, HirTy>,
}

#[derive(Clone, Copy)]
enum Node<'n> {
    Expr(&'n Expr),
    Stmt(&'n Stmt),
    Arm(&'n MatchArm),
}

fn address<T>(node: &T) -> usize {
    std::ptr::from_ref(node) as usize
}

fn stmt_nodes(body: &[Stmt]) -> impl Iterator<Item = Node<'_>> {
    body.iter().map(Node::Stmt)
}

fn expr_children<'n>(e: &'n Expr, out: &mut Vec<Node<'n>>) {
    match &e.kind {
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => out.extend([Node::Expr(lower), Node::Expr(upper), Node::Expr(body)]),
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            out.extend([Node::Expr(l), Node::Expr(r)])
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => out.push(Node::Expr(x)),
        ExprKind::Call { args, .. } => out.extend(args.iter().map(Node::Expr)),
        ExprKind::MethodCall { receiver, args, .. } => {
            out.push(Node::Expr(receiver));
            out.extend(args.iter().map(Node::Expr));
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            out.push(Node::Expr(cond));
            out.extend(stmt_nodes(then_body));
            out.extend(stmt_nodes(else_body));
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            out.push(Node::Expr(scrutinee));
            out.extend(arms.iter().map(Node::Arm));
        }
        ExprKind::ArrayLit(es) => out.extend(es.iter().map(Node::Expr)),
        ExprKind::StructLit { fields, .. } => out.extend(fields.iter().map(|(_, v)| Node::Expr(v))),
        ExprKind::EnumVariant { payload, .. } => out.extend(payload.iter().map(|p| Node::Expr(p))),
        ExprKind::Closure(_)
        | ExprKind::Int(_)
        | ExprKind::RefSubject(_)
        | ExprKind::SpecInt(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
    }
}

fn stmt_children<'n>(s: &'n Stmt, out: &mut Vec<Node<'n>>) {
    match &s.kind {
        StmtKind::GhostLet { value, .. } => out.push(Node::Expr(value)),
        StmtKind::Let {
            refinement, value, ..
        } => {
            out.extend(refinement.iter().map(Node::Expr));
            out.push(Node::Expr(value));
        }
        StmtKind::LetMatch {
            refinement,
            scrutinee,
            arms,
            ..
        } => {
            out.extend(refinement.iter().map(Node::Expr));
            out.push(Node::Expr(scrutinee));
            out.extend(arms.iter().map(Node::Arm));
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            out.push(Node::Expr(value))
        }
        StmtKind::IndexAssign { index, value, .. } => {
            out.extend([Node::Expr(index), Node::Expr(value)])
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            out.push(Node::Expr(cond));
            out.extend(stmt_nodes(then_body));
            out.extend(stmt_nodes(else_body));
        }
        StmtKind::Match { scrutinee, arms } => {
            out.push(Node::Expr(scrutinee));
            out.extend(arms.iter().map(Node::Arm));
        }
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            out.extend(stmt_nodes(test_prefix));
            out.push(Node::Expr(cond));
            out.extend(invariants.iter().chain(decreases.iter()).map(Node::Expr));
            out.extend(stmt_nodes(body));
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => out.push(Node::Expr(e)),
        StmtKind::Continue
        | StmtKind::Break
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => {}
    }
}

fn children<'n>(node: Node<'n>, out: &mut Vec<Node<'n>>) {
    match node {
        Node::Expr(e) => expr_children(e, out),
        Node::Stmt(s) => stmt_children(s, out),
        Node::Arm(a) => {
            out.extend(a.pattern.iter().map(Node::Expr));
            out.extend(stmt_nodes(&a.body));
        }
    }
}

fn declared_nodes(f: &FnDecl) -> Vec<Node<'_>> {
    let refinements = f.params.iter().filter_map(|p| p.refinement.as_ref());
    let contracts = f
        .requires
        .iter()
        .chain(&f.ensures)
        .chain(&f.decreases)
        .chain(&f.ret_refinement);
    refinements
        .chain(contracts)
        .map(Node::Expr)
        .chain(stmt_nodes(&f.body))
        .collect()
}

impl FnFacts {
    fn record<'n>(
        &mut self,
        index: &HirNodeIndex<'_>,
        source: Vec<Node<'n>>,
        walked: Vec<Node<'n>>,
    ) {
        let mut pending: Vec<(Node<'n>, Node<'n>)> = source.into_iter().zip(walked).collect();
        let (mut ours, mut theirs) = (Vec::new(), Vec::new());
        while let Some((from, to)) = pending.pop() {
            match (from, to) {
                (Node::Expr(e), Node::Expr(w)) => self.record_expr(index, e, w),
                (Node::Stmt(s), Node::Stmt(w)) => self.record_stmt(index, s, w),
                _ => {}
            }
            children(from, &mut ours);
            children(to, &mut theirs);
            pending.extend(ours.drain(..).zip(theirs.drain(..)));
        }
    }

    fn record_expr(&mut self, index: &HirNodeIndex<'_>, source: &Expr, walked: &Expr) {
        let Some(hir) = index.expr(source) else {
            return;
        };
        for key in [address(source), address(walked)] {
            self.exprs.insert(key, hir.ty.clone());
            if let HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } =
                &hir.kind
            {
                self.calls.insert(key, target.clone());
            }
        }
        if let (
            ExprKind::MatchExpr { arms, .. },
            ExprKind::MatchExpr { arms: other, .. },
            HirExprKind::Match { arms: typed, .. },
        ) = (&source.kind, &walked.kind, &hir.kind)
        {
            self.record_payloads(arms, other, typed);
        }
    }

    fn record_stmt(&mut self, index: &HirNodeIndex<'_>, source: &Stmt, walked: &Stmt) {
        let Some(hir) = index.stmt(source) else {
            return;
        };
        if let HirStmtKind::GhostLet { ty, local, .. }
        | HirStmtKind::Let { ty, local, .. }
        | HirStmtKind::LetMatch { ty, local, .. } = &hir.kind
        {
            for key in [address(source), address(walked)] {
                self.locals.insert(key, *local);
                self.bindings.insert(key, ty.clone());
            }
        }
        if let (
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. },
            StmtKind::Match { arms: other, .. } | StmtKind::LetMatch { arms: other, .. },
            HirStmtKind::Match { arms: typed, .. } | HirStmtKind::LetMatch { arms: typed, .. },
        ) = (&source.kind, &walked.kind, &hir.kind)
        {
            self.record_payloads(arms, other, typed);
        }
    }

    fn record_payloads(&mut self, source: &[MatchArm], walked: &[MatchArm], typed: &[HirMatchArm]) {
        for ((a, b), hir) in source.iter().zip(walked).zip(typed) {
            if let Some((_, _, ty)) = &hir.binding {
                self.payloads.insert(address(a), ty.clone());
                self.payloads.insert(address(b), ty.clone());
            }
        }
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
    ) -> Self {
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

    fn function_facts(&self, at: usize, f: &FnDecl, walked: &[Stmt]) -> Option<FnFacts> {
        let index = HirNodeIndex::for_fn(f, self.program.fns.get(at)?).ok()?;
        let mut facts = FnFacts::default();
        facts.params.extend(
            self.program.fns[at]
                .params
                .iter()
                .map(|p| (p.name.clone(), p.local)),
        );
        facts.record(&index, declared_nodes(f), declared_nodes(f));
        facts.record(
            &index,
            stmt_nodes(&f.body).collect(),
            stmt_nodes(walked).collect(),
        );
        Some(facts)
    }

    fn drop_facts(
        &self,
        source: &Program,
        type_name: &str,
        unit: &FnDecl,
        walked: &[Stmt],
    ) -> Option<FnFacts> {
        let at = source.drops.iter().position(|d| {
            d.span == unit.span && d.crate_name == unit.crate_name && d.type_name == type_name
        });
        let Some(at) = at else {
            return unit.body.is_empty().then(FnFacts::default);
        };
        let decl = source.drops.get(at)?;
        let index = HirNodeIndex::for_drop(decl, self.program.drops.get(at)?).ok()?;
        let mut facts = FnFacts::default();
        if let Some(p) = unit.params.first() {
            facts
                .params
                .insert(p.name.clone(), self.program.drops[at].self_local);
        }
        for body in [&unit.body[..], walked] {
            facts.record(
                &index,
                stmt_nodes(&decl.body).collect(),
                stmt_nodes(body).collect(),
            );
        }
        Some(facts)
    }
}

pub(crate) fn summary_key(defs: &DefTable, crate_name: &str, callee: &str) -> Option<String> {
    let entry = defs.get(defs.lookup_fn(crate_name, callee)?);
    Some(canonical_key(&entry.crate_name, &entry.name))
}

impl FnFacts {
    pub(crate) fn expr_ty(&self, e: &Expr) -> Option<&HirTy> {
        self.exprs.get(&address(e))
    }

    pub(crate) fn binding_id(&self, stmt: &Stmt) -> Option<word_hir::LocalId> {
        self.locals.get(&address(stmt)).copied()
    }

    pub(crate) fn binding_ty(&self, s: &Stmt) -> Option<&HirTy> {
        self.bindings.get(&address(s))
    }

    pub(crate) fn payload_ty(&self, arm: &MatchArm) -> Option<&HirTy> {
        self.payloads.get(&address(arm))
    }

    fn call_target(&self, call: &Expr) -> Option<&HirCallTarget> {
        self.calls.get(&address(call))
    }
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
        let facts = match unit {
            UnitId::Drop { index, .. } => {
                self.view
                    .drop_facts(self.program, &self.items.units[index].type_name, f, walked)
            }
            UnitId::Function(i) | UnitId::Modular(i) => self.view.function_facts(i, f, walked),
        };
        if facts.is_none() {
            self.fallbacks += 1;
        }
        self.facts = facts.unwrap_or_default();
        self.facts.exits =
            (!f.is_lemma).then(|| std::rc::Rc::new(word_own::ExitIndex::for_body(f.span, walked)));
    }

    pub(crate) fn callee_of(&self, f: &FnDecl, call: &Expr, callee: &str) -> Callee {
        match self.facts.call_target(call) {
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
        self.view.sig_named(&f.crate_name, callee)
    }

    pub(crate) fn resolve_call_sig(&self, f: &FnDecl, call: &Expr) -> Option<Signature<'a>> {
        let ExprKind::Call {
            callee, type_args, ..
        } = &call.kind
        else {
            return None;
        };
        self.target_sig(f, &self.callee_of(f, call, callee), callee, type_args)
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
    pub(crate) fn typed_body(
        &self,
        unit: UnitId,
        input: &mut word_hash::ProofBody<'_>,
    ) -> Option<()> {
        let f = unit.declaration(self);
        let hir = &self.view.program;
        let (index, mut pending) = match unit {
            UnitId::Function(i) | UnitId::Modular(i) => {
                let typed = hir.fns.get(i)?;
                input.locals(&typed.locals);
                input.ty(&typed.ret_ty);
                (HirNodeIndex::for_fn(f, typed).ok()?, declared_nodes(f))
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
                (
                    HirNodeIndex::for_drop(decl, typed).ok()?,
                    stmt_nodes(&decl.body).collect(),
                )
            }
        };
        while let Some(node) = pending.pop() {
            if let Node::Expr(e) = node {
                if let Some(typed) = index.expr(e) {
                    input.expression(typed);
                }
            }
            children(node, &mut pending);
        }
        Some(())
    }
}
