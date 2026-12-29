mod call;
mod closure;
mod collections;
mod decls;
mod env;
mod expr;
mod proof;
mod range;
mod scope;
mod stmt;
mod try_plan;

pub use closure::{collect_closure_plans, plan_closures, plan_closures_with_effects};
pub use stmt::statement_hint;
pub use try_plan::{plan_tries, TryPlans};

use word_ast::ast::{Bound, DropDecl, FnDecl, Program, Span, Type};

use crate::const_eval::eval_checked;
use crate::hir::{HirDrop, HirError, HirExpr, HirFn, HirParam, HirProgram, HirVarRef, Subject};
use crate::ids::{DefId, DefKind, DefTable, LocalId, Visibility};
use crate::summary::SummaryStore;
use crate::ty::HirTy;
use crate::typeck;

use env::Env;
use scope::Locals;

pub(crate) struct PredicateSubject {
    pub res: HirVarRef,
    pub ty: HirTy,
    pub overrides: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct Owner<'e> {
    pub def: DefId,
    pub crate_name: &'e str,
    pub function: &'e str,
    pub type_params: &'e [String],
    pub bounds: &'e [(String, Vec<Bound>)],
}

pub(crate) struct Builder<'e, 'p> {
    env: &'e Env<'p>,
    crate_name: &'e str,
    function: &'e str,
    type_params: &'e [String],
    bounds: &'e [(String, Vec<Bound>)],
    ret_ty: HirTy,
    ret_visible: bool,
    def: DefId,
    subject: Option<PredicateSubject>,
    locals: Locals,
    site: proof::Site,
    instances: &'e [typeck::Subst],
    privacy_instances: &'e [typeck::Subst],
    in_invariant: bool,
    in_loop_invariant: bool,
    ghosts: std::collections::HashSet<LocalId>,
    writable: std::collections::HashSet<LocalId>,
    planning: Option<Box<closure::Planning<'e>>>,
    errors: Vec<HirError>,
    try_plans: Vec<crate::TryPlan>,
}

impl<'e, 'p> Builder<'e, 'p> {
    fn new(env: &'e Env<'p>, owner: Owner<'e>) -> Self {
        Self {
            env,
            crate_name: owner.crate_name,
            function: owner.function,
            type_params: owner.type_params,
            bounds: owner.bounds,
            ret_ty: HirTy::Unit,
            ret_visible: false,
            def: owner.def,
            subject: None,
            locals: Locals::default(),
            site: proof::Site::Runtime,
            instances: &[],
            privacy_instances: &[],
            in_invariant: false,
            in_loop_invariant: false,
            ghosts: Default::default(),
            writable: Default::default(),
            planning: None,
            errors: Vec::new(),
            try_plans: Vec::new(),
        }
    }

    fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.errors.push(HirError {
            code,
            owner_crate: self.crate_name.to_string(),
            function: self.function.to_string(),
            span,
            message,
        });
    }

    fn ty(&mut self, ty: &Type, span: Span) -> HirTy {
        if self.site == proof::Site::Proof {
            self.env.resolve_spec(ty, self.crate_name, self.type_params)
        } else {
            self.env.resolve(ty, self.crate_name, self.type_params)
        }
        .unwrap_or_else(|message| {
            self.error("E_HIR_TYPE", span, message);
            typeck::unknown(ty.display())
        })
    }

    fn params(&mut self, params: &[word_ast::ast::Param]) -> Vec<HirParam> {
        let mut out: Vec<HirParam> = params
            .iter()
            .map(|p| {
                let ty = self.ty(&p.ty, p.span);
                HirParam {
                    name: p.name.clone(),
                    ownership: p.ownership,
                    local: self.locals.declare(&p.name, ty.clone(), p.span),
                    ty,
                    refinement: None,
                    span: p.span,
                }
            })
            .collect();
        for (hir, p) in out.iter_mut().zip(params) {
            if matches!(
                p.ownership,
                word_ast::Ownership::Inout | word_ast::Ownership::Own
            ) {
                self.writable.insert(hir.local);
            }
            hir.refinement = p
                .refinement
                .as_ref()
                .map(|r| self.refined(r, Subject::Param(hir.local), &hir.ty));
        }
        out
    }

    fn contracts(&mut self, spec: Contracts<'_>) -> LoweredContracts {
        let previous = self.enter_contract();
        let requires = spec.requires.iter().map(|e| self.condition(e)).collect();
        let decreases = spec.decreases.map(|e| self.expr(e, None));
        self.ret_visible = true;
        let ensures = spec.ensures.iter().map(|e| self.condition(e)).collect();
        let ret_ty = self.ret_ty.clone();
        let ret_refinement = spec
            .ret_refinement
            .map(|r| self.refined(r, Subject::Return(self.def), &ret_ty));
        self.ret_visible = false;
        self.site = previous;
        LoweredContracts {
            requires,
            ensures,
            decreases,
            ret_refinement,
        }
    }
}

struct Contracts<'a> {
    requires: &'a [word_ast::ast::Expr],
    ensures: &'a [word_ast::ast::Expr],
    decreases: Option<&'a word_ast::ast::Expr>,
    ret_refinement: Option<&'a word_ast::ast::Expr>,
}

struct LoweredContracts {
    requires: Vec<HirExpr>,
    ensures: Vec<HirExpr>,
    decreases: Option<HirExpr>,
    ret_refinement: Option<HirExpr>,
}

impl<'e> Owner<'e> {
    fn function(f: &'e FnDecl, def: DefId) -> Self {
        Self {
            def,
            crate_name: &f.crate_name,
            function: &f.name,
            type_params: &f.type_params,
            bounds: &f.type_bounds,
        }
    }
}

fn lower_fn(
    env: &Env<'_>,
    f: &FnDecl,
    def_id: DefId,
    errors: &mut Vec<HirError>,
    drops: &std::cell::OnceCell<word_ast::DropInfo>,
    summaries: &std::cell::OnceCell<SummaryStore>,
) -> HirFn {
    let mut plans = crate::Elaboration::default();
    let mut b = Builder::new(env, Owner::function(f, def_id));
    b.check_declaration(f);
    let params = b.params(&f.params);
    b.ret_ty = b.ty(&f.ret_ty, f.span);
    let contracts = b.contracts(Contracts {
        requires: &f.requires,
        ensures: &f.ensures,
        decreases: f.decreases.as_ref(),
        ret_refinement: f.ret_refinement.as_ref(),
    });
    b.planning = closure::Planning::source(f, &mut plans, drops, summaries, env.program);
    let body = b.block(&f.body, None);
    if f.is_ghost && b.ret_ty != HirTy::Unit && !proof::returns_value(&body) {
        b.error(
            "E_PROOF_TYPE",
            f.span,
            "missing proof function return value".into(),
        );
    }
    errors.append(&mut b.errors);
    HirFn {
        is_lemma: f.is_lemma,
        is_ghost: f.is_ghost,
        def_id,
        owner_crate: env.defs.get(def_id).owner_crate,
        crate_name: f.crate_name.clone(),
        name: f.name.clone(),
        vis: Visibility::from_bool(f.is_pub),
        type_params: f.type_params.clone(),
        params,
        ret_ty: b.ret_ty,
        ret_ownership: f.ret_ownership,
        requires: contracts.requires,
        ensures: contracts.ensures,
        decreases: contracts.decreases,
        ret_refinement: contracts.ret_refinement,
        locals: b.locals.finish(),
        body,
        span: f.span,
    }
}

fn lower_drop(env: &Env<'_>, d: &DropDecl, def: DefId, errors: &mut Vec<HirError>) -> HirDrop {
    let owner = Owner {
        def,
        crate_name: &d.crate_name,
        function: &d.type_name,
        type_params: &d.type_params,
        bounds: &[],
    };
    let target = env
        .defs
        .lookup(DefKind::Struct, &d.crate_name, &d.type_name)
        .or_else(|| env.defs.lookup(DefKind::Enum, &d.crate_name, &d.type_name));
    let mut b = Builder::new(env, owner);
    let args: Vec<HirTy> = d
        .type_params
        .iter()
        .cloned()
        .map(HirTy::TypeParam)
        .collect();
    let self_ty = match target {
        Some(id) if env.defs.get(id).kind == DefKind::Enum => HirTy::Enum(id, args),
        Some(id) => HirTy::Struct(id, args),
        None => {
            let message = format!("drop for unknown type `{}`", d.type_name);
            b.error("E_HIR_NAME", d.span, message);
            typeck::unknown(d.type_name.as_str())
        }
    };
    let self_local: LocalId = b.locals.declare(&d.self_name, self_ty, d.span);
    let body = b.block(&d.body, None);
    errors.append(&mut b.errors);
    HirDrop {
        def,
        target,
        crate_name: d.crate_name.clone(),
        type_name: d.type_name.clone(),
        self_local,
        locals: b.locals.finish(),
        body,
    }
}

pub fn build_hir(program: &Program) -> HirProgram {
    let defs = DefTable::from_program(program);
    let mut errors = Vec::new();
    let consts = eval_checked(program, &mut errors);
    let summaries = std::cell::OnceCell::from(SummaryStore::compute(program, &defs, &consts));
    let drop_info = std::cell::OnceCell::new();
    let mut env = Env::declare(program, defs, consts, &mut errors);
    env.lower_alias_ranges(&mut errors);
    let externs = env.declare_functions(&mut errors);
    let ifaces = env.lower_ifaces(&mut errors);
    let fns: Vec<_> = program
        .functions
        .iter()
        .zip(env.defs.ids_of_kind(DefKind::Fn))
        .map(|(f, id)| lower_fn(&env, f, id, &mut errors, &drop_info, &summaries))
        .collect();
    let drops: Vec<_> = program
        .drops
        .iter()
        .zip(env.defs.ids_of_kind(DefKind::Drop))
        .map(|(d, id)| lower_drop(&env, d, id, &mut errors))
        .collect();
    env.lower_struct_specs(&fns, &ifaces, &drops, &mut errors);
    proof::validate_calls(&env, &fns, summaries.get().unwrap(), &mut errors);
    HirProgram {
        refinements: env.refinements.into_inner(),
        defs: env.defs,
        consts: env.consts,
        structs: env.structs,
        enums: env.enums,
        resources: env.resources,
        externs,
        fns,
        drops,
        ifaces,
        summaries: summaries.into_inner().unwrap().into(),
        errors,
        program_enum_count: program.enums.len(),
        program_resource_count: program.resources.len(),
    }
}
