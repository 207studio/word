use std::collections::{BTreeMap, HashMap, HashSet};

use word_ast::ast::*;

mod control_exprs;
mod desugar_binop;
mod desugar_call;
mod desugar_expr;
mod desugar_stmt;
mod detect;
mod hoist;
mod ident_names;
mod infer;
mod lookup;
mod mutation;
mod param_places;
mod patterns;
mod projected_write;
mod resolve_calls;
mod resolve_expr;
mod resolve_stmt;
mod resolver;
mod static_call;
pub use static_call::{resolve_with_static_calls, StaticCall, StaticCallLowering};
mod stored;
pub use stored::dispatch_declaration;
mod strings;
mod type_ops;
mod value_class;

use control_exprs::{bool_if_arms, is_place_expr};
pub(crate) use control_exprs::{expr_has_control, needs_value_hoist};
use detect::{scan, stmts_have_control};
use ident_names::{
    collect_ident_names_drop, collect_ident_names_expr, collect_ident_names_fn,
    collect_ident_names_items,
};
pub(crate) use mutation::place_root_name;
use mutation::{compute_mutated_params, expr_mutates_var_with_map};
use type_ops::{
    elem_ty, enum_name_and_args, expr_needs_context, impl_names, is_open_owner, may_be_same_type,
    nominal_type_name, parse_impl_owner, strip_module_path, strip_qualifier, substitute_type,
    ty_has_type_param, ty_mentions_any_tp, unify_type_params,
};
use value_class::{collect_non_pod_types, is_copyable_ty, is_pod_hoistable_ty, is_pure_value_pod};

type Expansions = HashMap<Span, TryExpansion>;

struct ParamPlaceMap {
    fn_copy_scalar: HashMap<String, Vec<bool>>,
    fn_non_mutated_copy_ret: HashMap<String, Vec<bool>>,
    fn_owned_non_mutated_copy_ret: HashMap<String, Vec<bool>>,
    fn_not_inout: HashMap<String, Vec<bool>>,
    fn_inout: HashMap<String, Vec<bool>>,
    types: SurfaceResolver,
    method_not_inout: HashMap<String, Vec<bool>>,
    iface_view_tp_idx: HashMap<String, Vec<Option<usize>>>,
    iface_copy_tp_idx: HashMap<String, Vec<Option<usize>>>,
    non_pod: HashSet<String>,
    slice_carrying: HashSet<String>,
}

#[derive(Clone, Copy)]
struct Mutations<'a> {
    params: &'a HashMap<String, Vec<bool>>,
    elements: bool,
}

struct ControlDesugar<'a> {
    next_id: usize,
    expansions: Option<&'a Expansions>,
    places: &'a ParamPlaceMap,
    item_names: &'a HashSet<String>,
    used_names: HashSet<String>,
    copy_tps: HashSet<String>,
    var_tys: LocalTypes,
}

type BoundMethod<'a> = (&'a IfaceDecl, Vec<Type>, &'a IfaceMethodDecl);

struct SurfaceResolver {
    drops: DropInfo,
    static_calls: Option<static_call::StaticCalls>,
    stored: std::cell::RefCell<stored::Functions>,
    setters: std::cell::RefCell<Vec<FnDecl>>,
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    ifaces: BTreeMap<String, IfaceDecl>,
    fn_sigs: HashMap<String, FnSigInfo>,
    methods: HashMap<String, Vec<MethodImpl>>,
    free_fns: HashMap<String, Vec<String>>,
    consts: LocalTypes,
}

#[derive(Clone)]
struct FnSigInfo {
    is_proof: bool,
    constrained: bool,
    effects: Vec<String>,
    type_params: Vec<String>,
    param_tys: Vec<Type>,
    type_bounds: Vec<(String, Vec<Bound>)>,
    param_modes: Vec<Ownership>,
    ret_mode: Ownership,
    ret_ty: Type,
    crate_name: String,
    is_pub: bool,
}

struct MethodImpl {
    owner: Type,
    fname: String,
}

struct CallSite<'a> {
    fn_ret_ty: &'a Type,
    env: &'a LocalTypes,
    bounds: &'a HashMap<String, Vec<Bound>>,
    crate_name: &'a str,
    span: Span,
}

pub fn visit_refinement_mut<E>(
    expr: &mut Expr,
    mut visit: impl FnMut(&mut Expr, RefinementKind) -> Result<(), E>,
) -> Result<(), E> {
    if !expr.has_range() {
        return visit(expr, RefinementKind::Predicate);
    }
    let mut pending = vec![expr];
    while let Some(term) = pending.pop() {
        if term.range_spec().is_some() {
            visit(term, RefinementKind::Range)?;
        } else if let Expr {
            kind: ExprKind::BinOp(BinOp::And, left, right),
            ..
        } = term
        {
            pending.push(right);
            pending.push(left);
        } else {
            visit(term, RefinementKind::Predicate)?;
        }
    }
    Ok(())
}

pub fn program_has_control_exprs(program: &Program) -> bool {
    program
        .functions
        .iter()
        .any(|f| !f.is_proof() && stmts_have_control(&f.body))
        || program.drops.iter().any(|d| stmts_have_control(&d.body))
        || program.structs.iter().any(|s| {
            s.defaults
                .iter()
                .any(|d| d.as_ref().is_some_and(expr_has_control))
        })
}

pub fn desugar_control_exprs(program: &mut Program) -> Result<(), String> {
    let sites = scan(program, None)?;
    crate::defaults::prepare(program)?;
    if sites.has_try {
        return Ok(());
    }
    desugar(program, &[])
}

pub fn desugar_with_try(
    program: &mut Program,
    expansions: &[HashMap<Span, TryExpansion>],
) -> Result<(), String> {
    scan(program, Some(expansions))?;
    desugar(program, expansions)
}

fn desugar(program: &mut Program, expansions: &[Expansions]) -> Result<(), String> {
    if !program_has_control_exprs(program) {
        return Ok(());
    }
    let place_map = ParamPlaceMap::from_program(program);
    let items = collect_ident_names_items(program);
    for (ordinal, f) in program.functions.iter_mut().enumerate() {
        if !f.is_proof() && stmts_have_control(&f.body) {
            let mut used = HashSet::new();
            collect_ident_names_fn(f, &mut used);
            let mut var_tys = LocalTypes::default();
            for p in &f.params {
                bind_ty(&mut var_tys, &p.name, Some(p.ty.clone()));
            }
            let copy_tps: HashSet<String> = f
                .type_bounds
                .iter()
                .filter(|(_, bs)| {
                    bs.iter()
                        .filter_map(Bound::interface)
                        .any(|b| b.iface == "Copy")
                })
                .map(|(tp, _)| tp.clone())
                .collect();
            let mut d = ControlDesugar::new(
                expansions.get(ordinal).filter(|m| !m.is_empty()),
                &place_map,
                &items,
                used,
                copy_tps,
                var_tys,
            );
            f.body = d.desugar_stmts(std::mem::take(&mut f.body))?;
        }
    }
    for dcl in &mut program.drops {
        if stmts_have_control(&dcl.body) {
            let mut used = HashSet::new();
            collect_ident_names_drop(dcl, &mut used);
            let mut var_tys = LocalTypes::default();
            bind_ty(&mut var_tys, &dcl.self_name, Some(drop_self_ty(dcl)));
            let mut d =
                ControlDesugar::new(None, &place_map, &items, used, HashSet::new(), var_tys);
            dcl.body = d.desugar_stmts(std::mem::take(&mut dcl.body))?;
        }
    }
    Ok(())
}

#[derive(Clone, Default)]
struct LocalTypes {
    bindings: HashMap<String, LocalType>,
    views: HashSet<String>,
    indexed_loans: BTreeMap<String, projected_write::IndexLoan>,
    forbidden: HashSet<String>,
    proof: bool,
}

impl LocalTypes {
    fn in_proof(&self) -> Self {
        Self {
            proof: true,
            ..self.clone()
        }
    }

    fn insert(&mut self, name: String, ty: LocalType) {
        self.forbidden.remove(&name);
        self.views.remove(&name);
        self.indexed_loans
            .retain(|alias, loan| alias != &name && loan.owner != name);
        self.bindings.insert(name, ty);
    }

    fn view_of(&self, place: &Expr) -> bool {
        place_root_name(place).is_some_and(|root| self.views.contains(root))
    }

    fn get(&self, name: &str) -> Option<&LocalType> {
        self.bindings.get(name)
    }

    fn contains_key(&self, name: &str) -> bool {
        self.bindings.contains_key(name)
    }
}

#[derive(Clone)]
enum LocalType {
    Value(Type),
    Constant(Type),
    Callback {
        inputs: Vec<Option<Type>>,
        result: Option<Type>,
    },
}

fn receiver_or_intrinsic(callee: &str) -> Option<(&str, &str)> {
    callee.split_once('.')
}

fn take_expr(expr: &mut Expr) -> Expr {
    Expr {
        kind: std::mem::replace(&mut expr.kind, ExprKind::Unit),
        span: expr.span,
    }
}

fn bind_ty(env: &mut LocalTypes, name: &str, ty: Option<Type>) {
    env.insert(
        name.to_string(),
        LocalType::Value(ty.unwrap_or(Type::Infer)),
    );
}

fn known_ty<'e>(env: &'e LocalTypes, name: &str) -> Option<&'e Type> {
    match env.get(name)? {
        LocalType::Value(ty) | LocalType::Constant(ty) if *ty != Type::Infer => Some(ty),
        _ => None,
    }
}

fn drop_self_ty(d: &DropDecl) -> Type {
    if d.type_params.is_empty() {
        Type::Struct(d.type_name.clone())
    } else {
        Type::Generic {
            name: d.type_name.clone(),
            args: d.type_params.iter().cloned().map(Type::TypeParam).collect(),
        }
    }
}

pub fn resolve_names_and_defaults(program: &mut Program) -> Result<(), String> {
    resolve(program).map(|_| ())
}

fn resolve(program: &mut Program) -> Result<bool, String> {
    let sites = scan(program, None)?;
    if sites.needs_surface {
        stored::promote(program, &sites.storage)?;
        SurfaceResolver::new(program).resolve_program(program)?;
    }
    sites.declare(program);
    crate::proof::inherit_key_laws(program);
    crate::defaults::prepare(program)?;
    Ok(sites.has_try)
}

pub fn resolve_surface(program: &mut Program) -> Result<(), String> {
    if resolve(program)? {
        return Ok(());
    }
    desugar(program, &[])
}
