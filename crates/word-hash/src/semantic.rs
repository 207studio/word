use crate::canon::{hash_opt_str, hash_type};
use crate::contract::{fn_body_hash, proof_contract};
use crate::expand::Closure;
use crate::refs::{collect_fn_sig_refs, SymbolRefs};
use crate::{DomainHasher, ProgramIndex};
use std::collections::{BTreeSet, HashMap};
use word_ast::{is_closure_body_name, is_static_instance_name, FnDecl};
use word_hir::{
    canonical_key, DefId, DefTable, HirCallTarget, HirExpr, HirExprKind, HirLocal, HirTy,
    HirVarRef, LocalId,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum DependencyKind {
    Contract = 1,
    Summary,
    TypeLayout,
    ConstValue,
    Model,
    Alias,
    ImplSet,
    Default,
    TemplateBody,
    Drop,
    EffectPolicy,
    TargetSource,
    Builtin,
    ClosureBody,
    DependencyAbi,
}

impl DomainHasher {
    pub fn write_dependency(&mut self, kind: DependencyKind) {
        self.write_tag("Dependency");
        self.write_u64(kind as u64);
    }
}

pub fn proof_name(key: &str) -> std::borrow::Cow<'_, str> {
    let (prefix, name) = key.split_at(key.rfind("::").map_or(0, |i| i + 2));
    if is_closure_body_name(name) {
        format!("{prefix}$closure").into()
    } else if is_static_instance_name(name) {
        format!("{}$mono", &key[..key.len() - 20]).into()
    } else {
        key.into()
    }
}

pub fn proof_summary(summary: &word_hir::FnSummary) -> Vec<u8> {
    let name = proof_name(&summary.canonical_key);
    if name == summary.canonical_key && summary.scc_members.iter().all(|k| proof_name(k) == *k) {
        return summary.canonical_bytes();
    }
    let mut normalized = summary.clone();
    normalized.canonical_key = name.into_owned();
    normalized.scc_members = summary
        .scc_members
        .iter()
        .map(|s| proof_name(s).into_owned())
        .collect();
    if normalized.scc_members.len() != summary.scc_members.len() {
        return summary.canonical_bytes();
    }
    normalized.canonical_bytes()
}

#[derive(Default)]
pub(crate) struct ProofNames(HashMap<String, usize>);

impl ProofNames {
    pub(crate) fn register(&mut self, key: &str) {
        let name = crate::index::last_segment(key);
        if is_static_instance_name(name) || is_closure_body_name(name) {
            let next = self.0.len();
            self.0.entry(name.to_owned()).or_insert(next);
        }
    }

    pub(crate) fn get<'a>(&self, key: &'a str) -> std::borrow::Cow<'a, str> {
        match self.0.get(crate::index::last_segment(key)) {
            Some(slot) => format!("{}_{slot}", proof_name(key)).into(),
            None => key.into(),
        }
    }
}

pub struct ProofBody<'a> {
    defs: &'a DefTable,
    locals: HashMap<LocalId, usize>,
    body: DomainHasher,
    refs: SymbolRefs,
    contract: String,
    complete: bool,
}

pub struct ProofInputs {
    names: ProofNames,
    pub body: String,
    pub contract: String,
    pub dependencies: String,
    pub calls: BTreeSet<String>,
    pub owners: BTreeSet<String>,
    pub complete: bool,
}

impl ProofInputs {
    pub fn ordered<'a>(
        &self,
        keys: &'a BTreeSet<String>,
    ) -> Vec<(std::borrow::Cow<'a, str>, &'a String)> {
        let mut ordered: Vec<_> = keys.iter().map(|k| (self.names.get(k), k)).collect();
        ordered.sort_unstable();
        ordered
    }
}

impl<'a> ProofBody<'a> {
    pub fn new(f: &FnDecl, origin: Option<&str>, defs: &'a DefTable) -> Self {
        let mut refs = SymbolRefs::default();
        let closure = is_closure_body_name(&f.name);
        if !closure {
            refs.names = Some(ProofNames::default());
        }
        collect_fn_sig_refs(f, &mut refs);
        refs.owners.insert(f.crate_name.clone());
        if let Some(owner) = &f.method_of {
            refs.types.insert(owner.clone());
        }
        let contract = proof_contract(f, origin, &mut refs);
        let mut body = DomainHasher::new("WORD_HIR_3");
        body.write_tag("InstanceKey");
        body.write_str(&f.crate_name);
        body.write_str(&proof_name(&f.name));
        hash_opt_str(&mut body, f.method_of.as_deref());
        hash_opt_str(&mut body, origin.map(proof_name).as_deref());
        body.write_str(&contract);
        body.write_str(&fn_body_hash(f, &mut refs));
        Self {
            defs,
            locals: HashMap::new(),
            body,
            refs,
            contract,
            complete: true,
        }
    }

    pub fn locals(&mut self, locals: &[HirLocal]) {
        self.body.write_u64(locals.len() as u64);
        let mut names = HashMap::new();
        for (i, local) in locals.iter().enumerate() {
            let first = names.entry(local.name.as_str()).or_insert(i);
            self.body.write_u64(*first as u64);
            self.locals.insert(local.id, i);
            self.ty(&local.ty);
        }
    }

    fn definition(&mut self, id: DefId, callable: bool) -> String {
        let d = self.defs.get(id);
        self.refs.owners.insert(d.crate_name.clone());
        self.body.write_tag("DefKey");
        self.body.write_u64(d.kind as u64);
        self.body.write_str(&d.crate_name);
        if callable {
            self.refs.write_callee(&mut self.body, &d.name);
        } else {
            self.body.write_str(&d.name);
        }
        self.body.write_bool(d.vis.is_pub());
        canonical_key(&d.crate_name, &d.name)
    }

    fn types(&mut self, args: &[HirTy]) {
        self.body.write_u64(args.len() as u64);
        for ty in args {
            self.ty(ty);
        }
    }

    pub fn ty(&mut self, ty: &HirTy) {
        self.body.write_tag("TypeKey");
        match ty {
            HirTy::Array(element, length) => {
                self.body.write_tag("array");
                self.body.write_u64(*length as u64);
                self.ty(element);
            }
            HirTy::Slice(element) => {
                self.body.write_tag("slice");
                self.ty(element);
            }
            HirTy::Struct(id, args) | HirTy::Enum(id, args) => {
                let key = self.definition(*id, false);
                self.refs.types.insert(key);
                self.types(args);
            }
            HirTy::Resource { def, state } => {
                let key = self.definition(*def, false);
                self.refs.resources.insert(key);
                self.body.write_str(state);
            }
            HirTy::Unknown(name) => {
                self.body.write_tag("unknown");
                self.body.write_str(name);
            }
            _ => hash_type(&mut self.body, &ty.to_ast(self.defs)),
        }
    }

    fn local(&mut self, id: LocalId) {
        let next = self.locals.len();
        let ordinal = self.locals.entry(id).or_insert(next);
        self.body.write_u64(*ordinal as u64);
    }

    pub fn expression(&mut self, expr: &HirExpr) {
        self.body.write_tag("expression");
        self.ty(&expr.ty);
        match &expr.kind {
            HirExprKind::Var {
                res: HirVarRef::Const(id),
                ..
            } => {
                let key = self.definition(*id, false);
                self.refs.explicit_consts.insert(key);
            }
            HirExprKind::Var {
                res: HirVarRef::Local(id),
                ..
            } => {
                self.body.write_tag("local");
                self.local(*id);
            }
            HirExprKind::Closure { plan, .. } => {
                self.body.write_dependency(DependencyKind::ClosureBody);
                crate::proof::hash_plan(&mut self.body, plan, &mut self.refs, |root| {
                    let next = self.locals.len();
                    *self.locals.entry(root).or_insert(next) as u64
                });
            }
            HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                match target {
                    HirCallTarget::Direct(id, args) => {
                        self.body.write_dependency(DependencyKind::Contract);
                        let key = self.definition(*id, true);
                        self.refs.callees.insert(key);
                        self.types(args);
                    }
                    HirCallTarget::Iface {
                        iface,
                        method_name,
                        type_args,
                    } => {
                        self.body.write_dependency(DependencyKind::ImplSet);
                        let key = self.definition(*iface, false);
                        self.refs.ifaces.insert(key);
                        self.body.write_str(method_name);
                        self.types(type_args);
                    }
                    HirCallTarget::Static(id) => {
                        self.body.write_tag("static");
                        self.local(*id);
                    }
                    HirCallTarget::Intrinsic(kind, name, args) => {
                        self.body.write_dependency(DependencyKind::Builtin);
                        self.body.write_u64(*kind as u64);
                        self.body.write_str(name);
                        self.types(args);
                    }
                    HirCallTarget::Unresolved(name, args) => {
                        self.body.write_tag("unresolved");
                        self.body.write_str(name);
                        self.types(args);
                        self.complete = false;
                    }
                }
            }
            _ => {}
        }
    }
}

impl ProgramIndex<'_> {
    pub fn proof_inputs(&self, mut unit: ProofBody<'_>, edges: &BTreeSet<String>) -> ProofInputs {
        unit.refs.callees.extend(edges.iter().cloned());
        if let Some(names) = &mut unit.refs.names {
            for key in edges {
                names.register(key);
            }
        }
        let mut dependencies = DomainHasher::new("WORD_DEPENDENCIES_3");
        self.expand_and_hash(&mut dependencies, &mut unit.refs, Closure::Verified);
        let mut calls = edges.clone();
        for callee in &unit.refs.callees {
            if let Some(matches) = self.fn_by_name.get(callee) {
                calls.extend(
                    matches
                        .iter()
                        .map(|(f, _)| canonical_key(&f.crate_name, &f.name)),
                );
            }
        }
        ProofInputs {
            names: unit.refs.names.unwrap_or_default(),
            body: unit.body.finish_hex(),
            contract: unit.contract,
            dependencies: dependencies.finish_hex(),
            calls,
            owners: unit.refs.owners,
            complete: unit.complete,
        }
    }
}
