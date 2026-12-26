use crate::canon::{hash_opt_str, hash_type};
use crate::contract::{contract_hash_with_origin, fn_body_hash};
use crate::expand::Closure;
use crate::refs::{collect_fn_sig_refs, SymbolRefs};
use crate::{DomainHasher, ProgramIndex};
use std::collections::{BTreeSet, HashMap};
use word_ast::FnDecl;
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

pub struct ProofBody<'a> {
    defs: &'a DefTable,
    locals: HashMap<LocalId, usize>,
    body: DomainHasher,
    refs: SymbolRefs,
    contract: String,
    complete: bool,
}

pub struct ProofInputs {
    pub body: String,
    pub contract: String,
    pub dependencies: String,
    pub calls: BTreeSet<String>,
    pub owners: BTreeSet<String>,
    pub complete: bool,
}

impl<'a> ProofBody<'a> {
    pub fn new(f: &FnDecl, origin: Option<&str>, defs: &'a DefTable) -> Self {
        let mut refs = SymbolRefs::default();
        collect_fn_sig_refs(f, &mut refs);
        refs.owners.insert(f.crate_name.clone());
        if let Some(owner) = &f.method_of {
            refs.types.insert(owner.clone());
        }
        let contract = contract_hash_with_origin(f, origin);
        let mut body = DomainHasher::new("WORD_HIR_3");
        body.write_tag("InstanceKey");
        body.write_str(&f.crate_name);
        body.write_str(&f.name);
        hash_opt_str(&mut body, f.method_of.as_deref());
        hash_opt_str(&mut body, origin);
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

    fn definition(&mut self, id: DefId) -> String {
        let d = self.defs.get(id);
        self.refs.owners.insert(d.crate_name.clone());
        self.body.write_tag("DefKey");
        self.body.write_u64(d.kind as u64);
        self.body.write_str(&d.crate_name);
        self.body.write_str(&d.name);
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
                let key = self.definition(*id);
                self.refs.types.insert(key);
                self.types(args);
            }
            HirTy::Resource { def, state } => {
                let key = self.definition(*def);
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
                let key = self.definition(*id);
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
                        let key = self.definition(*id);
                        self.refs.callees.insert(key);
                        self.types(args);
                    }
                    HirCallTarget::Iface {
                        iface,
                        method_name,
                        type_args,
                    } => {
                        self.body.write_dependency(DependencyKind::ImplSet);
                        let key = self.definition(*iface);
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
            body: unit.body.finish_hex(),
            contract: unit.contract,
            dependencies: dependencies.finish_hex(),
            calls,
            owners: unit.refs.owners,
            complete: unit.complete,
        }
    }
}
