use std::collections::HashMap;

use word_ast::ast::{
    builtin_os_resources, builtin_os_result_enums, ExprKind, IfaceMethodDecl, Program, Span, Type,
};

use crate::const_eval::ConstTable;
use crate::hir::{
    HirDrop, HirEnum, HirError, HirExternFn, HirFn, HirIface, HirIfaceMethod, HirModel,
    HirResource, HirStruct, HirVariant,
};
use crate::ids::{builtin_thread_resource, DefId, DefKind, DefTable};
use crate::ty::HirTy;
use crate::typeck;

use super::env::{Env, Method, Sig};
use super::{Builder, Contracts, Owner};

struct TypeSite<'a> {
    crate_name: &'a str,
    owner: &'a str,
    type_params: &'a [String],
    span: Span,
}

impl<'p> Env<'p> {
    fn declared_ty(&self, ty: &Type, site: &TypeSite<'_>, errors: &mut Vec<HirError>) -> HirTy {
        self.resolve(ty, site.crate_name, site.type_params)
            .unwrap_or_else(|message| {
                errors.push(HirError {
                    code: "E_HIR_TYPE",
                    owner_crate: site.crate_name.to_string(),
                    function: site.owner.to_string(),
                    span: site.span,
                    message,
                });
                typeck::unknown(ty.display())
            })
    }

    pub(super) fn declare(
        program: &'p Program,
        defs: DefTable,
        consts: ConstTable,
        errors: &mut Vec<HirError>,
    ) -> Self {
        let mut env = Env {
            proof_calls: Default::default(),
            tries: Default::default(),
            refinements: Default::default(),
            program,
            defs,
            consts,
            structs: Vec::new(),
            enums: Vec::new(),
            resources: Vec::new(),
            sigs: HashMap::new(),
            const_types: HashMap::new(),
            methods: HashMap::new(),
            ifaces: HashMap::new(),
        };
        env.structs = env.declare_structs(errors);
        env.enums = env.declare_enums(errors);
        env.resources = env.declare_resources();
        for (c, id) in program
            .consts
            .iter()
            .zip(env.defs.ids_of_kind(DefKind::Const))
        {
            let is_str = matches!(c.value.kind, ExprKind::Str(_));
            let ty = env.const_type(id, &c.ty, is_str);
            env.const_types.insert(id, ty);
        }
        for (i, id) in program
            .ifaces
            .iter()
            .zip(env.defs.ids_of_kind(DefKind::Iface))
        {
            env.ifaces.insert(id, i);
        }
        env
    }

    fn drop_of(&self, crate_name: &str, name: &str) -> Option<DefId> {
        self.defs.lookup(DefKind::Drop, crate_name, name)
    }

    fn declare_structs(&self, errors: &mut Vec<HirError>) -> Vec<HirStruct> {
        self.program
            .structs
            .iter()
            .zip(self.defs.ids_of_kind(DefKind::Struct))
            .map(|(s, def)| {
                let site = TypeSite {
                    crate_name: &s.crate_name,
                    owner: &s.name,
                    type_params: &s.type_params,
                    span: s.span,
                };
                HirStruct {
                    view_fields: s.view_fields.clone(),
                    def,
                    name: s.name.clone(),
                    crate_name: s.crate_name.clone(),
                    type_params: s.type_params.clone(),
                    fields: s
                        .fields
                        .iter()
                        .map(|(n, t)| (n.clone(), self.declared_ty(t, &site, errors)))
                        .collect(),
                    drop: self.drop_of(&s.crate_name, &s.name),
                    models: s
                        .models
                        .iter()
                        .map(|m| HirModel {
                            is_ghost: m.is_ghost,
                            is_key: m.is_key,
                            name: m.name.clone(),
                            ty: self
                                .resolve_spec(&m.ty, site.crate_name, site.type_params)
                                .unwrap_or_else(typeck::unknown),
                            expr: None,
                            span: m.span,
                        })
                        .collect(),
                    invariants: Vec::new(),
                    defaults: Vec::new(),
                    field_ranges: Vec::new(),
                    locals: Vec::new(),
                }
            })
            .collect()
    }

    fn declare_enums(&self, errors: &mut Vec<HirError>) -> Vec<HirEnum> {
        let builtins = builtin_os_result_enums();
        let program = self.program;
        let declared = program.enums.iter().chain(
            builtins
                .iter()
                .filter(|b| !DefTable::declares_type(program, &b.name)),
        );
        declared
            .zip(self.defs.ids_of_kind(DefKind::Enum))
            .map(|(e, def)| {
                let site = TypeSite {
                    crate_name: &e.crate_name,
                    owner: &e.name,
                    type_params: &e.type_params,
                    span: e.span,
                };
                HirEnum {
                    def,
                    name: e.name.clone(),
                    crate_name: e.crate_name.clone(),
                    type_params: e.type_params.clone(),
                    variants: e
                        .variants
                        .iter()
                        .map(|v| HirVariant {
                            name: v.name.clone(),
                            discriminant: v.discriminant,
                            payload: v
                                .payload
                                .as_ref()
                                .map(|t| self.declared_ty(t, &site, errors)),
                        })
                        .collect(),
                    drop: self.drop_of(&e.crate_name, &e.name),
                }
            })
            .collect()
    }

    fn declare_resources(&self) -> Vec<HirResource> {
        let mut builtins = builtin_os_resources();
        builtins.push(builtin_thread_resource());
        let program = self.program;
        program
            .resources
            .iter()
            .chain(
                builtins
                    .iter()
                    .filter(|b| !DefTable::declares_type(program, &b.name)),
            )
            .zip(self.defs.ids_of_kind(DefKind::Resource))
            .map(|(r, def)| HirResource {
                def,
                name: r.name.clone(),
                crate_name: r.crate_name.clone(),
                states: r.states.clone(),
            })
            .collect()
    }

    pub(super) fn declare_functions(&mut self, errors: &mut Vec<HirError>) -> Vec<HirExternFn> {
        let program = self.program;
        for (f, id) in program
            .functions
            .iter()
            .zip(self.defs.ids_of_kind(DefKind::Fn))
        {
            let site = TypeSite {
                crate_name: &f.crate_name,
                owner: &f.name,
                type_params: &f.type_params,
                span: f.span,
            };
            let resolve = |ty: &Type| {
                if f.is_proof() {
                    self.resolve_spec(ty, site.crate_name, site.type_params)
                        .unwrap_or_else(typeck::unknown)
                } else {
                    self.declared_ty(ty, &site, &mut Vec::new())
                }
            };
            let sig = Sig {
                source_params: &f.params,
                effects: &f.effects,
                decl: Some(f),
                type_params: f.type_params.clone(),
                params: f.params.iter().map(|p| resolve(&p.ty)).collect(),
                ret: resolve(&f.ret_ty),
            };
            self.sigs.insert(id, sig);
            if let (Some(owner), Some(name)) = (&f.method_of, &f.method_name) {
                self.methods.entry(name.as_str()).or_default().push(Method {
                    def: id,
                    owner: owner.clone(),
                });
            }
        }
        let mut externs = Vec::with_capacity(program.extern_fns.len());
        for (f, def) in program
            .extern_fns
            .iter()
            .zip(self.defs.ids_of_kind(DefKind::ExternFn))
        {
            let mut b = Builder::new(
                self,
                Owner {
                    def,
                    crate_name: &f.crate_name,
                    function: &f.name,
                    type_params: &[],
                    bounds: &[],
                },
            );
            let params = b.params(&f.params);
            b.ret_ty = b.ty(&f.ret_ty, f.span);
            let contracts = b.contracts(Contracts {
                requires: &f.requires,
                ensures: &f.ensures,
                decreases: None,
                ret_refinement: None,
            });
            errors.append(&mut b.errors);
            let ret_ty = b.ret_ty;
            let locals = b.locals.finish();
            let sig = Sig {
                source_params: &f.params,
                effects: &f.effects,
                decl: None,
                type_params: Vec::new(),
                params: params.iter().map(|p| p.ty.clone()).collect(),
                ret: ret_ty.clone(),
            };
            self.sigs.insert(def, sig);
            externs.push(HirExternFn {
                def,
                name: f.name.clone(),
                crate_name: f.crate_name.clone(),
                params,
                ret_ty,
                requires: contracts.requires,
                ensures: contracts.ensures,
                locals,
            });
        }
        externs
    }

    fn struct_spec_instances(
        &self,
        fns: &[HirFn],
        ifaces: &[HirIface],
        drops: &[HirDrop],
    ) -> HashMap<DefId, Vec<typeck::Subst>> {
        let mut instances: HashMap<_, Vec<_>> = self
            .structs
            .iter()
            .zip(&self.program.structs)
            .filter(|(decl, s)| {
                !decl.type_params.is_empty() && (!s.invariants.is_empty() || !s.models.is_empty())
            })
            .map(|(decl, _)| (decl.def, Vec::new()))
            .collect();
        if instances.is_empty() {
            return instances;
        }
        let mut record = |ty: &HirTy| {
            let mut pending = vec![ty];
            while let Some(ty) = pending.pop() {
                match ty {
                    HirTy::Struct(id, args) => {
                        if let Some(found) = instances.get_mut(id) {
                            let params = &self.struct_of(*id).unwrap().type_params;
                            let subst = typeck::zip_subst(params, args);
                            if !found.contains(&subst) {
                                found.push(subst);
                            }
                        }
                        pending.extend(args);
                    }
                    HirTy::Enum(_, args) => pending.extend(args),
                    HirTy::Slice(t) | HirTy::Array(t, _) | HirTy::Seq(t) => pending.push(t),
                    HirTy::Map(k, v) => pending.extend([k.as_ref(), v.as_ref()]),
                    _ => {}
                }
            }
        };
        for sig in self.sigs.values() {
            sig.params.iter().for_each(&mut record);
            record(&sig.ret);
        }
        for s in &self.structs {
            s.fields.iter().for_each(|(_, t)| record(t));
            s.models.iter().for_each(|m| record(&m.ty));
        }
        for e in &self.enums {
            e.variants
                .iter()
                .filter_map(|v| v.payload.as_ref())
                .for_each(&mut record);
        }
        for method in ifaces.iter().flat_map(|i| &i.methods) {
            method.params.iter().for_each(|p| record(&p.ty));
            record(&method.ret_ty);
        }
        for f in fns {
            f.locals.iter().for_each(|l| record(&l.ty));
            f.visit_proof_expressions(|e| record(&e.ty));
        }
        for d in drops {
            d.locals.iter().for_each(|l| record(&l.ty));
            d.visit_proof_expressions(|e| record(&e.ty));
        }
        instances
    }

    pub(super) fn lower_struct_specs(
        &mut self,
        fns: &[HirFn],
        ifaces: &[HirIface],
        drops: &[HirDrop],
        errors: &mut Vec<HirError>,
    ) {
        let instances = self.struct_spec_instances(fns, ifaces, drops);
        let program = self.program;
        for (index, s) in program.structs.iter().enumerate() {
            if s.invariants.is_empty()
                && s.models.is_empty()
                && s.defaults.iter().all(Option::is_none)
                && s.field_ranges.iter().all(Option::is_none)
            {
                if let Some(out) = self.structs.get_mut(index) {
                    out.defaults = s.defaults.iter().map(|_| None).collect();
                    out.field_ranges = vec![None; s.field_ranges.len()];
                }
                continue;
            }
            let Some(decl) = self.structs.get(index) else {
                continue;
            };
            let mut b = Builder::new(
                self,
                Owner {
                    def: decl.def,
                    crate_name: &s.crate_name,
                    function: &s.name,
                    type_params: &s.type_params,
                    bounds: &[],
                },
            );
            if let Some(found) = instances.get(&decl.def) {
                b.privacy_instances = found;
            }
            let field_ids: Vec<_> = decl
                .fields
                .iter()
                .map(|(name, _)| b.locals.reserve(name, s.span))
                .collect();
            let defaults: Vec<_> = s
                .defaults
                .iter()
                .zip(&decl.fields)
                .map(|(d, (_, ty))| d.as_ref().map(|d| b.expr(d, Some(ty))))
                .collect();
            let mut field_ranges = vec![None; s.field_ranges.len()];
            for (i, (id, (_, ty))) in field_ids.into_iter().zip(&decl.fields).enumerate() {
                b.locals.bind(id, ty.clone());
                if let Some(Some(pred)) = s.field_ranges.get(i) {
                    field_ranges[i] = Some(b.refined(pred, super::Subject::Binding(id), ty));
                }
            }
            b.enter_proof();
            let mut keys = decl.models.iter().filter(|m| m.is_key);
            if let Some(key) = keys.next() {
                let scalar = |ty: &HirTy| typeck::is_integer(ty) || *ty == HirTy::Bool;
                let sequence = matches!(&key.ty, HirTy::Seq(t) if scalar(t));
                if let Some(extra) = keys.next() {
                    b.error("E_PROOF_TYPE", extra.span, "multiple key models".into());
                } else if key.is_ghost || !(sequence || scalar(&key.ty)) {
                    b.error(
                        "E_PROOF_TYPE",
                        key.span,
                        "key model must project an integer, bool, or Seq of integers or bool"
                            .into(),
                    );
                } else if sequence && s.collection_kind() != Some(word_ast::CollectionKind::Vector)
                {
                    b.error(
                        "E_PROOF_TYPE",
                        key.span,
                        "key model must be the only collection model".into(),
                    );
                }
            }
            let mut models = Vec::with_capacity(s.models.len());
            let mut source = s.models.iter();
            let computed = |m: &HirModel| !m.is_ghost && decl.type_params.is_empty();
            for group in decl.models.chunk_by(|a, b| computed(a) && computed(b)) {
                for hir in group {
                    if b.locals.lookup(&hir.name).is_some() {
                        b.error(
                            "E_PROOF_TYPE",
                            hir.span,
                            format!("duplicate model or field {}", hir.name),
                        );
                    }
                    if computed(hir) && s.mono_origin.is_some() {
                        b.check_spec_type(&hir.ty, hir.span, &s.instance_args);
                    } else {
                        b.check_ghost_type(&hir.ty, hir.span);
                    }
                    if computed(hir) {
                        b.locals.declare(&hir.name, hir.ty.clone(), hir.span);
                    }
                }
                for (hir, m) in group.iter().zip(&mut source) {
                    if hir.is_key && (typeck::is_integer(&hir.ty) || hir.ty == HirTy::Bool) {
                        let mut root = &m.expr;
                        while let ExprKind::FieldAccess(base, _) = &root.kind {
                            root = base;
                        }
                        if !matches!(&root.kind, ExprKind::Var(name) if s.fields.iter().any(|(n, _)| n == name))
                        {
                            b.error(
                                "E_PROOF_TYPE",
                                hir.span,
                                "scalar key must select a field".into(),
                            );
                        }
                    }
                    let value = b.expr(&m.expr, Some(&hir.ty));
                    b.require_type(&value, &hir.ty);
                    models.push(value);
                    if !computed(hir) {
                        b.locals.declare(&hir.name, hir.ty.clone(), hir.span);
                    }
                }
            }
            b.in_invariant = true;
            b.instances = b.privacy_instances;
            let invariants = s.invariants.iter().map(|e| b.condition(e)).collect();
            errors.append(&mut b.errors);
            let locals = b.locals.finish();
            if let Some(out) = self.structs.get_mut(index) {
                for (model, expr) in out.models.iter_mut().zip(models) {
                    model.expr = Some(expr);
                }
                out.defaults = defaults;
                out.field_ranges = field_ranges;
                out.invariants = invariants;
                out.locals = locals;
            }
        }
    }

    pub(super) fn lower_ifaces(&self, errors: &mut Vec<HirError>) -> Vec<HirIface> {
        let mut methods = self.defs.ids_of_kind(DefKind::IfaceMethod).into_iter();
        self.program
            .ifaces
            .iter()
            .zip(self.defs.ids_of_kind(DefKind::Iface))
            .map(|(i, def)| {
                let names: Vec<String> = std::iter::once("Self".to_string())
                    .chain(i.type_params.iter().cloned())
                    .collect();
                let owner = Owner {
                    def,
                    crate_name: &i.crate_name,
                    function: &i.name,
                    type_params: &names,
                    bounds: &[],
                };
                let instances: Vec<_> = self
                    .program
                    .iface_impls
                    .iter()
                    .filter(|imp| {
                        self.defs
                            .lookup(DefKind::Iface, &imp.crate_name, &imp.iface_name)
                            == Some(def)
                    })
                    .map(|imp| {
                        let args: Vec<_> = std::iter::once(&imp.target_ty)
                            .chain(&imp.iface_args)
                            .map(|ty| {
                                self.resolve(ty, &imp.crate_name, &imp.type_params)
                                    .unwrap_or_else(typeck::unknown)
                            })
                            .collect();
                        typeck::zip_subst(&names, &args)
                    })
                    .collect();
                HirIface {
                    def,
                    name: i.name.clone(),
                    crate_name: i.crate_name.clone(),
                    type_params: i.type_params.clone(),
                    methods: i
                        .methods
                        .iter()
                        .map(|m| {
                            let def = methods.next().expect("declared interface method");
                            self.lower_iface_method(m, Owner { def, ..owner }, &instances, errors)
                        })
                        .collect(),
                }
            })
            .collect()
    }

    fn lower_iface_method(
        &self,
        m: &IfaceMethodDecl,
        owner: Owner<'_>,
        instances: &[typeck::Subst],
        errors: &mut Vec<HirError>,
    ) -> HirIfaceMethod {
        let mut b = Builder::new(self, owner);
        b.instances = instances;
        b.privacy_instances = instances;
        let params = b.params(&m.params);
        b.ret_ty = b.ty(&m.ret_ty, m.span);
        let contracts = b.contracts(Contracts {
            requires: &m.requires,
            ensures: &m.ensures,
            decreases: m.decreases.as_ref(),
            ret_refinement: m.ret_refinement.as_ref(),
        });
        errors.append(&mut b.errors);
        HirIfaceMethod {
            def: owner.def,
            name: m.name.clone(),
            params,
            ret_ty: b.ret_ty,
            requires: contracts.requires,
            ensures: contracts.ensures,
            decreases: contracts.decreases,
            ret_refinement: contracts.ret_refinement,
            locals: b.locals.finish(),
            span: m.span,
        }
    }
}
