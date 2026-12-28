use std::collections::{BTreeMap, HashMap};

use word_ast::ast::*;

use super::{
    bind_ty, drop_self_ty, parse_impl_owner, strip_module_path, strip_qualifier, FnSigInfo,
    MethodImpl, SurfaceResolver,
};

impl SurfaceResolver {
    pub(super) fn new(program: &Program) -> Self {
        let mut structs = BTreeMap::new();
        for s in &program.structs {
            structs.insert(s.name.clone(), s.clone());
        }
        let mut enums = BTreeMap::new();
        for e in &program.enums {
            enums.insert(e.name.clone(), e.clone());
        }
        let mut ifaces = BTreeMap::new();
        for iface in &program.ifaces {
            ifaces.insert(iface.name.clone(), iface.clone());
            let short = strip_qualifier(&iface.name).to_string();
            if short != iface.name {
                ifaces.entry(short).or_insert_with(|| iface.clone());
            }
        }
        let mut fn_sigs = HashMap::new();
        let mut methods: HashMap<String, Vec<MethodImpl>> = HashMap::new();
        let mut free_fns: HashMap<String, Vec<String>> = HashMap::new();
        for f in &program.functions {
            let sig = FnSigInfo {
                is_proof: f.is_proof(),
                constrained: f.is_extern_c
                    || !f.requires.is_empty()
                    || f.params.iter().any(|p| p.refinement.is_some()),
                effects: f.effects.clone(),
                type_params: f.type_params.clone(),
                type_bounds: f.type_bounds.clone(),
                param_tys: f.params.iter().map(|p| p.ty.clone()).collect(),
                param_modes: f.params.iter().map(|p| p.ownership).collect(),
                ret_mode: f.ret_ownership,
                ret_ty: f.ret_ty.clone(),
                crate_name: f.crate_name.clone(),
                is_pub: f.is_pub,
            };
            fn_sigs.insert(f.name.clone(), sig);
            if let (Some(ref owner), Some(ref mname)) = (&f.method_of, &f.method_name) {
                let impls = methods.entry(mname.clone()).or_default();
                if !impls.iter().any(|m| m.fname == f.name) {
                    impls.push(MethodImpl {
                        owner: parse_impl_owner(owner, &f.type_params),
                        fname: f.name.clone(),
                    });
                }
            } else {
                free_fns
                    .entry(f.name.clone())
                    .or_default()
                    .push(f.name.clone());
                let short = strip_module_path(&f.name).to_string();
                if short != f.name {
                    free_fns.entry(short).or_default().push(f.name.clone());
                }
            }
        }
        for e in &program.extern_fns {
            fn_sigs.insert(
                e.name.clone(),
                FnSigInfo {
                    is_proof: false,
                    constrained: true,
                    effects: e.effects.clone(),
                    type_params: Vec::new(),
                    type_bounds: Vec::new(),
                    param_tys: e.params.iter().map(|p| p.ty.clone()).collect(),
                    param_modes: e.params.iter().map(|p| p.ownership).collect(),
                    ret_mode: Ownership::Copy,
                    ret_ty: e.ret_ty.clone(),
                    crate_name: e.crate_name.clone(),
                    is_pub: e.is_pub,
                },
            );
            free_fns
                .entry(e.name.clone())
                .or_default()
                .push(e.name.clone());
        }
        let mut consts = super::LocalTypes::default();
        for c in &program.consts {
            consts.insert(c.name.clone(), super::LocalType::Constant(c.ty.clone()));
        }
        Self {
            drops: DropInfo::new(program),
            static_calls: None,
            stored: Default::default(),
            setters: Default::default(),
            structs,
            enums,
            ifaces,
            fn_sigs,
            methods,
            free_fns,
            consts,
        }
    }

    pub(super) fn resolve_program(&self, program: &mut Program) -> Result<(), String> {
        let no_bounds: HashMap<String, Vec<Bound>> = HashMap::new();
        for c in &mut program.consts {
            self.resolve_expr(
                &mut c.value,
                Some(&c.ty),
                &c.ty,
                &self.consts,
                &no_bounds,
                &c.crate_name,
            )?;
        }
        for s in &mut program.structs {
            let mut env = self.consts.in_proof();
            for (fname, fty) in &s.fields {
                bind_ty(&mut env, fname, Some(fty.clone()));
            }
            for m in &s.models {
                bind_ty(&mut env, &m.name, Some(m.ty.clone()));
            }
            for (i, def_opt) in s.defaults.iter_mut().enumerate() {
                if let Some(def_expr) = def_opt {
                    let fty = s.fields.get(i).map(|(_, t)| t);
                    self.resolve_expr(
                        def_expr,
                        fty,
                        fty.unwrap_or(&Type::Unit),
                        &self.consts,
                        &no_bounds,
                        &s.crate_name,
                    )?;
                }
            }
            for inv in s.field_ranges.iter_mut().flatten().chain(&mut s.invariants) {
                self.resolve_expr(
                    inv,
                    Some(&Type::Bool),
                    &Type::Bool,
                    &env,
                    &no_bounds,
                    &s.crate_name,
                )?;
            }
            for m in &mut s.models {
                self.resolve_expr(
                    &mut m.expr,
                    Some(&m.ty),
                    &m.ty,
                    &env,
                    &no_bounds,
                    &s.crate_name,
                )?;
            }
        }
        for iface in &mut program.ifaces {
            for m in &mut iface.methods {
                let mut env = self.consts.in_proof();
                let mut has_v_param = false;
                for p in &m.params {
                    if p.name == "v" {
                        has_v_param = true;
                    }
                    bind_ty(&mut env, &p.name, Some(p.ty.clone()));
                }
                for p in &mut m.params {
                    if let Some(ref mut pref) = p.refinement {
                        let mut p_env = env.clone();
                        bind_ty(&mut p_env, "v", Some(p.ty.clone()));
                        self.resolve_expr(
                            pref,
                            Some(&Type::Bool),
                            &m.ret_ty,
                            &p_env,
                            &no_bounds,
                            &iface.crate_name,
                        )?;
                    }
                }
                for r in &mut m.requires {
                    self.resolve_expr(
                        r,
                        Some(&Type::Bool),
                        &m.ret_ty,
                        &env,
                        &no_bounds,
                        &iface.crate_name,
                    )?;
                }
                let mut ens_env = env.clone();
                bind_ty(&mut ens_env, "ret", Some(m.ret_ty.clone()));
                if !has_v_param {
                    bind_ty(&mut ens_env, "v", Some(m.ret_ty.clone()));
                }
                for e in &mut m.ensures {
                    self.resolve_expr(
                        e,
                        Some(&Type::Bool),
                        &m.ret_ty,
                        &ens_env,
                        &no_bounds,
                        &iface.crate_name,
                    )?;
                }
                let mut rr_env = env.clone();
                bind_ty(&mut rr_env, "ret", Some(m.ret_ty.clone()));
                bind_ty(&mut rr_env, "v", Some(m.ret_ty.clone()));
                if let Some(ref mut rr) = m.ret_refinement {
                    self.resolve_expr(
                        rr,
                        Some(&Type::Bool),
                        &m.ret_ty,
                        &rr_env,
                        &no_bounds,
                        &iface.crate_name,
                    )?;
                }
                if let Some(ref mut dec) = m.decreases {
                    self.resolve_expr(dec, None, &m.ret_ty, &env, &no_bounds, &iface.crate_name)?;
                }
            }
        }
        for f in &mut program.functions {
            self.resolve_function(f)?;
        }
        for d in &mut program.drops {
            let mut env = self.consts.clone();
            bind_ty(&mut env, &d.self_name, Some(drop_self_ty(d)));
            self.resolve_stmts(
                &mut d.body,
                &mut env,
                &no_bounds,
                &Type::Unit,
                &d.crate_name,
            )?;
        }
        loop {
            let next = self.stored.borrow_mut().pending.pop_first();
            let Some((name, (source, params))) = next else {
                break;
            };
            let original = program.functions.iter().find(|f| f.name == source).unwrap();
            let mut f = super::stored::adapter(original, name, &params);
            self.resolve_function(&mut f)?;
            program.functions.push(f);
        }
        program.functions.extend(self.setters.take());
        self.stored.take().emit(program)
    }

    fn resolve_function(&self, f: &mut FnDecl) -> Result<(), String> {
        let mut env = self.consts.in_proof();
        let mut has_v_param = false;
        for p in &f.params {
            if p.name == "v" {
                has_v_param = true;
            }
            bind_ty(&mut env, &p.name, Some(p.ty.clone()));
            if p.ownership == Ownership::View {
                env.views.insert(p.name.clone());
            }
        }
        let mut bounds_map: HashMap<String, Vec<Bound>> = HashMap::new();
        for tp in &f.type_params {
            bounds_map.entry(tp.clone()).or_default();
        }
        for (tp, bs) in &f.type_bounds {
            bounds_map.entry(tp.clone()).or_default().extend(bs.clone());
        }
        for p in &mut f.params {
            if let Type::TypeParam(tp) = &p.ty {
                if let Some(sig) = bounds_map
                    .get(tp)
                    .and_then(|bs| super::resolve_calls::unique_callable(bs))
                {
                    env.insert(
                        p.name.clone(),
                        super::LocalType::Callback {
                            inputs: sig.inputs.iter().map(|p| Some(p.ty.clone())).collect(),
                            result: Some(sig.result.ty.clone()),
                        },
                    );
                }
            }
            if let Some(ref mut pref) = p.refinement {
                let mut p_env = env.clone();
                bind_ty(&mut p_env, "v", Some(p.ty.clone()));
                self.resolve_expr(
                    pref,
                    Some(&Type::Bool),
                    &f.ret_ty,
                    &p_env,
                    &bounds_map,
                    &f.crate_name,
                )?;
            }
        }
        for r in &mut f.requires {
            self.resolve_expr(
                r,
                Some(&Type::Bool),
                &f.ret_ty,
                &env,
                &bounds_map,
                &f.crate_name,
            )?;
        }
        let mut ens_env = env.clone();
        bind_ty(&mut ens_env, "ret", Some(f.ret_ty.clone()));
        if !has_v_param {
            bind_ty(&mut ens_env, "v", Some(f.ret_ty.clone()));
        }
        for e in &mut f.ensures {
            self.resolve_expr(
                e,
                Some(&Type::Bool),
                &f.ret_ty,
                &ens_env,
                &bounds_map,
                &f.crate_name,
            )?;
        }
        let mut rr_env = env.clone();
        bind_ty(&mut rr_env, "ret", Some(f.ret_ty.clone()));
        bind_ty(&mut rr_env, "v", Some(f.ret_ty.clone()));
        if let Some(ref mut rr) = f.ret_refinement {
            self.resolve_expr(
                rr,
                Some(&Type::Bool),
                &f.ret_ty,
                &rr_env,
                &bounds_map,
                &f.crate_name,
            )?;
        }
        if let Some(ref mut dec) = f.decreases {
            self.resolve_expr(dec, None, &f.ret_ty, &env, &bounds_map, &f.crate_name)?;
        }
        env.proof = f.is_proof();
        self.resolve_stmts(&mut f.body, &mut env, &bounds_map, &f.ret_ty, &f.crate_name)?;
        Ok(())
    }
}
