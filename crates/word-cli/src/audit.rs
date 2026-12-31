use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{self, ExprKind, Ownership, StmtKind, Type};
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::{CrateCapPolicy, EffectAuditReport};

use crate::json::{json_str, json_str_array};

const PLACEHOLDER: &str = "__any";

type Subst = BTreeMap<String, Type>;

pub fn declarations<'a>(
    ws: &ResolvedWorkspace,
    crates: impl IntoIterator<Item = &'a String>,
) -> ast::Program {
    let mut combined = ast::Program::default();
    for cname in crates {
        append(&mut combined, ws.crates[cname].resolved_program.clone());
    }
    combined
}

fn append(into: &mut ast::Program, from: ast::Program) {
    into.consts.extend(from.consts);
    into.resources.extend(from.resources);
    into.structs.extend(from.structs);
    into.enums.extend(from.enums);
    into.type_aliases.extend(from.type_aliases);
    into.ifaces.extend(from.ifaces);
    into.iface_impls.extend(from.iface_impls);
    into.functions.extend(from.functions);
    into.dispatch_tables.extend(from.dispatch_tables);
    into.drops.extend(from.drops);
    into.extern_fns.extend(from.extern_fns);
}

fn templates(declared: &ast::Program) -> ast::Program {
    let mut generic = declared.clone();
    generic.functions.retain(|f| !f.type_params.is_empty());
    generic.structs.retain(|s| !s.type_params.is_empty());
    generic.enums.retain(|e| !e.type_params.is_empty());
    generic.drops.retain(|d| !d.type_params.is_empty());
    ast::Program {
        functions: generic.functions,
        structs: generic.structs,
        enums: generic.enums,
        drops: generic.drops,
        ..ast::Program::default()
    }
}

fn substitute(ty: &Type, subst: &Subst) -> Type {
    match ty {
        Type::TypeParam(name) => subst.get(name).unwrap_or(ty).clone(),
        Type::Array(elem, len) => Type::Array(Box::new(substitute(elem, subst)), *len),
        Type::NamedArray(elem, len) => {
            Type::NamedArray(Box::new(substitute(elem, subst)), len.clone())
        }
        Type::Slice(elem) => Type::Slice(Box::new(substitute(elem, subst))),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| substitute(a, subst)).collect(),
        },
        _ => ty.clone(),
    }
}

fn plain_params(params: &[ast::Param], subst: &Subst) -> Vec<ast::Param> {
    params
        .iter()
        .map(|p| ast::Param {
            ty: substitute(&p.ty, subst),
            refinement: None,
            ..p.clone()
        })
        .collect()
}

fn function(
    template: &ast::FnDecl,
    name: String,
    params: Vec<ast::Param>,
    ret_ty: Type,
) -> ast::FnDecl {
    ast::FnDecl {
        is_pub: false,
        crate_name: template.crate_name.clone(),
        name,
        params,
        ret_ty,
        ret_ownership: Ownership::Copy,
        ret_refinement: None,
        effects: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: None,
        body: Vec::new(),
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        mono_origin: None,
        method_of: None,
        method_name: None,
        is_lemma: false,
        is_ghost: false,
        is_extern_c: false,
        span: template.span,
    }
}

fn instantiation(
    declared: &ast::Program,
    template: &ast::FnDecl,
    index: usize,
) -> Option<ast::Program> {
    let mut out = ast::Program::default();
    let mut subst = Subst::new();
    for (at, param) in template.type_params.iter().enumerate() {
        let name = format!("{}{}_{}", PLACEHOLDER, index, at);
        subst.insert(param.clone(), Type::Struct(name.clone()));
        out.structs.push(ast::StructDecl {
            view_fields: Vec::new(),
            is_pub: true,
            crate_name: template.crate_name.clone(),
            name,
            fields: Vec::new(),
            defaults: Vec::new(),
            field_ranges: Vec::new(),
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            type_params: Vec::new(),
            mono_origin: None,
            instance_args: Vec::new(),
            span: template.span,
        });
    }
    let bounds = template.type_bounds.iter().flat_map(|(param, bs)| {
        bs.iter()
            .filter_map(ast::Bound::interface)
            .map(move |b| (param, b))
    });
    for (at, (param, bound)) in bounds.filter(|(_, b)| b.iface != "Copy").enumerate() {
        let mangled = bound.iface.replace("::", "__");
        let iface = declared
            .ifaces
            .iter()
            .find(|i| i.name == bound.iface || i.name == mangled)?;
        let target_ty = subst.get(param)?.clone();
        let iface_args: Vec<Type> = bound.args.iter().map(|a| substitute(a, &subst)).collect();
        let mut names: Subst = iface
            .type_params
            .iter()
            .cloned()
            .zip(iface_args.iter().cloned())
            .collect();
        names.insert("Self".to_string(), target_ty.clone());
        let mut method_fns = Vec::new();
        for method in &iface.methods {
            let name = format!("{}{}_{}_{}", PLACEHOLDER, index, at, method.name);
            let ret_ty = substitute(&method.ret_ty, &names);
            method_fns.push((method.name.clone(), name.clone()));
            out.functions.push(ast::FnDecl {
                ret_ownership: method.ret_ownership,
                ..function(template, name, plain_params(&method.params, &names), ret_ty)
            });
        }
        out.iface_impls.push(ast::IfaceImplDecl {
            crate_name: template.crate_name.clone(),
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            iface_name: bound.iface.clone(),
            iface_args,
            target_base: target_ty.display(),
            target_ty,
            target_move_only: false,
            method_fns,
            span: template.span,
        });
    }
    let expr = |kind| ast::Expr {
        kind,
        span: template.span,
    };
    let params = plain_params(&template.params, &subst);
    let call = expr(ExprKind::Call {
        callee: template.name.clone(),
        args: params
            .iter()
            .map(|p| expr(ExprKind::Var(p.name.clone())))
            .collect(),
        type_args: template
            .type_params
            .iter()
            .map(|p| subst[p].clone())
            .collect(),
    });
    let mut caller = function(
        template,
        format!("{}{}", PLACEHOLDER, index),
        params,
        Type::Unit,
    );
    caller.body.push(ast::Stmt {
        kind: StmtKind::Expr(call),
        span: template.span,
    });
    out.functions.push(caller);
    Some(out)
}

fn instantiated(
    declared: &ast::Program,
    calls: &[ast::Program],
    plan: &word_hir::Elaboration,
) -> Vec<ast::Program> {
    let mut program = declared.clone();
    calls
        .iter()
        .for_each(|call| append(&mut program, call.clone()));
    match word_mono::elaborate_program_with(&program, |_| Ok(plan.clone())) {
        Ok(mono) => vec![mono],
        Err(_) if calls.len() < 2 => Vec::new(),
        Err(_) => {
            let (left, right) = calls.split_at(calls.len() / 2);
            let mut found = instantiated(declared, left, plan);
            found.extend(instantiated(declared, right, plan));
            found
        }
    }
}

fn add_missing<T>(
    into: &mut Vec<T>,
    from: Vec<T>,
    key: impl Fn(&T) -> (String, String),
    keep: impl Fn(&T) -> bool,
) {
    let mut seen: BTreeSet<(String, String)> = into.iter().map(&key).collect();
    into.extend(
        from.into_iter()
            .filter(|item| keep(item) && seen.insert(key(item))),
    );
}

fn audited(
    declared: &ast::Program,
    policy: &CrateCapPolicy,
    proof: &word_verify::ProofOptions,
    covered: &BTreeSet<String>,
) -> Result<ast::Program, String> {
    let mut plan = word_hir::Elaboration::default();
    let mut program = word_mono::elaborate_program_with(declared, |resolved| {
        plan = word_verify::checked_closure_plan_with_options(resolved, policy, proof)?;
        Ok(plan.clone())
    })?;
    let calls: Vec<ast::Program> = declared
        .functions
        .iter()
        .filter(|f| !f.type_params.is_empty())
        .enumerate()
        .filter(|(_, f)| {
            !covered.contains(&format!(
                "fn {}",
                word_hir::canonical_key(&f.crate_name, &f.name)
            ))
        })
        .filter(|(_, f)| {
            !f.type_bounds
                .iter()
                .flat_map(|(_, bounds)| bounds)
                .any(|b| b.callable().is_some())
        })
        .filter_map(|(index, f)| instantiation(declared, f, index))
        .collect();
    if !calls.is_empty() {
        for expanded in instantiated(declared, &calls, &plan) {
            let named = |crate_name: &str, name: &str| (crate_name.to_string(), name.to_string());
            let written = |name: &str| !name.starts_with(PLACEHOLDER);
            add_missing(
                &mut program.functions,
                expanded.functions,
                |f| named(&f.crate_name, &f.name),
                |f| written(&f.name),
            );
            add_missing(
                &mut program.structs,
                expanded.structs,
                |s| named(&s.crate_name, &s.name),
                |_| true,
            );
            add_missing(
                &mut program.enums,
                expanded.enums,
                |e| named(&e.crate_name, &e.name),
                |_| true,
            );
            add_missing(
                &mut program.drops,
                expanded.drops,
                |d| named(&d.crate_name, &d.type_name),
                |_| true,
            );
        }
    }
    append(&mut program, templates(declared));
    Ok(program)
}

pub fn workspace_policy(
    ws: &ResolvedWorkspace,
    budgets: BTreeMap<String, BTreeSet<String>>,
) -> CrateCapPolicy {
    let mut policy = CrateCapPolicy::from_budgets(budgets);
    policy.sealed = crate::load::sealed_sets(ws);
    policy.model_sources = ws.graph.model_sources.clone();
    policy.pal_constructors = crate::load::pal_constructors(ws);
    policy
}

pub fn pal_json(
    manifest: &word_manifest::PalManifest,
    entry: &word_cap::PalAudit,
    clean: bool,
) -> String {
    let slots = |slots: &BTreeMap<i64, String>| {
        slots
            .iter()
            .map(|(id, asset)| format!(r#""{id}": {}"#, json_str(asset)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let names = |set: &BTreeSet<String>| json_str_array(set.iter().map(String::as_str));
    let services = manifest
        .services
        .intersection(&entry.services)
        .cloned()
        .collect();
    let grants = if clean {
        manifest.grants(&entry.services)
    } else {
        0
    };
    format!(
        concat!(
            r#""pal": {{"abi": {}, "app": {}, "fonts": {{{}}}, "assets": {{{}}}, "#,
            r#""effects": {}, "services": {}, "grants": {}, "system_calls": {}, "#,
            r#""extern_calls": {}, "requires_host_validation": true}}, "#
        ),
        manifest.abi,
        json_str(&manifest.app),
        slots(&manifest.fonts),
        slots(&manifest.assets),
        names(&entry.effects),
        names(&services),
        grants,
        names(&entry.system_calls),
        names(&entry.extern_calls)
    )
}

pub fn checked_pal(
    ws: &ResolvedWorkspace,
    name: &str,
    program: &ast::Program,
) -> Result<String, String> {
    let Some(manifest) = &ws.graph.crates[name].pal else {
        return Ok(String::new());
    };
    let policy = workspace_policy(ws, crate::ws::collect_all_budgets(ws));
    let report = word_cap::audit_program_effects_with_policy(program, &policy);
    let entry = report
        .pal
        .get(name)
        .filter(|_| report.is_clean())
        .ok_or_else(|| format!("PAL entry in '{name}' has no verified service budget"))?;
    Ok(pal_json(manifest, entry, true))
}

pub fn report(
    ws: &ResolvedWorkspace,
    budgets: &BTreeMap<String, BTreeSet<String>>,
    cache: &crate::ws::ProofLayers,
    verified: &BTreeSet<&str>,
) -> Result<(EffectAuditReport, usize, usize), String> {
    let mut declared = declarations(ws, &ws.graph.topo_order);
    for function in &mut declared.functions {
        if ws
            .graph
            .crates
            .get(&function.crate_name)
            .is_some_and(|spec| !spec.supports_target(&ws.graph.target))
        {
            function.requires.clear();
            function.ensures.clear();
            function.decreases = None;
            function.ret_refinement = None;
            for param in &mut function.params {
                param.refinement = None;
            }
        }
    }
    let policy = workspace_policy(ws, budgets.clone());
    let (covered, cached) = crate::single::dependencies::audited_templates(ws, cache);
    let proof = crate::single::dependencies::with_libraries(
        ws,
        &ws.graph.topo_order,
        &ws.graph.target,
        cache,
        &Default::default(),
    );
    let program = audited(&declared, &policy, &proof, &covered)?;
    let mut report = word_cap::audit_program_effects_with_policy(&program, &policy);
    let shown = |name: &str| match name.find(PLACEHOLDER) {
        Some(at) => name[..at].trim_end_matches('_').to_string(),
        None => name.to_string(),
    };
    let lists = report
        .crates
        .values_mut()
        .map(|c| &mut c.violations)
        .chain([&mut report.violations]);
    for violations in lists {
        let place = |v: &word_verify::EffectBudgetViolation| {
            (v.crate_name.clone(), v.effect.clone(), v.span)
        };
        let mut seen: Vec<_> = violations
            .iter()
            .filter(|v| !v.fn_name.contains(PLACEHOLDER))
            .map(place)
            .collect();
        violations.retain_mut(|v| {
            if !v.fn_name.contains(PLACEHOLDER) {
                return true;
            }
            if seen.contains(&place(v)) {
                return false;
            }
            seen.push(place(v));
            let name = shown(&v.fn_name);
            v.fix_hint = v.fix_hint.replace(&v.fn_name, &name);
            v.fn_name = name;
            true
        });
    }
    let declarations: BTreeSet<_> = declared
        .functions
        .iter()
        .map(|f| (&f.crate_name, false, &f.name))
        .chain(
            declared
                .drops
                .iter()
                .map(|d| (&d.crate_name, true, &d.type_name)),
        )
        .collect();
    let functions = declarations.len();
    let mut remaining = cached;
    let hits = declarations
        .into_iter()
        .filter(|(owner, _, _)| {
            if verified.contains(owner.as_str()) {
                return true;
            }
            if let Some(count) = remaining.get_mut(*owner).filter(|count| **count > 0) {
                *count -= 1;
                true
            } else {
                false
            }
        })
        .count();
    Ok((report, functions, hits))
}
