use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{IfaceDecl, IfaceImplDecl, Type};

use super::pipeline::CrateScope;
use super::symbols::{mangle, LocalCrateSymbols, RawCatalog, RawSymKind, ResolvedExports, SymVis};
use crate::graph::CrateSpec;
use crate::PkgError;

pub(super) fn resolve_iface_impls(
    scope: &CrateScope<'_>,
    raw_iface_impls: Vec<(usize, IfaceImplDecl)>,
) -> Result<(BTreeMap<String, bool>, Vec<IfaceImplDecl>), PkgError> {
    let CrateScope { spec, .. } = *scope;
    let global_type_vis = &scope.globals.type_vis;
    // 2j-pre. Resolve iface impls first to derive ONE authoritative effective visibility
    // (`iface_is_pub && target_ty_is_pub && iface_args_are_pub`) for every impl method.
    let mut iface_impl_fn_vis: BTreeMap<String, bool> = BTreeMap::new();
    let mut resolved_iface_impls = Vec::with_capacity(raw_iface_impls.len());
    for (file_idx, mut imp) in raw_iface_impls {
        let ctx = scope.ctx(file_idx, &imp.type_params);
        imp.iface_name = ctx.resolve_iface_name(&imp.iface_name, imp.span)?;
        ctx.resolve_type(&mut imp.target_ty, imp.span)?;
        imp.target_base = match &imp.target_ty {
            Type::Struct(ref m) | Type::Enum(ref m) | Type::Generic { name: ref m, .. } => {
                m.clone()
            }
            Type::Resource { ref name, .. } => name.clone(),
            other => other.display(),
        };
        for a in &mut imp.iface_args {
            ctx.resolve_type(a, imp.span)?;
        }
        let iface_is_pub = global_type_vis
            .get(&imp.iface_name)
            .is_none_or(|(_, _, is_pub, _)| *is_pub);
        let target_is_pub = scope
            .pub_item(&imp.iface_name, "impl")
            .check_type(&imp.target_ty, imp.span)
            .is_ok();
        let args_are_pub = imp.iface_args.iter().all(|a| {
            scope
                .pub_item(&imp.iface_name, "impl")
                .check_type(a, imp.span)
                .is_ok()
        });
        let effective_vis = iface_is_pub && target_is_pub && args_are_pub;
        ctx.resolve_type_bounds(
            &mut imp.type_bounds,
            imp.span,
            effective_vis,
            &imp.iface_name,
            "impl",
        )?;
        for (_, fname) in &mut imp.method_fns {
            let orig_fn = fname.clone();
            iface_impl_fn_vis.insert(orig_fn, effective_vis);
            *fname = mangle(&spec.ident, fname);
        }
        resolved_iface_impls.push(imp);
    }
    Ok((iface_impl_fn_vis, resolved_iface_impls))
}

pub(super) fn apply_impl_visibility(
    iface_impl_fn_vis: &BTreeMap<String, bool>,
    spec: &CrateSpec,
    cname: &str,
    local_symbols: &mut LocalCrateSymbols,
    global_fn_vis: &mut SymVis,
    raw_catalogs: &mut BTreeMap<String, RawCatalog>,
) {
    for (orig_fn, &eff_vis) in iface_impl_fn_vis {
        local_symbols.fns.insert(orig_fn.clone(), eff_vis);
        let mangled_fn = local_symbols.symbol_name(spec, orig_fn);
        if let Some(entry) = global_fn_vis.get_mut(&mangled_fn) {
            entry.2 = eff_vis;
        }
        if let Some(cat) = raw_catalogs.get_mut(cname) {
            cat.fns.insert(orig_fn.clone(), eff_vis);
            cat.record_symbol(orig_fn.clone(), RawSymKind::Fn, eff_vis);
        }
    }
}

pub(super) fn resolve_ifaces(
    scope: &CrateScope<'_>,
    raw_ifaces: Vec<(usize, IfaceDecl)>,
    exports: &mut ResolvedExports,
) -> Result<Vec<IfaceDecl>, PkgError> {
    let CrateScope { spec, .. } = *scope;
    let mut resolved_ifaces = Vec::with_capacity(raw_ifaces.len());
    for (file_idx, mut iface) in raw_ifaces {
        let orig_name = iface.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let active_tps = iface.type_params.clone();
        let ctx = scope.ctx(file_idx, &active_tps);
        for m in &mut iface.methods {
            let mut m_locals = BTreeSet::new();
            for p in &mut m.params {
                ctx.resolve_type(&mut p.ty, p.span)?;
                if iface.is_pub {
                    scope
                        .pub_item(&orig_name, "iface")
                        .check_type(&p.ty, p.span)?;
                }
                m_locals.insert(p.name.clone());
                if let Some(ref mut r) = p.refinement {
                    let mut rl = m_locals.clone();
                    rl.insert("v".to_string());
                    ctx.resolve_refinement_expr(r, &rl)?;
                    if iface.is_pub {
                        scope
                            .pub_item(&orig_name, "iface")
                            .check_expr(r, &rl, r.span)?;
                    }
                }
            }
            ctx.resolve_type(&mut m.ret_ty, m.span)?;
            if iface.is_pub {
                scope
                    .pub_item(&orig_name, "iface")
                    .check_type(&m.ret_ty, m.span)?;
            }
            if let Some(ref mut r) = m.ret_refinement {
                let mut rl = m_locals.clone();
                rl.insert("v".to_string());
                rl.insert("ret".to_string());
                ctx.resolve_refinement_expr(r, &rl)?;
                if iface.is_pub {
                    scope
                        .pub_item(&orig_name, "iface")
                        .check_expr(r, &rl, r.span)?;
                }
            }
            for req in &mut m.requires {
                ctx.resolve_expr(req, &m_locals)?;
                if iface.is_pub {
                    scope
                        .pub_item(&orig_name, "iface")
                        .check_expr(req, &m_locals, req.span)?;
                }
            }
            let mut ens_locals = m_locals.clone();
            ens_locals.insert("ret".to_string());
            for ens in &mut m.ensures {
                ctx.resolve_expr(ens, &ens_locals)?;
                if iface.is_pub {
                    scope
                        .pub_item(&orig_name, "iface")
                        .check_expr(ens, &ens_locals, ens.span)?;
                }
            }
            if let Some(ref mut dec) = m.decreases {
                ctx.resolve_expr(dec, &m_locals)?;
                if iface.is_pub {
                    scope
                        .pub_item(&orig_name, "iface")
                        .check_expr(dec, &m_locals, dec.span)?;
                }
            }
        }
        iface.name = mangled.clone();
        if iface.is_pub {
            exports.pub_ifaces.insert(orig_name, mangled);
        }
        resolved_ifaces.push(iface);
    }
    Ok(resolved_ifaces)
}
