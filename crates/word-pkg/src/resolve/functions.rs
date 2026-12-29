use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{DropDecl, ExternFnDecl, FnDecl, Span, Type};

use super::errors::span_error;
use super::pipeline::CrateScope;
use super::symbols::{mangle, ResolvedExports};
use super::types::ResolveCtx;
use crate::{PkgError, PkgErrorCode};

pub(super) fn resolve_functions(
    scope: &CrateScope<'_>,
    raw_fns: Vec<(usize, FnDecl)>,
    iface_impl_fn_vis: &BTreeMap<String, bool>,
    exports: &mut ResolvedExports,
) -> Result<Vec<FnDecl>, PkgError> {
    let CrateScope {
        spec,
        local: local_symbols,
        ..
    } = *scope;
    // 2j. Resolve functions (params, return type, contracts, body, E_PRIVATE_IN_PUBLIC).
    let mut resolved_fns = Vec::with_capacity(raw_fns.len());
    for (file_idx, mut f) in raw_fns {
        let orig_name = f.name.clone();
        if let Some(&eff_vis) = iface_impl_fn_vis.get(&orig_name) {
            f.is_pub = eff_vis;
        }
        let mangled = local_symbols.symbol_name(spec, &orig_name);
        let active_tps = f.type_params.clone();
        let ctx = scope.ctx(file_idx, &active_tps);
        let ctx = if f.is_proof() { ctx.in_proof() } else { ctx };
        let check_pub_vis = f.is_pub;

        ctx.resolve_type_bounds(&mut f.type_bounds, f.span, check_pub_vis, &orig_name, "fn")?;

        let mut bound_locals = BTreeSet::new();
        for p in &mut f.params {
            ctx.resolve_type(&mut p.ty, p.span)?;
            if check_pub_vis {
                scope.pub_item(&orig_name, "fn").check_type(&p.ty, p.span)?;
            }
            bound_locals.insert(p.name.clone());
            if let Some(ref mut r) = p.refinement {
                let rl = ctx.resolve_refinement_expr(r, &bound_locals, None)?;
                if check_pub_vis {
                    scope
                        .pub_item(&orig_name, "fn")
                        .check_expr(r, &rl, r.span)?;
                }
            }
        }

        ctx.resolve_type(&mut f.ret_ty, f.span)?;
        if check_pub_vis {
            scope
                .pub_item(&orig_name, "fn")
                .check_type(&f.ret_ty, f.span)?;
        }

        if let Some(ref mut r) = f.ret_refinement {
            let rl = ctx.resolve_refinement_expr(r, &bound_locals, Some("ret"))?;
            if check_pub_vis {
                scope
                    .pub_item(&orig_name, "fn")
                    .check_expr(r, &rl, r.span)?;
            }
        }

        resolve_contracts(
            &ctx,
            &bound_locals,
            &mut f.requires,
            &mut f.ensures,
            check_pub_vis.then(|| scope.pub_item(&orig_name, "fn")),
        )?;

        if let Some(ref mut dec) = f.decreases {
            ctx.in_proof().resolve_expr(dec, &bound_locals)?;
            if check_pub_vis {
                scope
                    .pub_item(&orig_name, "fn")
                    .check_expr(dec, &bound_locals, dec.span)?;
            }
        }

        ctx.resolve_stmts(&mut f.body, &mut bound_locals)?;

        if let Some(ref mut owner) = f.method_of {
            *owner = resolve_method_owner(&ctx, owner, &f.type_params, f.span);
        }
        f.name = mangled;
        if f.is_pub {
            let exported_name = if f.is_extern_c {
                orig_name.clone()
            } else {
                mangle(&spec.ident, &orig_name)
            };
            exports.pub_fns.insert(orig_name, exported_name);
        }
        resolved_fns.push(f);
    }
    Ok(resolved_fns)
}

fn resolve_contracts(
    ctx: &ResolveCtx<'_>,
    locals: &BTreeSet<String>,
    requires: &mut [word_ast::Expr],
    ensures: &mut [word_ast::Expr],
    public: Option<super::pub_vis::PubItem<'_>>,
) -> Result<(), PkgError> {
    let mut post = locals.clone();
    post.insert("ret".into());
    for (clauses, bound) in [(requires, locals), (ensures, &post)] {
        for expr in clauses {
            ctx.in_proof().resolve_expr(expr, bound)?;
            if let Some(item) = &public {
                item.check_expr(expr, bound, expr.span)?;
            }
        }
    }
    Ok(())
}

pub(super) fn resolve_externs(
    scope: &CrateScope<'_>,
    unique_externs: Vec<(usize, ExternFnDecl)>,
    exports: &mut ResolvedExports,
) -> Result<Vec<ExternFnDecl>, PkgError> {
    let mut resolved_externs = Vec::with_capacity(unique_externs.len());
    for (file_idx, mut d) in unique_externs {
        let ctx = scope.ctx(file_idx, &[]);
        let mut bound_locals = BTreeSet::new();
        for p in &mut d.params {
            ctx.resolve_type(&mut p.ty, p.span)?;
            if d.is_pub {
                scope
                    .pub_item(&d.name, "extern fn")
                    .check_type(&p.ty, p.span)?;
            }
            bound_locals.insert(p.name.clone());
            if let Some(ref mut r) = p.refinement {
                let rl = ctx.resolve_refinement_expr(r, &bound_locals, None)?;
                if d.is_pub {
                    scope
                        .pub_item(&d.name, "extern fn")
                        .check_expr(r, &rl, r.span)?;
                }
            }
        }
        ctx.resolve_type(&mut d.ret_ty, d.span)?;
        if d.is_pub {
            scope
                .pub_item(&d.name, "extern fn")
                .check_type(&d.ret_ty, d.span)?;
            exports.pub_fns.insert(d.name.clone(), d.name.clone());
        }
        resolve_contracts(
            &ctx,
            &bound_locals,
            &mut d.requires,
            &mut d.ensures,
            d.is_pub.then(|| scope.pub_item(&d.name, "extern fn")),
        )?;
        resolved_externs.push(d);
    }
    Ok(resolved_externs)
}

pub(super) fn resolve_drops(
    scope: &CrateScope<'_>,
    raw_drops: Vec<(usize, DropDecl)>,
    type_arity: &BTreeMap<String, usize>,
) -> Result<Vec<DropDecl>, PkgError> {
    let CrateScope {
        spec, source_map, ..
    } = *scope;
    let mut resolved_drops: Vec<DropDecl> = Vec::with_capacity(raw_drops.len());
    for (file_idx, mut d) in raw_drops {
        let fail = |code, message: String, hint: &str| {
            span_error(code, message, &spec.name, d.span, source_map, hint)
        };
        let Some(&arity) = type_arity.get(&d.type_name) else {
            return Err(fail(
                PkgErrorCode::UnresolvedSymbol,
                format!(
                    "`drop {}` requires a struct or enum declared in crate '{}'",
                    d.type_name, spec.name
                ),
                "move the drop declaration into the crate that owns the type",
            ));
        };
        if arity != d.type_params.len() {
            return Err(fail(
                PkgErrorCode::UnresolvedSymbol,
                format!(
                    "`drop {}` has {} type parameters but the type declares {}",
                    d.type_name,
                    d.type_params.len(),
                    arity
                ),
                "repeat the type parameters of the type declaration",
            ));
        }
        let mangled = mangle(&spec.ident, &d.type_name);
        if resolved_drops.iter().any(|x| x.type_name == mangled) {
            return Err(fail(
                PkgErrorCode::DuplicateSymbol,
                format!("duplicate drop declaration for type '{}'", d.type_name),
                "keep exactly one `drop` per type",
            ));
        }
        let active_tps = d.type_params.clone();
        let ctx = scope.ctx(file_idx, &active_tps);
        let mut bound_locals = BTreeSet::from([d.self_name.clone()]);
        ctx.resolve_stmts(&mut d.body, &mut bound_locals)?;
        d.crate_name = spec.name.clone();
        d.type_name = mangled;
        resolved_drops.push(d);
    }
    Ok(resolved_drops)
}

pub(super) fn resolve_method_owner(
    ctx: &ResolveCtx<'_>,
    raw: &str,
    type_params: &[String],
    span: Span,
) -> String {
    let raw = raw.trim();
    if type_params.iter().any(|tp| tp == raw) {
        return raw.to_string();
    }
    if let Some(inner) = raw.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((elem, len)) = split_array_owner(inner) {
            let len_s = len.trim();
            let resolved_len = if len_s.chars().all(|c| c.is_ascii_digit()) {
                len_s.to_string()
            } else {
                match ctx.resolve_const_name(len_s, span) {
                    Ok(mangled_c) => match ctx.const_values.get(&mangled_c) {
                        Some(&v) if v >= 0 => v.to_string(),
                        _ => mangled_c,
                    },
                    Err(_) => len_s.to_string(),
                }
            };
            return format!(
                "[{}; {}]",
                resolve_method_owner(ctx, elem, type_params, span),
                resolved_len
            );
        }
        return format!("[{}]", resolve_method_owner(ctx, inner, type_params, span));
    }
    if let Some((head, rest)) = raw.split_once('<') {
        if let Some(inner) = rest.strip_suffix('>') {
            let resolved_head = resolve_method_owner(ctx, head, type_params, span);
            let mut parts = Vec::new();
            let mut depth = 0usize;
            let mut start = 0usize;
            for (i, ch) in inner.char_indices() {
                match ch {
                    '<' | '[' => depth += 1,
                    '>' | ']' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        parts.push(resolve_method_owner(
                            ctx,
                            &inner[start..i],
                            type_params,
                            span,
                        ));
                        start = i + 1;
                    }
                    _ => {}
                }
            }
            parts.push(resolve_method_owner(
                ctx,
                &inner[start..],
                type_params,
                span,
            ));
            return format!("{}<{}>", resolved_head, parts.join(", "));
        }
    }
    if let Ok(Type::Struct(m) | Type::Enum(m)) = ctx.resolve_type_name(raw, span) {
        return m;
    }
    raw.to_string()
}

fn split_array_owner(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' => depth += 1,
            '>' | ']' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return Some((&s[..i], &s[i + 1..])),
            _ => {}
        }
    }
    None
}
