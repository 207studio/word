use std::collections::BTreeSet;

use word_ast::ast::{ConstDecl, EnumDecl, Expr, ExprKind, ResourceDecl, StructDecl, TypeAlias};

use super::aliases::AliasMap;
use super::consts::ConstValues;
use super::pipeline::CrateScope;
use super::symbols::{mangle, ResolvedExports};
use crate::graph::CrateSpec;
use crate::PkgError;

pub(super) fn resolve_const_values(
    scope: &CrateScope<'_>,
    raw_consts: Vec<(usize, ConstDecl)>,
) -> Result<Vec<(usize, ConstDecl)>, PkgError> {
    // 2e. Resolve & evaluate crate-local consts first (so NamedArray & ArrayRepeatConst
    // can resolve against both upstream pub consts and local consts in any order!).
    let mut prelim_consts: Vec<(usize, ConstDecl)> = Vec::with_capacity(raw_consts.len());
    for (file_idx, mut c) in raw_consts {
        let ctx = scope.ctx(file_idx, &[]);
        let empty_locals = BTreeSet::new();
        ctx.resolve_expr(&mut c.value, &empty_locals)?;
        prelim_consts.push((file_idx, c));
    }
    Ok(prelim_consts)
}

pub(super) fn finish_consts(
    scope: &CrateScope<'_>,
    prelim_consts: Vec<(usize, ConstDecl)>,
    crate_consts: &ConstValues,
    exports: &mut ResolvedExports,
) -> Result<Vec<ConstDecl>, PkgError> {
    let CrateScope { spec, .. } = *scope;
    let global_const_values = &scope.globals.const_values;
    let mut resolved_consts = Vec::with_capacity(prelim_consts.len());

    for (file_idx, mut c) in prelim_consts {
        let orig_name = c.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let ctx = scope.ctx(file_idx, &[]);
        ctx.resolve_type(&mut c.ty, c.span)?;
        if let Some(val) = global_const_values
            .integers
            .get(&mangled)
            .and_then(|&v| i64::try_from(v).ok())
        {
            c.value = Expr {
                kind: ExprKind::Int(val),
                span: c.value.span,
            };
        }
        if c.is_pub {
            scope
                .pub_item(&orig_name, "const")
                .check_type(&c.ty, c.span)?;
            let empty_locals = BTreeSet::new();
            scope.pub_item(&orig_name, "const").check_expr(
                &c.value,
                &empty_locals,
                c.value.span,
            )?;
        }
        c.name = mangled.clone();
        if c.is_pub {
            if let Some(value) = crate_consts
                .get(&orig_name)
                .filter(|_| !global_const_values.deferred.contains(&mangled))
            {
                exports
                    .pub_const_values
                    .insert(orig_name.clone(), value.clone());
            }
            exports.pub_consts.insert(orig_name, mangled);
        }
        resolved_consts.push(c);
    }
    Ok(resolved_consts)
}

pub(super) fn resolve_resources(
    spec: &CrateSpec,
    raw_resources: Vec<(usize, ResourceDecl)>,
    exports: &mut ResolvedExports,
) -> Vec<ResourceDecl> {
    // 2f. Resolve resources.
    let mut resolved_resources = Vec::with_capacity(raw_resources.len());
    for (_file_idx, mut r) in raw_resources {
        let orig_name = r.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let states: BTreeSet<String> = r.states.iter().cloned().collect();
        r.name = mangled.clone();
        if r.is_pub {
            exports.pub_resources.insert(orig_name, (mangled, states));
        }
        resolved_resources.push(r);
    }
    resolved_resources
}

pub(super) fn resolve_enums(
    scope: &CrateScope<'_>,
    raw_enums: Vec<(usize, EnumDecl)>,
    exports: &mut ResolvedExports,
) -> Result<Vec<EnumDecl>, PkgError> {
    let CrateScope { spec, .. } = *scope;
    // 2g. Resolve enums (variant payload types + E_PRIVATE_IN_PUBLIC).
    let mut resolved_enums = Vec::with_capacity(raw_enums.len());
    for (file_idx, mut e) in raw_enums {
        let orig_name = e.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let ctx = scope.ctx(file_idx, &e.type_params);
        for v in &mut e.variants {
            if let Some(ref mut pty) = v.payload {
                ctx.resolve_type(pty, e.span)?;
                if e.is_pub {
                    scope.pub_item(&orig_name, "enum").check_type(pty, e.span)?;
                }
            }
        }
        let variants: BTreeSet<String> = e.variants.iter().map(|v| v.name.clone()).collect();
        e.name = mangled.clone();
        if e.is_pub {
            exports.pub_enums.insert(orig_name, (mangled, variants));
        }
        resolved_enums.push(e);
    }
    Ok(resolved_enums)
}

pub(super) fn resolve_structs(
    scope: &CrateScope<'_>,
    raw_structs: Vec<(usize, StructDecl)>,
    exports: &mut ResolvedExports,
) -> Result<Vec<StructDecl>, PkgError> {
    let CrateScope { spec, .. } = *scope;
    // 2h. Resolve structs (field types, default expressions, E_PRIVATE_IN_PUBLIC).
    let mut resolved_structs = Vec::with_capacity(raw_structs.len());
    for (file_idx, mut s) in raw_structs {
        if word_ast::ast::tuple_arity(&s.name).is_some() {
            resolved_structs.push(s);
            continue;
        }
        let orig_name = s.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let ctx = scope.ctx(file_idx, &s.type_params);
        for (_, fty) in &mut s.fields {
            ctx.resolve_type(fty, s.span)?;
            if s.is_pub {
                scope
                    .pub_item(&orig_name, "struct")
                    .check_type(fty, s.span)?;
            }
        }
        let mut field_locals = BTreeSet::new();
        for (i, (name, _)) in s.fields.iter().enumerate() {
            if let Some(Some(range)) = s.field_ranges.get_mut(i) {
                let locals = ctx.resolve_refinement_expr(range, &field_locals, Some(name))?;
                if s.is_pub {
                    scope
                        .pub_item(&orig_name, "struct")
                        .check_expr(range, &locals, range.span)?;
                }
            }
            field_locals.insert(name.clone());
        }
        for m in &mut s.models {
            ctx.in_proof().resolve_type(&mut m.ty, m.span)?;
            if s.is_pub {
                scope
                    .pub_item(&orig_name, "struct")
                    .check_type(&m.ty, m.span)?;
            }
            ctx.in_proof().resolve_expr(&mut m.expr, &field_locals)?;
            if s.is_pub {
                scope
                    .pub_item(&orig_name, "struct")
                    .check_expr(&m.expr, &field_locals, m.span)?;
            }
            field_locals.insert(m.name.clone());
        }
        for inv in &mut s.invariants {
            ctx.in_proof().resolve_expr(inv, &field_locals)?;
            if s.is_pub {
                scope
                    .pub_item(&orig_name, "struct")
                    .check_expr(inv, &field_locals, inv.span)?;
            }
        }
        let empty_locals = BTreeSet::new();
        for expr in s.defaults.iter_mut().flatten() {
            ctx.resolve_expr(expr, &empty_locals)?;
            if s.is_pub {
                scope
                    .pub_item(&orig_name, "struct")
                    .check_expr(expr, &empty_locals, expr.span)?;
            }
        }
        s.name = mangled.clone();
        if s.is_pub {
            exports.pub_structs.insert(orig_name, mangled);
        }
        resolved_structs.push(s);
    }
    Ok(resolved_structs)
}

pub(super) fn resolve_type_aliases(
    scope: &CrateScope<'_>,
    raw_aliases: Vec<(usize, TypeAlias)>,
    bound_aliases: &AliasMap,
    exports: &mut ResolvedExports,
) -> Result<Vec<TypeAlias>, PkgError> {
    let CrateScope { spec, .. } = *scope;
    // 2i. Resolve type aliases (base type, refinement, E_PRIVATE_IN_PUBLIC).
    let mut resolved_aliases = Vec::with_capacity(raw_aliases.len());
    for (file_idx, mut ta) in raw_aliases {
        let orig_name = ta.name.clone();
        let mangled = mangle(&spec.ident, &orig_name);
        let ctx = scope.ctx(file_idx, &[]);
        ctx.resolve_type(&mut ta.base, ta.span)?;
        if ta.is_pub {
            scope
                .pub_item(&orig_name, "type alias")
                .check_type(&ta.base, ta.span)?;
        }
        if let Some(ref mut r) = ta.refinement {
            let locals = ctx.resolve_refinement_expr(r, &BTreeSet::new(), None)?;
            if ta.is_pub {
                scope
                    .pub_item(&orig_name, "type alias")
                    .check_expr(r, &locals, r.span)?;
            }
        }
        ta.name = mangled;
        if ta.is_pub {
            let mut exported = ta.clone();
            if let Some((_, bound)) = bound_aliases.get(&orig_name) {
                exported.refinement = bound.clone();
                if let Some(r) = &mut exported.refinement {
                    ctx.resolve_refinement_expr(r, &BTreeSet::new(), None)?;
                }
            }
            exports.pub_type_aliases.insert(orig_name, exported);
        }
        resolved_aliases.push(ta);
    }
    Ok(resolved_aliases)
}
