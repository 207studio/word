use std::collections::{BTreeMap, HashSet};

use word_ast::ast::{tuple_arity, ConstDecl, Expr, ExprKind, Program, StructDecl};
use word_ast::sourcemap::SourceMap;

use super::errors::span_error;
use super::link::rename_fn_in_program;
use super::symbols::mangle;
use super::ResolvedCrate;
use crate::dce::{reachable, retain_live};
use crate::ffi::unify_foreign_symbols;
use crate::graph::WorkspaceGraph;
use crate::{opaque, PkgError, PkgErrorCode};

pub(super) fn extend_structs(into: &mut Vec<StructDecl>, more: Vec<StructDecl>) {
    let mut tuples: HashSet<_> = into.iter().filter_map(|s| tuple_arity(&s.name)).collect();
    into.extend(
        more.into_iter()
            .filter(|s| tuple_arity(&s.name).is_none_or(|arity| tuples.insert(arity))),
    );
}

pub(super) fn extend_consts(into: &mut Vec<ConstDecl>, more: Vec<ConstDecl>) {
    let seen: HashSet<String> = into.iter().map(|c| c.name.clone()).collect();
    into.extend(more.into_iter().filter(|c| !seen.contains(&c.name)));
}

pub(super) fn build_verify_program(
    target_crate: &str,
    own_program: &Program,
    graph: &WorkspaceGraph,
    resolved_crates: &BTreeMap<String, ResolvedCrate>,
    source_map: &SourceMap,
    linked_root: bool,
) -> Result<(Program, Program), PkgError> {
    let closure = graph.transitive_closure(target_crate)?;
    let mut upstream = Program::default();
    let mut roots: Vec<String> = Vec::new();

    for dep in &closure {
        if dep == target_crate {
            continue;
        }
        let mut dep_own = resolved_crates[dep].composition_input().clone();
        let mangled_main = mangle(&graph.crates[dep].ident, "main");
        if dep_own.functions.iter().any(|f| f.name == "main") {
            rename_fn_in_program(&mut dep_own, "main", &mangled_main);
        }

        let public = |is_pub: bool, name: &String| is_pub.then(|| name.clone());
        roots.extend(
            dep_own
                .consts
                .iter()
                .filter_map(|c| public(c.is_pub, &c.name)),
        );
        roots.extend(
            dep_own
                .resources
                .iter()
                .filter_map(|r| public(r.is_pub, &r.name)),
        );
        roots.extend(
            dep_own
                .structs
                .iter()
                .filter_map(|x| public(x.is_pub, &x.name)),
        );
        roots.extend(
            dep_own
                .enums
                .iter()
                .filter_map(|e| public(e.is_pub, &e.name)),
        );
        roots.extend(
            dep_own
                .type_aliases
                .iter()
                .filter_map(|t| public(t.is_pub, &t.name)),
        );
        roots.extend(
            dep_own
                .ifaces
                .iter()
                .filter_map(|i| public(i.is_pub, &i.name)),
        );
        roots.extend(
            dep_own
                .functions
                .iter()
                .filter_map(|f| public(f.is_pub || (linked_root && f.is_extern_c), &f.name)),
        );
        roots.extend(
            dep_own
                .extern_fns
                .iter()
                .filter_map(|f| public(f.is_pub, &f.name)),
        );

        extend_consts(&mut upstream.consts, dep_own.consts);
        upstream.resources.extend(dep_own.resources);
        extend_structs(&mut upstream.structs, dep_own.structs);
        upstream.enums.extend(dep_own.enums);
        upstream.type_aliases.extend(dep_own.type_aliases);
        upstream.ifaces.extend(dep_own.ifaces);
        upstream.iface_impls.extend(dep_own.iface_impls);
        upstream.functions.extend(dep_own.functions);
        upstream.dispatch_tables.extend(dep_own.dispatch_tables);
        upstream.drops.extend(dep_own.drops);
        upstream.extern_fns.extend(dep_own.extern_fns);
    }

    let roots: Vec<&str> = roots.iter().map(String::as_str).collect();
    let live = reachable(&upstream, &roots);
    retain_live(&mut upstream, &live);

    let mut prog = upstream;
    let upstream_consts = prog.consts.len();
    let upstream_structs = prog.structs.len();
    let upstream_enums = prog.enums.len();
    let upstream_resources = prog.resources.len();
    let upstream_aliases = prog.type_aliases.len();
    let upstream_ifaces = prog.ifaces.len();
    let upstream_impls = prog.iface_impls.len();
    let upstream_drops = prog.drops.len();
    prog.consts.extend(own_program.consts.clone());
    prog.resources.extend(own_program.resources.clone());
    extend_structs(&mut prog.structs, own_program.structs.clone());
    prog.enums.extend(own_program.enums.clone());
    prog.type_aliases.extend(own_program.type_aliases.clone());
    prog.ifaces.extend(own_program.ifaces.clone());
    prog.iface_impls.extend(own_program.iface_impls.clone());
    prog.functions.extend(own_program.functions.clone());
    prog.drops.extend(own_program.drops.clone());
    prog.extern_fns.extend(own_program.extern_fns.clone());

    let own_imports = own_program
        .extern_fns
        .iter()
        .filter(|_| !linked_root)
        .map(|f| f.name.clone())
        .collect();
    unify_foreign_symbols(&mut prog, &own_imports)?;
    let upstream_functions = prog.functions.len() - own_program.functions.len();
    super::format::resolve(&mut prog, target_crate, source_map)?;
    opaque::check_resolved_program(&prog, &own_program.extern_fns, target_crate, source_map)?;
    check_resolved_pub_contract_calls(&prog, target_crate, source_map)?;

    let resolved = Program {
        imports: Vec::new(),
        uses: Vec::new(),
        consts: prog.consts[upstream_consts..].to_vec(),
        resources: prog.resources[upstream_resources..].to_vec(),
        structs: prog.structs[upstream_structs..].to_vec(),
        enums: prog.enums[upstream_enums..].to_vec(),
        type_aliases: prog.type_aliases[upstream_aliases..].to_vec(),
        ifaces: prog.ifaces[upstream_ifaces..].to_vec(),
        iface_impls: prog.iface_impls[upstream_impls..].to_vec(),
        functions: prog.functions[upstream_functions..].to_vec(),
        dispatch_tables: prog.functions[upstream_functions..]
            .iter()
            .filter_map(|f| {
                prog.dispatch_tables
                    .get(&f.name)
                    .map(|targets| (f.name.clone(), targets.clone()))
            })
            .collect(),
        drops: prog.drops[upstream_drops..].to_vec(),
        extern_fns: own_program.extern_fns.clone(),
    };
    Ok((prog, resolved))
}

pub(super) fn check_resolved_pub_contract_calls(
    prog: &Program,
    crate_name: &str,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let mut fn_vis: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
    for f in &prog.functions {
        fn_vis.insert(f.name.as_str(), (f.crate_name.as_str(), f.is_pub));
    }
    for f in &prog.extern_fns {
        fn_vis.insert(f.name.as_str(), (f.crate_name.as_str(), f.is_pub));
    }
    let check_expr = |e: &Expr, item_kind: &str, item_name: &str| -> Result<(), PkgError> {
        check_resolved_expr_pub_calls(e, crate_name, item_kind, item_name, &fn_vis, source_map)
    };
    for s in &prog.structs {
        if s.crate_name == crate_name && s.is_pub {
            for inv in &s.invariants {
                check_expr(inv, "struct", &s.name)?;
            }
            for m in &s.models {
                check_expr(&m.expr, "struct", &s.name)?;
            }
            for def in s.defaults.iter().chain(&s.field_ranges).flatten() {
                check_expr(def, "struct", &s.name)?;
            }
        }
    }
    for iface in &prog.ifaces {
        if iface.crate_name == crate_name && iface.is_pub {
            for m in &iface.methods {
                for p in &m.params {
                    if let Some(ref r) = p.refinement {
                        check_expr(r, "iface", &iface.name)?;
                    }
                }
                if let Some(ref r) = m.ret_refinement {
                    check_expr(r, "iface", &iface.name)?;
                }
                for r in &m.requires {
                    check_expr(r, "iface", &iface.name)?;
                }
                for e in &m.ensures {
                    check_expr(e, "iface", &iface.name)?;
                }
                if let Some(ref d) = m.decreases {
                    check_expr(d, "iface", &iface.name)?;
                }
            }
        }
    }
    for f in &prog.extern_fns {
        if f.crate_name == crate_name && f.is_pub {
            for expr in f.requires.iter().chain(&f.ensures) {
                check_expr(expr, "extern fn", &f.name)?;
            }
        }
    }
    for f in &prog.functions {
        if f.crate_name == crate_name && f.is_pub {
            for p in &f.params {
                if let Some(ref r) = p.refinement {
                    check_expr(r, "fn", &f.name)?;
                }
            }
            if let Some(ref r) = f.ret_refinement {
                check_expr(r, "fn", &f.name)?;
            }
            for r in &f.requires {
                check_expr(r, "fn", &f.name)?;
            }
            for e in &f.ensures {
                check_expr(e, "fn", &f.name)?;
            }
            if let Some(ref d) = f.decreases {
                check_expr(d, "fn", &f.name)?;
            }
        }
    }
    Ok(())
}

pub(super) fn check_resolved_expr_pub_calls(
    expr: &Expr,
    crate_name: &str,
    item_kind: &str,
    item_name: &str,
    fn_vis: &BTreeMap<&str, (&str, bool)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    match &expr.kind {
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => {
            for e in [lower, upper, body] {
                check_resolved_expr_pub_calls(
                    e, crate_name, item_kind, item_name, fn_vis, source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::Call { callee, args, .. } => {
            if let Some(&(owner_crate, is_pub)) = fn_vis.get(callee.as_str()) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' references private function/method '{}' from crate '{}'",
                            item_kind, item_name, callee, owner_crate
                        ),
                        crate_name,
                        expr.span,
                        source_map,
                        &format!(
                            "mark '{}' as `pub` in crate '{}' or make '{}' private",
                            callee, owner_crate, item_name
                        ),
                    ));
                }
            }
            for a in args {
                check_resolved_expr_pub_calls(
                    a, crate_name, item_kind, item_name, fn_vis, source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            check_resolved_expr_pub_calls(
                receiver, crate_name, item_kind, item_name, fn_vis, source_map,
            )?;
            for a in args {
                check_resolved_expr_pub_calls(
                    a, crate_name, item_kind, item_name, fn_vis, source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack = vec![expr];
            while let Some(cur) = stack.pop() {
                if let ExprKind::BinOp(_, l, r) = &cur.kind {
                    stack.push(r);
                    stack.push(l);
                } else {
                    check_resolved_expr_pub_calls(
                        cur, crate_name, item_kind, item_name, fn_vis, source_map,
                    )?;
                }
            }
            Ok(())
        }
        ExprKind::Index(l, r) => {
            check_resolved_expr_pub_calls(l, crate_name, item_kind, item_name, fn_vis, source_map)?;
            check_resolved_expr_pub_calls(r, crate_name, item_kind, item_name, fn_vis, source_map)
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => {
            check_resolved_expr_pub_calls(x, crate_name, item_kind, item_name, fn_vis, source_map)
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                check_resolved_expr_pub_calls(
                    x, crate_name, item_kind, item_name, fn_vis, source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                check_resolved_expr_pub_calls(
                    v, crate_name, item_kind, item_name, fn_vis, source_map,
                )?;
            }
            Ok(())
        }
        ExprKind::EnumVariant {
            payload: Some(p), ..
        } => check_resolved_expr_pub_calls(p, crate_name, item_kind, item_name, fn_vis, source_map),
        _ => Ok(()),
    }
}
