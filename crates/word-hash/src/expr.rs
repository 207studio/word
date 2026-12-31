use std::collections::HashMap;

use word_ast::ast::{
    Expr, ExprKind, FnDecl, RefinementKind, RefinementLifetime, RefinementOrigin, Subject, UnOp,
};

use crate::builtins::spawn_target;
use crate::canon::{hash_type, hash_types, hash_var_ref};
use crate::hasher::DomainHasher;
use crate::refs::{collect_type_refs, SymbolRefs};
use crate::stmt::hash_stmt;

pub(crate) fn hash_expr(h: &mut DomainHasher, e: &Expr, env: &HashMap<String, String>) {
    walk_expr(h, e, env, &mut SymbolRefs::default());
}

pub(crate) fn walk_expr(
    h: &mut DomainHasher,
    root: &Expr,
    env: &HashMap<String, String>,
    refs: &mut SymbolRefs,
) {
    walk_scoped(h, root, env, env, refs);
}

pub(crate) fn walk_refinement(
    h: &mut DomainHasher,
    root: &Expr,
    env: &HashMap<String, String>,
    subject: Subject<(&str, &str)>,
    refs: &mut SymbolRefs,
) {
    let mut predicate = env.clone();
    let symbol = match subject {
        Subject::Param((name, symbol)) | Subject::Binding((name, symbol)) => {
            predicate.insert(name.to_owned(), symbol.to_owned());
            symbol
        }
        Subject::Return(()) => {
            predicate.insert("ret".to_owned(), "$ret".to_owned());
            "$ret"
        }
        Subject::AliasParam => "$v",
    };
    predicate.insert("v".to_owned(), symbol.to_owned());
    walk_scoped(h, root, &predicate, env, refs);
}

fn hash_subject(h: &mut DomainHasher, subject: Subject) {
    h.write_tag(match subject {
        Subject::Param(()) => "subject:param",
        Subject::Binding(()) => "subject:binding",
        Subject::Return(()) => "subject:return",
        Subject::AliasParam => "subject:alias",
    });
}

fn hash_origin(h: &mut DomainHasher, origin: &RefinementOrigin) {
    h.write_tag(match origin.kind {
        RefinementKind::Predicate => "refinement:predicate",
        RefinementKind::Range => "refinement:range",
    });
    hash_subject(h, origin.subject);
    h.write_bool(origin.lifetime == RefinementLifetime::Persistent);
    h.write_u64(origin.bound_nodes.len() as u64);
}

fn walk_scoped(
    h: &mut DomainHasher,
    root: &Expr,
    env: &HashMap<String, String>,
    bounds: &HashMap<String, String>,
    refs: &mut SymbolRefs,
) {
    let mut pending = vec![root];
    while let Some(e) = pending.pop() {
        match &e.kind {
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } => {
                h.write_tag("expr:quantifier");
                h.write_bool(*forall);
                h.write_bool(*inclusive);
                walk_expr(h, lower, env, refs);
                walk_expr(h, upper, env, refs);
                let mut scope = env.clone();
                let depth = env
                    .values()
                    .filter_map(|s| s.strip_prefix("$q")?.parse::<usize>().ok())
                    .max()
                    .unwrap_or(0)
                    + 1;
                scope.insert(binder.clone(), format!("$q{depth}"));
                walk_expr(h, body, &scope, refs);
            }
            ExprKind::Int(v) => {
                h.write_tag("expr:int");
                h.write_i64(*v);
            }
            ExprKind::SpecInt(value) => {
                h.write_tag("expr:spec_int");
                h.write_bytes(&value.0.to_le_bytes());
            }
            ExprKind::RefSubject(site) => {
                h.write_tag("expr:ref_subject");
                hash_subject(h, site.subject);
            }
            ExprKind::Bool(b) => {
                h.write_tag("expr:bool");
                h.write_bool(*b);
            }
            ExprKind::Str(s) => {
                h.write_tag("expr:str");
                h.write_str(s);
            }
            ExprKind::Unit => h.write_tag("expr:unit"),
            ExprKind::Float(bits) => {
                h.write_tag("expr:float");
                h.write_u64(*bits);
            }
            ExprKind::Cast(x, ty) => {
                h.write_tag("expr:cast");
                hash_type(h, ty);
                collect_type_refs(ty, refs);
                pending.push(x);
            }
            ExprKind::Var(v) => {
                h.write_tag("expr:var");
                hash_var_ref(h, v, env);
                if !env.contains_key(v) {
                    refs.free_vars.insert(v.clone());
                }
            }
            ExprKind::BinOp(op, l, r) => {
                if let Some(range) = e.range_spec() {
                    hash_origin(h, &RefinementOrigin::range(range.subject, &range.origin));
                    h.write_bool(range.upper_closed);
                    let empty = HashMap::new();
                    let scope = if range.subject == Subject::AliasParam {
                        &empty
                    } else {
                        bounds
                    };
                    walk_expr(h, range.lower, scope, refs);
                    walk_expr(h, range.upper, scope, refs);
                    continue;
                }
                h.write_tag("expr:binop");
                h.write_str(op.sym());
                pending.push(r);
                pending.push(l);
            }
            ExprKind::UnOp(op, x) => {
                h.write_tag("expr:unop");
                h.write_str(match op {
                    UnOp::Neg => "neg",
                    UnOp::Not => "not",
                });
                pending.push(x);
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                if let Some(local) = env.get(callee) {
                    h.write_tag("expr:static_apply");
                    h.write_str(local);
                } else {
                    h.write_tag("expr:call");
                    refs.write_callee(h, callee);
                    refs.callees.insert(callee.clone());
                    refs.callees.extend(
                        spawn_target(callee, args)
                            .into_iter()
                            .filter(|n| !env.contains_key(n)),
                    );
                }
                hash_types(h, type_args);
                let forwarded = |arg: &Expr| matches!(&arg.kind, ExprKind::Var(v) if env.get(v).is_some_and(|s| s == "$forwarded"));
                let mut args = args.as_slice();
                while args.first().is_some_and(forwarded) {
                    args = &args[1..];
                }
                while args.last().is_some_and(forwarded) {
                    args = &args[..args.len() - 1];
                }
                h.write_u64(args.len() as u64);
                if let Some((iname, _)) = callee
                    .strip_prefix("__iface::")
                    .and_then(|rest| rest.rsplit_once("::"))
                {
                    refs.ifaces.insert(iname.to_string());
                }
                for ty in type_args {
                    collect_type_refs(ty, refs);
                }
                pending.extend(args.iter().rev());
            }
            ExprKind::ArrayLit(xs) => {
                h.write_tag("expr:arr_lit");
                h.write_u64(xs.len() as u64);
                pending.extend(xs.iter().rev());
            }
            ExprKind::ArrayRepeat(val, n) => {
                h.write_tag("expr:arr_repeat");
                h.write_u64(*n as u64);
                pending.push(val);
            }
            ExprKind::ArrayRepeatConst(val, const_name) => {
                h.write_tag("expr:arr_repeat_const");
                h.write_str(const_name);
                refs.explicit_consts.insert(const_name.clone());
                pending.push(val);
            }
            ExprKind::Index(a, i) => {
                h.write_tag("expr:idx");
                pending.push(i);
                pending.push(a);
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                h.write_tag("expr:struct_lit");
                h.write_type_name(name);
                hash_types(h, type_args);
                h.write_u64(fields.len() as u64);
                refs.types.insert(name.clone());
                for ty in type_args {
                    collect_type_refs(ty, refs);
                }
                for (k, _) in fields {
                    h.write_str(k);
                }
                pending.extend(fields.iter().rev().map(|(_, v)| v));
            }
            ExprKind::FieldAccess(base, field) => {
                h.write_tag("expr:field_access");
                h.write_str(field);
                pending.push(base);
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                h.write_tag("expr:enum_variant");
                h.write_type_name(enum_name);
                hash_types(h, type_args);
                h.write_str(variant);
                h.write_bool(payload.is_some());
                refs.types.insert(enum_name.clone());
                for ty in type_args {
                    collect_type_refs(ty, refs);
                }
                pending.extend(payload.as_deref());
            }
            ExprKind::NewResource { name, state } => {
                h.write_tag("expr:new_resource");
                h.write_str(name);
                h.write_str(state);
                refs.resources.insert(name.clone());
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                h.write_tag("expr:method_call");
                refs.write_callee(h, method);
                hash_types(h, type_args);
                h.write_u64(args.len() as u64);
                refs.callees.insert(method.clone());
                for ty in type_args {
                    collect_type_refs(ty, refs);
                }
                pending.extend(args.iter().rev());
                pending.push(receiver);
            }
            ExprKind::Closure(c) => {
                refs.has_closure = true;
                h.write_tag("expr:closure");
                h.write_bool(c.move_kw);
                h.write_u64(c.params.len() as u64);
                let mut inner = env.clone();
                let mut next = next_fresh_local_id(env);
                for p in &c.params {
                    crate::canon::hash_ownership(h, p.ownership);
                    h.write_bool(p.ty.is_some());
                    if let Some(ty) = &p.ty {
                        hash_type(h, ty);
                        collect_type_refs(ty, refs);
                    }
                    crate::contract::hash_range(h, p.refinement);
                    inner.insert(p.name.clone(), format!("$l{next}"));
                    next += 1;
                }
                h.write_bool(c.result_hint.is_some());
                if let Some(r) = &c.result_hint {
                    hash_type(h, &r.ty);
                    collect_type_refs(&r.ty, refs);
                    crate::contract::hash_range(h, r.refinement);
                }
                match &c.body {
                    word_ast::ClosureBody::Expr(e) => {
                        h.write_tag("closure:expr");
                        walk_expr(h, e, &inner, refs);
                    }
                    word_ast::ClosureBody::Block(body) => {
                        h.write_tag("closure:block");
                        h.write_u64(body.len() as u64);
                        for s in body {
                            hash_stmt(h, s, &mut inner, &mut next, refs);
                        }
                    }
                }
            }
            ExprKind::Try(x) => {
                h.write_tag("expr:try");
                pending.push(x);
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                h.write_tag("expr:if_expr");
                let mut next = next_fresh_local_id(env);
                let mut env2 = env.clone();
                h.write_u64(then_body.len() as u64);
                for s in then_body {
                    hash_stmt(h, s, &mut env2, &mut next, refs);
                }
                let mut env3 = env.clone();
                h.write_u64(else_body.len() as u64);
                for s in else_body {
                    hash_stmt(h, s, &mut env3, &mut next, refs);
                }
                pending.push(cond);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                h.write_tag("expr:match_expr");
                let mut next = next_fresh_local_id(env);
                h.write_u64(arms.len() as u64);
                for a in arms {
                    if a.inout {
                        h.write_tag("arm:inout");
                    }
                    if let Some(p) = &a.pattern {
                        h.write_bool(true);
                        walk_expr(h, p, env, refs);
                    } else {
                        h.write_bool(false);
                    }
                    let mut env2 = env.clone();
                    if let Some(bind) = &a.binding {
                        h.write_bool(true);
                        let sym = format!("$l{}", next);
                        next += 1;
                        env2.insert(bind.clone(), sym);
                    } else {
                        h.write_bool(false);
                    }
                    h.write_u64(a.body.len() as u64);
                    for s in &a.body {
                        hash_stmt(h, s, &mut env2, &mut next, refs);
                    }
                }
                pending.push(scrutinee);
            }
        }
    }
}

fn next_fresh_local_id(env: &HashMap<String, String>) -> usize {
    let mut max_id = 0usize;
    for sym in env.values() {
        if let Some(rest) = sym.strip_prefix("$l") {
            if let Ok(n) = rest.parse::<usize>() {
                max_id = max_id.max(n + 1);
            }
        }
    }
    max_id
}

/// Returns the sorted, deduplicated list of callees invoked in `f`'s body.
pub fn collect_fn_callees(f: &FnDecl) -> Vec<String> {
    let mut h = DomainHasher::new("DUMMY");
    let mut env = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.clone(), format!("$p{i}")))
        .collect();
    let mut next_local = 0usize;
    let mut refs = SymbolRefs::default();
    for s in &f.body {
        hash_stmt(&mut h, s, &mut env, &mut next_local, &mut refs);
    }
    refs.callees.into_iter().collect()
}
