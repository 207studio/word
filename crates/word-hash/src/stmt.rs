use std::collections::HashMap;

use word_ast::ast::{Stmt, StmtKind, Subject};

use crate::canon::{hash_ownership, hash_type, hash_var_ref};
use crate::expr::{walk_expr, walk_refinement};
use crate::hasher::DomainHasher;
use crate::refs::{collect_type_refs, SymbolRefs};

pub(crate) fn hash_stmt(
    h: &mut DomainHasher,
    stmt: &Stmt,
    env: &mut HashMap<String, String>,
    next_local: &mut usize,
    refs: &mut SymbolRefs,
) {
    match &stmt.kind {
        StmtKind::GhostLet {
            name,
            ty,
            value,
            update,
        } => {
            if *update {
                h.write_tag("stmt:ghost_update");
                let (base, path) = name.split_once('.').unwrap_or((name, ""));
                hash_var_ref(h, base, env);
                h.write_str(path);
                walk_expr(h, value, env, refs);
                return;
            }
            h.write_tag("stmt:ghost_let");
            hash_type(h, ty);
            collect_type_refs(ty, refs);
            walk_expr(h, value, env, refs);
            env.insert(name.clone(), format!("$l{}", *next_local));
            *next_local += 1;
        }
        StmtKind::Let {
            name,
            ownership,
            ty,
            refinement,
            value,
        } => {
            h.write_tag("stmt:let");
            hash_ownership(h, *ownership);
            hash_type(h, ty);
            collect_type_refs(ty, refs);
            walk_expr(h, value, env, refs);
            let sym = format!("$l{}", *next_local);
            *next_local += 1;
            if let Some(r) = refinement {
                h.write_bool(true);
                walk_refinement(h, r, env, Subject::Binding((name, &sym)), refs);
            } else {
                h.write_bool(false);
            }
            env.insert(name.clone(), sym);
        }
        StmtKind::LetMatch {
            name,
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        } => {
            h.write_tag("stmt:let_match");
            hash_ownership(h, *ownership);
            hash_type(h, ty);
            collect_type_refs(ty, refs);
            walk_expr(h, scrutinee, env, refs);
            h.write_u64(arms.len() as u64);
            for arm in arms {
                if arm.inout {
                    h.write_tag("arm:inout");
                }
                if let Some(p) = &arm.pattern {
                    h.write_bool(true);
                    walk_expr(h, p, env, refs);
                } else {
                    h.write_bool(false);
                }
                let mut env_a = env.clone();
                if let Some(bind) = &arm.binding {
                    h.write_bool(true);
                    let sym = format!("$l{}", *next_local);
                    *next_local += 1;
                    env_a.insert(bind.clone(), sym);
                } else {
                    h.write_bool(false);
                }
                h.write_u64(arm.body.len() as u64);
                for s in &arm.body {
                    hash_stmt(h, s, &mut env_a, next_local, refs);
                }
            }
            let sym = format!("$l{}", *next_local);
            *next_local += 1;
            if let Some(r) = refinement {
                h.write_bool(true);
                walk_refinement(h, r, env, Subject::Binding((name, &sym)), refs);
            } else {
                h.write_bool(false);
            }
            env.insert(name.clone(), sym);
        }
        StmtKind::Assign { name, value } => {
            h.write_tag("stmt:assign");
            hash_var_ref(h, name, env);
            walk_expr(h, value, env, refs);
        }
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } => {
            h.write_tag("stmt:field_assign");
            hash_var_ref(h, target, env);
            h.write_u64(fields.len() as u64);
            for fld in fields {
                h.write_str(fld);
            }
            walk_expr(h, value, env, refs);
        }
        StmtKind::PlaceAssign { target, value } => {
            h.write_tag("stmt:place_assign");
            walk_expr(h, target, env, refs);
            walk_expr(h, value, env, refs);
        }
        StmtKind::IndexAssign {
            fields,
            array,
            index,
            value,
        } => {
            if fields.is_empty() {
                h.write_tag("stmt:idx_assign");
            } else {
                h.write_tag("stmt:idx_field_assign");
                crate::canon::hash_strs(h, fields);
            }
            hash_var_ref(h, array, env);
            walk_expr(h, index, env, refs);
            walk_expr(h, value, env, refs);
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            h.write_tag("stmt:if");
            walk_expr(h, cond, env, refs);
            h.write_u64(then_body.len() as u64);
            let mut env_t = env.clone();
            for s in then_body {
                hash_stmt(h, s, &mut env_t, next_local, refs);
            }
            h.write_tag("stmt:else");
            h.write_u64(else_body.len() as u64);
            let mut env_e = env.clone();
            for s in else_body {
                hash_stmt(h, s, &mut env_e, next_local, refs);
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            h.write_tag("stmt:match");
            walk_expr(h, scrutinee, env, refs);
            h.write_u64(arms.len() as u64);
            for arm in arms {
                if arm.inout {
                    h.write_tag("arm:inout");
                }
                if let Some(p) = &arm.pattern {
                    h.write_bool(true);
                    walk_expr(h, p, env, refs);
                } else {
                    h.write_bool(false);
                }
                let mut env_a = env.clone();
                if let Some(bind) = &arm.binding {
                    h.write_bool(true);
                    let sym = format!("$l{}", *next_local);
                    *next_local += 1;
                    env_a.insert(bind.clone(), sym);
                } else {
                    h.write_bool(false);
                }
                h.write_u64(arm.body.len() as u64);
                for s in &arm.body {
                    hash_stmt(h, s, &mut env_a, next_local, refs);
                }
            }
        }
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            h.write_tag("stmt:while");
            if test_prefix.is_empty() {
                walk_expr(h, cond, env, refs);
            } else {
                h.write_tag("test_prefix");
                h.write_u64(test_prefix.len() as u64);
                let mut test_env = env.clone();
                for s in test_prefix {
                    hash_stmt(h, s, &mut test_env, next_local, refs);
                }
                walk_expr(h, cond, &test_env, refs);
            }
            h.write_u64(invariants.len() as u64);
            for inv in invariants {
                walk_expr(h, inv, env, refs);
            }
            if let Some(dec) = decreases {
                h.write_bool(true);
                walk_expr(h, dec, env, refs);
            } else {
                h.write_bool(false);
            }
            h.write_u64(body.len() as u64);
            let mut env_b = env.clone();
            for s in body {
                hash_stmt(h, s, &mut env_b, next_local, refs);
            }
        }
        StmtKind::Break => h.write_tag("stmt:break"),
        StmtKind::Continue => h.write_tag("stmt:continue"),
        StmtKind::Return(e) => {
            h.write_tag("stmt:ret");
            walk_expr(h, e, env, refs);
        }
        StmtKind::Expr(e) => {
            h.write_tag("stmt:expr");
            walk_expr(h, e, env, refs);
        }
        StmtKind::Transition { var, new_state } => {
            h.write_tag("stmt:trans");
            hash_var_ref(h, var, env);
            h.write_str(new_state);
        }
        StmtKind::Consume { var } => {
            h.write_tag("stmt:consume");
            hash_var_ref(h, var, env);
        }
    }
}
