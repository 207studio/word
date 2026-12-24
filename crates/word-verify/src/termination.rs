use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;

use crate::cap::fn_canonical_key;

#[derive(Debug, Clone, Default)]
pub(crate) struct CallGraph {
    pub(crate) fn_scc_id: BTreeMap<String, usize>,
    pub(crate) recursive_sccs: BTreeSet<usize>,
}

impl CallGraph {
    pub(crate) fn build(program: &Program) -> Self {
        let mut fn_sigs: HashMap<String, String> = HashMap::new();
        for f in &program.functions {
            let key = fn_canonical_key(f);
            fn_sigs.insert(key.clone(), key.clone());
            fn_sigs.entry(f.name.clone()).or_insert(key);
        }

        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for f in &program.functions {
            let key = fn_canonical_key(f);
            let edges = adj.entry(key).or_default();
            collect_stmt_calls(&f.crate_name, &f.body, &fn_sigs, edges);
        }

        let mut index = 0usize;
        let mut indices: BTreeMap<String, usize> = BTreeMap::new();
        let mut lowlink: BTreeMap<String, usize> = BTreeMap::new();
        let mut on_stack: BTreeSet<String> = BTreeSet::new();
        let mut stack: Vec<String> = Vec::new();
        let mut fn_scc_id: BTreeMap<String, usize> = BTreeMap::new();
        let mut recursive_sccs: BTreeSet<usize> = BTreeSet::new();
        let mut next_scc = 0usize;

        let nodes: Vec<String> = adj.keys().cloned().collect();
        struct Frame {
            v: String,
            neighbors: Vec<String>,
            pos: usize,
        }
        for start in nodes {
            if indices.contains_key(&start) {
                continue;
            }
            let mut call_stack: Vec<Frame> = Vec::new();
            let enter = |v: String,
                         adj: &BTreeMap<String, BTreeSet<String>>,
                         index: &mut usize,
                         indices: &mut BTreeMap<String, usize>,
                         lowlink: &mut BTreeMap<String, usize>,
                         on_stack: &mut BTreeSet<String>,
                         stack: &mut Vec<String>,
                         call_stack: &mut Vec<Frame>| {
                let vi = *index;
                *index += 1;
                indices.insert(v.clone(), vi);
                lowlink.insert(v.clone(), vi);
                stack.push(v.clone());
                on_stack.insert(v.clone());
                let neighbors = adj
                    .get(&v)
                    .map(|ns| ns.iter().cloned().collect())
                    .unwrap_or_default();
                call_stack.push(Frame { v, neighbors, pos: 0 });
            };
            enter(
                start,
                &adj,
                &mut index,
                &mut indices,
                &mut lowlink,
                &mut on_stack,
                &mut stack,
                &mut call_stack,
            );
            while let Some(frame) = call_stack.last_mut() {
                if frame.pos < frame.neighbors.len() {
                    let w = frame.neighbors[frame.pos].clone();
                    frame.pos += 1;
                    if !indices.contains_key(&w) {
                        enter(
                            w,
                            &adj,
                            &mut index,
                            &mut indices,
                            &mut lowlink,
                            &mut on_stack,
                            &mut stack,
                            &mut call_stack,
                        );
                    } else if on_stack.contains(&w) {
                        let iw = indices[&w];
                        let lv = lowlink[&frame.v];
                        if iw < lv {
                            lowlink.insert(frame.v.clone(), iw);
                        }
                    }
                } else {
                    let done = call_stack.pop().unwrap();
                    let lv = lowlink[&done.v];
                    if lv == indices[&done.v] {
                        let scc_id = next_scc;
                        next_scc += 1;
                        let mut members = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack.remove(&w);
                            fn_scc_id.insert(w.clone(), scc_id);
                            members.push(w.clone());
                            if w == done.v {
                                break;
                            }
                        }
                        let is_rec = members.len() > 1
                            || (members.len() == 1
                                && adj
                                    .get(&members[0])
                                    .map(|ns| ns.contains(&members[0]))
                                    .unwrap_or(false));
                        if is_rec {
                            recursive_sccs.insert(scc_id);
                        }
                    }
                    if let Some(parent) = call_stack.last() {
                        let plv = lowlink[&parent.v];
                        if lv < plv {
                            lowlink.insert(parent.v.clone(), lv);
                        }
                    }
                }
            }
        }

        Self {
            fn_scc_id,
            recursive_sccs,
        }
    }

    pub(crate) fn is_recursive(&self, fn_key: &str) -> bool {
        self.fn_scc_id
            .get(fn_key)
            .map(|id| self.recursive_sccs.contains(id))
            .unwrap_or(false)
    }

    pub(crate) fn in_same_recursive_scc(&self, caller_key: &str, callee_key: &str) -> bool {
        match (self.fn_scc_id.get(caller_key), self.fn_scc_id.get(callee_key)) {
            (Some(a), Some(b)) if a == b => self.recursive_sccs.contains(a),
            _ => false,
        }
    }
}

fn resolve_key(caller_crate: &str, callee: &str, fn_sigs: &HashMap<String, String>) -> Option<String> {
    if !callee.contains("::") && !caller_crate.is_empty() {
        let same_crate = format!("{}::{}", caller_crate, callee);
        if let Some(k) = fn_sigs.get(&same_crate) {
            return Some(k.clone());
        }
    }
    fn_sigs.get(callee).cloned()
}

fn collect_stmt_calls(
    caller_crate: &str,
    stmts: &[Stmt],
    fn_sigs: &HashMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => collect_expr_calls(caller_crate, value, fn_sigs, out),
            StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_calls(caller_crate, index, fn_sigs, out);
                collect_expr_calls(caller_crate, value, fn_sigs, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_calls(caller_crate, cond, fn_sigs, out);
                collect_stmt_calls(caller_crate, then_body, fn_sigs, out);
                collect_stmt_calls(caller_crate, else_body, fn_sigs, out);
            }
            StmtKind::Match { scrutinee, arms } | StmtKind::LetMatch { scrutinee, arms, .. } => {
                collect_expr_calls(caller_crate, scrutinee, fn_sigs, out);
                for arm in arms {
                    collect_stmt_calls(caller_crate, &arm.body, fn_sigs, out);
                }
            }
            StmtKind::While { cond, body, .. } => {
                collect_expr_calls(caller_crate, cond, fn_sigs, out);
                collect_stmt_calls(caller_crate, body, fn_sigs, out);
            }
            StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
        }
    }
}

fn collect_expr_calls(
    caller_crate: &str,
    expr: &Expr,
    fn_sigs: &HashMap<String, String>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                collect_expr_calls(caller_crate, a, fn_sigs, out);
            }
            if let Some(k) = resolve_key(caller_crate, callee, fn_sigs) {
                out.insert(k);
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            collect_expr_calls(caller_crate, l, fn_sigs, out);
            collect_expr_calls(caller_crate, r, fn_sigs, out);
        }
        ExprKind::UnOp(_, e)
        | ExprKind::Cast(e, _)
        | ExprKind::FieldAccess(e, _)
        | ExprKind::ArrayRepeat(e, _)
        | ExprKind::ArrayRepeatConst(e, _) => {
            collect_expr_calls(caller_crate, e, fn_sigs, out);
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_expr_calls(caller_crate, e, fn_sigs, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                collect_expr_calls(caller_crate, e, fn_sigs, out);
            }
        }
        ExprKind::EnumVariant { payload: Some(p), .. } => {
            collect_expr_calls(caller_crate, p, fn_sigs, out);
        }
        _ => {}
    }
}
