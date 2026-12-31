use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;

use crate::cap::fn_canonical_key;

mod descent;
mod repair;
mod structural;
#[cfg(test)]
mod tests;

pub fn has_recursive_calls(program: &Program) -> bool {
    !runtime_recursive_functions(program).is_empty()
}

pub fn runtime_recursive_functions(program: &Program) -> BTreeSet<String> {
    let (items, _) = word_cap::items::build(program);
    let graph = CallGraph::build(&items);
    items
        .functions()
        .filter(|(f, _)| !f.is_proof())
        .map(|(f, _)| fn_canonical_key(f))
        .filter(|key| graph.is_recursive(key))
        .collect()
}

pub fn recursive_functions(program: &Program) -> BTreeSet<String> {
    let (items, _) = word_cap::items::build(program);
    let graph = CallGraph::build(&items);
    graph.stack_assumptions(&items)
}

#[derive(Debug, Clone, Default)]
pub(crate) struct CallGraph {
    pub(crate) fn_scc_id: BTreeMap<String, usize>,
    pub(crate) recursive_sccs: BTreeSet<usize>,
    implicit_drops: BTreeMap<String, BTreeSet<String>>,
    pub(crate) edges: BTreeMap<String, BTreeSet<String>>,
}

struct Scan<'p> {
    locals: Vec<String>,
    fn_sigs: &'p HashMap<String, String>,
    structs: &'p [StructDecl],
    expanded: BTreeSet<(String, String, String)>,
}

impl<'p> Scan<'p> {
    fn struct_decl(&self, crate_name: &str, name: &str) -> Option<&'p StructDecl> {
        let (owner, base) = name.rsplit_once("::").unwrap_or((crate_name, name));
        self.structs
            .iter()
            .find(|s| s.name == base && s.crate_name == owner)
            .or_else(|| {
                self.structs
                    .iter()
                    .find(|s| s.name == base || s.name == name)
            })
    }
}

impl CallGraph {
    pub(crate) fn build(items: &word_cap::items::Items<'_>) -> Self {
        let mut fn_sigs: HashMap<String, String> = HashMap::new();
        for (f, _) in items.functions() {
            let key = fn_canonical_key(f);
            fn_sigs.insert(key.clone(), key.clone());
            fn_sigs.entry(f.name.clone()).or_insert(key);
        }

        let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut implicit_drops = BTreeMap::new();
        for (f, implicit) in items.functions() {
            let key = fn_canonical_key(f);
            let edges = adj.entry(key.clone()).or_default();
            let mut scan = Scan {
                locals: f.params.iter().map(|p| p.name.clone()).collect(),
                fn_sigs: &fn_sigs,
                structs: &items.program.structs,
                expanded: BTreeSet::new(),
            };
            collect_stmt_calls(&f.crate_name, &f.body, &mut scan, edges);
            let glue = edges.is_empty() && items.generics.drop_types.contains_key(&key);
            collect_stmt_calls(&f.crate_name, implicit, &mut scan, edges);
            if glue && !edges.is_empty() {
                if let Some(targets) = edges
                    .iter()
                    .map(|k| items.generics.drop_types.get(k).cloned())
                    .collect::<Option<_>>()
                {
                    implicit_drops.insert(key, targets);
                }
            }
        }

        let (fn_scc_id, recursive_sccs) = Self::components(&adj);
        Self {
            fn_scc_id,
            recursive_sccs,
            implicit_drops,
            edges: adj,
        }
    }

    pub(crate) fn components(
        adj: &BTreeMap<String, BTreeSet<String>>,
    ) -> (BTreeMap<String, usize>, BTreeSet<usize>) {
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
                call_stack.push(Frame {
                    v,
                    neighbors,
                    pos: 0,
                });
            };
            enter(
                start,
                adj,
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
                            adj,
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

        (fn_scc_id, recursive_sccs)
    }

    pub(crate) fn stack_assumptions(&self, items: &word_cap::items::Items<'_>) -> BTreeSet<String> {
        let mut unbounded = BTreeSet::new();
        for (f, _) in items.functions().filter(|(f, _)| !f.is_proof()) {
            let key = fn_canonical_key(f);
            if !self.is_recursive(&key) {
                continue;
            }
            let bounded = !f.effects.iter().any(|effect| effect == "diverge")
                && f.decreases
                    .as_ref()
                    .and_then(|expr| crate::closures::lengths::entry_bounds(items.program, f, expr))
                    .is_some_and(|(lo, hi)| lo >= 0 && hi <= 256);
            if !bounded {
                unbounded.insert(key);
            }
        }
        unbounded
    }

    pub(crate) fn is_recursive(&self, fn_key: &str) -> bool {
        self.fn_scc_id
            .get(fn_key)
            .map(|id| self.recursive_sccs.contains(id))
            .unwrap_or(false)
    }

    pub(crate) fn in_same_recursive_scc(&self, caller_key: &str, callee_key: &str) -> bool {
        match (
            self.fn_scc_id.get(caller_key),
            self.fn_scc_id.get(callee_key),
        ) {
            (Some(a), Some(b)) if a == b => self.recursive_sccs.contains(a),
            _ => false,
        }
    }
}

fn resolve_key(
    caller_crate: &str,
    callee: &str,
    fn_sigs: &HashMap<String, String>,
) -> Option<String> {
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
    scan: &mut Scan<'_>,
    out: &mut BTreeSet<String>,
) {
    let mark = scan.locals.len();
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::GhostLet { value, .. }
            | StmtKind::Let { value, .. }
            | StmtKind::Assign { value, .. }
            | StmtKind::FieldAssign { value, .. }
            | StmtKind::Return(value)
            | StmtKind::Expr(value) => collect_expr_calls(caller_crate, value, scan, out),
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                collect_expr_calls(caller_crate, index, scan, out);
                collect_expr_calls(caller_crate, value, scan, out);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_expr_calls(caller_crate, cond, scan, out);
                collect_stmt_calls(caller_crate, then_body, scan, out);
                collect_stmt_calls(caller_crate, else_body, scan, out);
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                collect_expr_calls(caller_crate, scrutinee, scan, out);
                collect_arm_calls(caller_crate, arms, scan, out);
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                collect_stmt_calls(caller_crate, test_prefix, scan, out);
                collect_expr_calls(caller_crate, cond, scan, out);
                collect_stmt_calls(caller_crate, body, scan, out);
            }
            StmtKind::Continue
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
        if let StmtKind::Let { name, .. }
        | StmtKind::LetMatch { name, .. }
        | StmtKind::GhostLet {
            name,
            update: false,
            ..
        } = &stmt.kind
        {
            scan.locals.push(name.clone());
        }
    }
    scan.locals.truncate(mark);
}

fn collect_arm_calls(
    caller_crate: &str,
    arms: &[MatchArm],
    scan: &mut Scan<'_>,
    out: &mut BTreeSet<String>,
) {
    let mark = scan.locals.len();
    for arm in arms {
        scan.locals.extend(arm.binding.iter().cloned());
        collect_stmt_calls(caller_crate, &arm.body, scan, out);
        scan.locals.truncate(mark);
    }
}

fn collect_expr_calls(
    caller_crate: &str,
    expr: &Expr,
    scan: &mut Scan<'_>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            for a in args {
                collect_expr_calls(caller_crate, a, scan, out);
            }
            if scan.locals.iter().rev().any(|name| name == callee) {
                return;
            }
            if let Some(k) = resolve_key(caller_crate, callee, scan.fn_sigs) {
                out.insert(k);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            for (_, e) in fields {
                collect_expr_calls(caller_crate, e, scan, out);
            }
            let Some(decl) = scan.struct_decl(caller_crate, name) else {
                return;
            };
            for ((field, _), default) in decl.fields.iter().zip(&decl.defaults) {
                let Some(default) = default else { continue };
                if !fields.iter().any(|(n, _)| n == field)
                    && scan.expanded.insert((
                        decl.crate_name.clone(),
                        decl.name.clone(),
                        field.clone(),
                    ))
                {
                    let locals = std::mem::take(&mut scan.locals);
                    collect_expr_calls(&decl.crate_name, default, scan, out);
                    scan.locals = locals;
                }
            }
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_calls(caller_crate, cond, scan, out);
            collect_stmt_calls(caller_crate, then_body, scan, out);
            collect_stmt_calls(caller_crate, else_body, scan, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_calls(caller_crate, scrutinee, scan, out);
            collect_arm_calls(caller_crate, arms, scan, out);
        }
        _ => {
            for child in crate::own::children(expr) {
                collect_expr_calls(caller_crate, child, scan, out);
            }
        }
    }
}
