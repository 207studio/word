use crate::{fn_canonical_key, hir_view::HirView, summary::field_path};
use std::collections::{BTreeMap, BTreeSet};
use word_ast::*;

pub(crate) type Bounds = BTreeMap<String, BTreeMap<String, i128>>;

pub(crate) fn captured(f: &FnDecl, p: &Param) -> bool {
    f.mono_origin.is_some()
        && matches!(p.ty, Type::Slice(_))
        && (is_closure_body_name(&f.name)
            || is_static_instance_name(&f.name)
                && (p.name.starts_with("__env_") || p.name.contains("$slice")))
}

fn slice_bound_param(f: &FnDecl, p: &Param) -> bool {
    f.mono_origin.is_some()
        && matches!(p.ty, Type::Slice(_))
        && (is_closure_body_name(&f.name)
            || is_static_instance_name(&f.name)
                && (p.name.starts_with("__env_") || p.name.contains("$slice")))
}

fn minimum(req: &Expr) -> Option<(String, i128)> {
    let ExprKind::BinOp(op, l, r) = &req.kind else {
        return None;
    };
    let (path, value) = match op {
        BinOp::Gt | BinOp::Ge => (l, r),
        BinOp::Lt | BinOp::Le => (r, l),
        BinOp::Eq if l.pattern_integer().is_some() => (r, l),
        BinOp::Eq => (l, r),
        _ => return None,
    };
    let path = field_path(path)?;
    let n = value
        .pattern_integer()?
        .checked_add(i128::from(matches!(op, BinOp::Lt | BinOp::Gt)))?;
    let base = path.strip_suffix(".len")?;
    (n > 0).then(|| (base.to_owned(), n))
}

fn literal_length(value: &Expr) -> Option<i128> {
    let n = match &value.kind {
        ExprKind::Str(text) => text.len() as i128,
        ExprKind::Call { callee, args, .. } => {
            let [_, lo, end] = args.as_slice() else {
                return None;
            };
            let end = end.pattern_integer()?;
            match callee.as_str() {
                "slice.from_array" => end,
                "slice.sub" | "slice.subslice" => end.checked_sub(lo.pattern_integer()?)?,
                _ => return None,
            }
        }
        _ => return None,
    };
    (n > 0).then_some(n)
}

fn local_bindings(f: &FnDecl) -> (BTreeMap<&str, &Expr>, BTreeSet<&str>) {
    let mut names: BTreeSet<_> = f.params.iter().map(|p| p.name.as_str()).collect();
    let mut unstable = BTreeSet::new();
    let mut locals = BTreeMap::new();
    let mut blocks = vec![f.body.as_slice()];
    while let Some(block) = blocks.pop() {
        for stmt in block {
            blocks.extend(word_cap::items::child_blocks(stmt));
            match &stmt.kind {
                StmtKind::Let { name, value, .. } => {
                    if !names.insert(name) {
                        unstable.insert(name.as_str());
                    }
                    locals.insert(name.as_str(), value);
                }
                StmtKind::Assign { name, .. }
                | StmtKind::LetMatch { name, .. }
                | StmtKind::FieldAssign { target: name, .. } => {
                    unstable.insert(name.as_str());
                }
                _ => {}
            }
        }
    }
    (locals, unstable)
}

pub(crate) fn collect(program: &Program, view: &HirView<'_>) -> Bounds {
    if !program
        .functions
        .iter()
        .any(|f| is_closure_body_name(&f.name))
    {
        return Bounds::new();
    }
    let mut seeds = BTreeMap::<(String, String), i128>::new();
    let mut targets = BTreeSet::new();
    let mut incoming = BTreeMap::<(String, String), Vec<Option<(String, String)>>>::new();
    for f in &program.functions {
        let owner = fn_canonical_key(f);
        let (locals, unstable) = local_bindings(f);
        let stable = |path: &str| !unstable.contains(path.split('.').next().unwrap_or(path));
        for (path, n) in word_verify_contracts::requirements(&f.requires).filter_map(minimum) {
            if !stable(&path) {
                continue;
            }
            let entry = seeds.entry((owner.clone(), path)).or_default();
            if *entry < n {
                *entry = n;
            }
        }
        for (name, value) in locals {
            if !stable(name) {
                continue;
            }
            let key = (owner.clone(), name.to_owned());
            if let Some(n) = literal_length(value) {
                seeds.insert(key, n);
            } else if let Some(path) = field_path(value).filter(|p| stable(p)) {
                incoming
                    .entry(key)
                    .or_default()
                    .push(Some((owner.clone(), path)));
            }
        }
        let mut stack = Vec::new();
        word_verify_contracts::contract_stmt_exprs(&f.body, &mut stack);
        while let Some(e) = stack.pop() {
            stack.extend(crate::own::children(e));
            let ExprKind::Call { callee, args, .. } = &e.kind else {
                continue;
            };
            let Some(sig) = view.sig_named(&f.crate_name, callee) else {
                continue;
            };
            let callee_key = fn_canonical_key(&sig);
            for (param, arg) in sig.params.iter().zip(args) {
                if slice_bound_param(&sig, param) {
                    let src = field_path(arg)
                        .filter(|p| stable(p))
                        .map(|path| (owner.clone(), path));
                    let key = (callee_key.clone(), param.name.clone());
                    targets.insert(key.clone());
                    incoming.entry(key).or_default().push(src);
                }
            }
        }
    }
    let mut known = seeds.clone();
    loop {
        let mut changed = false;
        for (target, sources) in &incoming {
            let mut min_bound: Option<i128> = None;
            for src in sources {
                let b = src
                    .as_ref()
                    .and_then(|key| known.get(key).copied())
                    .unwrap_or(0);
                min_bound = Some(min_bound.map_or(b, |cur| cur.min(b)));
            }
            let next = min_bound
                .unwrap_or(0)
                .max(seeds.get(target).copied().unwrap_or(0));
            let cur = known.get(target).copied().unwrap_or(0);
            if next > cur {
                known.insert(target.clone(), next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut bounds = Bounds::new();
    for target in targets {
        if let Some(&n) = known.get(&target) {
            if n > 0 {
                bounds.entry(target.0).or_default().insert(target.1, n);
            }
        }
    }
    bounds
}
