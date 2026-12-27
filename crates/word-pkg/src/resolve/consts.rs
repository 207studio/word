use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{BinOp, ConstDecl, Expr, ExprKind, Span, Type, UnOp};
use word_ast::sourcemap::SourceMap;
use word_parse::fold_module_consts;
use word_parse::lexer::{Token, TokenKind};

use super::aliases::referenced_names;
use super::errors::{extract_line_col, span_error};
use super::symbols::{FileScope, RawCatalog, RawSymKind, ResolvedExports, TokenizedFile};
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

pub(super) type ConstValues = BTreeMap<String, ExprKind>;

pub(super) fn declared_const_names(tokens: &[Token]) -> BTreeSet<String> {
    tokens
        .windows(2)
        .filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
            (TokenKind::Const, TokenKind::Ident(name)) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

pub(super) fn imported_const_values(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    scope: &FileScope,
    crate_exports: &BTreeMap<String, ResolvedExports>,
) -> ConstValues {
    let exported = |dep: &str, sym: &str| {
        crate_exports
            .get(dep)
            .and_then(|exp| exp.pub_const_values.get(sym))
    };
    let mut values = ConstValues::new();
    for dep in &spec.deps {
        let ident = &graph.crates[dep].ident;
        for (name, value) in crate_exports
            .get(dep)
            .iter()
            .flat_map(|e| &e.pub_const_values)
        {
            values.insert(format!("{ident}::{name}"), value.clone());
        }
    }
    for (name, candidates) in &scope.wildcard {
        let mut consts = candidates
            .iter()
            .filter(|(dep, _, kind)| *kind == RawSymKind::Const && dep != &spec.name);
        if let (Some((dep, sym, _)), None) = (consts.next(), consts.next()) {
            if let Some(value) = exported(dep, sym) {
                values.insert(name.clone(), value.clone());
            }
        }
    }
    for (name, entries) in &scope.explicit {
        if let Some((dep, sym, _)) = entries
            .iter()
            .find(|(dep, _, kind)| *kind == RawSymKind::Const && dep != &spec.name)
        {
            match exported(dep, sym) {
                Some(value) => values.insert(name.clone(), value.clone()),
                None => values.remove(name),
            };
        }
    }
    values
}

pub(super) fn bind_crate_consts(into: &mut ConstValues, ident: &str, crate_consts: &ConstValues) {
    for (name, value) in crate_consts {
        into.insert(name.clone(), value.clone());
        into.insert(format!("{ident}::{name}"), value.clone());
    }
}

pub(super) fn module_const_scopes(
    spec: &CrateSpec,
    graph: &WorkspaceGraph,
    files: &[TokenizedFile],
    file_scopes: &[FileScope],
    crate_exports: &BTreeMap<String, ResolvedExports>,
) -> (ConstValues, Vec<ConstValues>) {
    let declared: Vec<BTreeSet<String>> = files
        .iter()
        .map(|tf| declared_const_names(&tf.tokens))
        .collect();
    let mut imported: Vec<ConstValues> = file_scopes
        .iter()
        .map(|scope| imported_const_values(spec, graph, scope, crate_exports))
        .collect();
    for values in &mut imported {
        values.retain(|name, _| !declared.iter().any(|names| names.contains(name)));
    }
    let mut crate_consts = ConstValues::new();
    loop {
        let before = crate_consts.len();
        for ((tf, names), imports) in files.iter().zip(&declared).zip(&imported) {
            if names.iter().all(|name| crate_consts.contains_key(name)) {
                continue;
            }
            let mut known = imports.clone();
            bind_crate_consts(&mut known, &spec.ident, &crate_consts);
            for (name, value) in fold_module_consts(&[&tf.tokens], &known) {
                crate_consts.entry(name).or_insert(value);
            }
        }
        if crate_consts.len() == before {
            break;
        }
    }
    for values in &mut imported {
        bind_crate_consts(values, &spec.ident, &crate_consts);
    }
    (crate_consts, imported)
}

pub(super) fn names_negative_bound_length(parse_error: &str, tokens: &[Token]) -> bool {
    parse_error
        .split_once("negative array ")
        .and_then(|(_, rest)| rest.split('\'').nth(1))
        .is_some_and(|name| !declared_const_names(tokens).contains(name))
}

pub(super) fn unfoldable_const_error(
    parse_error: &str,
    file_id: u32,
    spec: &CrateSpec,
    files: &[TokenizedFile],
    file_scopes: &[FileScope],
    raw_catalogs: &BTreeMap<String, RawCatalog>,
    source_map: &SourceMap,
) -> Option<PkgError> {
    let (_, rest) = parse_error
        .split_once("cannot fold module const '")
        .or_else(|| parse_error.split_once("type alias range bound '"))?;
    let (blamed, _) = rest.split_once('\'')?;
    let private_const = |head: &str, sym: &str, span| {
        let dep = spec.deps.iter().find(|dep| {
            normalize_crate_ident(dep) == head && raw_catalogs[*dep].consts.get(sym) == Some(&false)
        })?;
        Some(span_error(
            PkgErrorCode::VisibilityDenied,
            format!("symbol '{}' in crate '{}' is private", sym, dep),
            &spec.name,
            span,
            source_map,
            &format!("mark '{}' as `pub` in crate '{}'", sym, dep),
        ))
    };
    if let Some((head, sym)) = blamed.split_once("::") {
        let (line, col) = extract_line_col(parse_error)?;
        return private_const(head, sym, Span::with_file(file_id, line, col));
    }
    let mut pending = vec![blamed.to_string()];
    let mut seen = BTreeSet::new();
    while let Some(wanted) = pending.pop() {
        if !seen.insert(wanted.clone()) {
            continue;
        }
        for (tf, scope) in files.iter().zip(file_scopes) {
            for (at, pair) in tf.tokens.windows(2).enumerate() {
                if pair[0].kind != TokenKind::Const
                    || !matches!(&pair[1].kind, TokenKind::Ident(name) if *name == wanted)
                {
                    continue;
                }
                let initializer: Vec<Token> = tf.tokens[at + 2..]
                    .iter()
                    .take_while(|t| {
                        !matches!(
                            t.kind,
                            TokenKind::Semi
                                | TokenKind::Pub
                                | TokenKind::Const
                                | TokenKind::Type
                                | TokenKind::Struct
                                | TokenKind::Enum
                                | TokenKind::Resource
                                | TokenKind::Fn
                                | TokenKind::Use
                                | TokenKind::Eof
                        )
                    })
                    .cloned()
                    .collect();
                for (word, bare) in referenced_names(&initializer) {
                    let Some((head, sym)) = word.split_once("::") else {
                        if bare {
                            pending.push(word);
                        }
                        continue;
                    };
                    if let Some(error) = private_const(head, sym, pair[1].span) {
                        return Some(error);
                    }
                }
            }
            if raw_catalogs[&spec.name].consts.contains_key(&wanted)
                || scope.explicit.contains_key(&wanted)
            {
                continue;
            }
            let Some(token) = tf
                .tokens
                .iter()
                .find(|t| matches!(&t.kind, TokenKind::Ident(name) if *name == wanted))
            else {
                continue;
            };
            let candidates = scope
                .wildcard
                .get(&wanted)
                .into_iter()
                .flatten()
                .filter(|(_, _, kind)| *kind == RawSymKind::Const)
                .count();
            if candidates > 1 {
                return Some(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported constant '{}'", wanted),
                    &spec.name,
                    token.span,
                    source_map,
                    "qualify the constant with its crate name",
                ));
            }
            let private = scope.wildcard_crates.iter().find(|dep| {
                **dep != spec.name && raw_catalogs[*dep].consts.get(&wanted) == Some(&false)
            });
            if let (0, Some(dep)) = (candidates, private) {
                return Some(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!("symbol '{}' in crate '{}' is private", wanted, dep),
                    &spec.name,
                    token.span,
                    source_map,
                    &format!("mark '{}' as `pub` in crate '{}'", wanted, dep),
                ));
            }
        }
    }
    None
}

pub(super) fn collect_const_expr_deps(expr: &Expr, out: &mut Vec<String>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(name) => out.push(name.clone()),
            ExprKind::BinOp(_, l, r) => {
                stack.push(r);
                stack.push(l);
            }
            ExprKind::UnOp(_, inner) | ExprKind::Cast(inner, _) => stack.push(inner),
            _ => {}
        }
    }
}

pub(super) fn eval_local_consts_iteratively(
    local_consts: &BTreeMap<String, (ConstDecl, usize)>,
    values: &mut BTreeMap<String, i128>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new();
    let mut order: Vec<String> = Vec::with_capacity(local_consts.len());

    for (root_name, (root_decl, _)) in local_consts {
        if !root_decl.ty.is_integer()
            || values.contains_key(root_name)
            || state.contains_key(root_name)
        {
            continue;
        }
        let mut stack: Vec<(String, bool)> = vec![(root_name.clone(), false)];
        while let Some((name, expanded)) = stack.pop() {
            if expanded {
                if state.get(&name).copied() == Some(1) {
                    state.insert(name.clone(), 2);
                    order.push(name);
                }
                continue;
            }
            match state.get(&name).copied() {
                Some(2) => continue,
                Some(1) => {
                    let decl = &local_consts[&name].0;
                    return Err(span_error(
                        PkgErrorCode::ConstEval,
                        format!("cyclic constant definition involving '{}'", decl.name),
                        &spec.name,
                        decl.span,
                        source_map,
                        "break the circular constant reference",
                    ));
                }
                _ => {}
            }
            if values.contains_key(&name) {
                state.insert(name, 2);
                continue;
            }
            let Some((decl, _)) = local_consts.get(&name) else {
                continue;
            };
            state.insert(name.clone(), 1);
            stack.push((name.clone(), true));
            let mut deps = Vec::new();
            collect_const_expr_deps(&decl.value, &mut deps);
            for dep in deps.into_iter().rev() {
                if local_consts.contains_key(&dep) {
                    match state.get(&dep).copied() {
                        Some(2) => {}
                        Some(1) => {
                            let ddecl = &local_consts[&dep].0;
                            return Err(span_error(
                                PkgErrorCode::ConstEval,
                                format!("cyclic constant definition involving '{}'", ddecl.name),
                                &spec.name,
                                ddecl.span,
                                source_map,
                                "break the circular constant reference",
                            ));
                        }
                        _ => stack.push((dep, false)),
                    }
                }
            }
        }
    }

    for mangled_name in order {
        if values.contains_key(&mangled_name) {
            continue;
        }
        let (decl, _) = &local_consts[&mangled_name];
        let val = eval_const_expr_iter(decl, values, const_vis, spec, source_map)?;
        if let Some((lo, hi)) = decl.ty.int_bounds() {
            if !(lo..=hi).contains(&val) {
                return Err(span_error(
                    PkgErrorCode::ConstEval,
                    format!(
                        "{} const '{}' value {} out of range {}..={}",
                        decl.ty.display(),
                        decl.name,
                        val,
                        lo,
                        hi
                    ),
                    &spec.name,
                    decl.span,
                    source_map,
                    "ensure the constant fits its declared type",
                ));
            }
        }
        values.insert(mangled_name, val);
    }
    Ok(())
}

pub(super) fn eval_const_expr_iter(
    decl: &ConstDecl,
    values: &BTreeMap<String, i128>,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<i128, PkgError> {
    enum Work<'a> {
        Eval(&'a Expr),
        ApplyNeg(Span),
        ApplyCast(&'a Type, Span),
        ApplyBin(BinOp, Span),
    }

    let mut work = vec![Work::Eval(&decl.value)];
    let mut vals: Vec<i128> = Vec::new();
    let wide = decl.ty == Type::U64;
    let fits = |n: &i128| {
        if wide {
            u64::try_from(*n).is_ok()
        } else {
            i64::try_from(*n).is_ok()
        }
    };

    while let Some(step) = work.pop() {
        match step {
            Work::Eval(expr) => match &expr.kind {
                ExprKind::SpecInt(n)
                    if wide && n.0 > i128::from(i64::MAX) && u64::try_from(n.0).is_ok() =>
                {
                    vals.push(n.0)
                }
                ExprKind::Int(n) => vals.push(i128::from(*n)),
                ExprKind::Var(name) => {
                    if let Some((owner_crate, orig_name, is_pub)) = const_vis.get(name) {
                        if owner_crate != &spec.name {
                            if !spec.deps.contains(owner_crate) {
                                return Err(span_error(
                                    PkgErrorCode::DepMissing,
                                    format!(
                                        "crate '{}' references constant '{}' from '{}' which is not declared in its dependencies",
                                        spec.name, orig_name, owner_crate
                                    ),
                                    &spec.name,
                                    expr.span,
                                    source_map,
                                    &format!(
                                        "add \"{}\" to `deps` or `[dependencies]` in {}",
                                        owner_crate,
                                        spec.manifest_path.display()
                                    ),
                                ));
                            }
                            if !*is_pub {
                                return Err(span_error(
                                    PkgErrorCode::VisibilityDenied,
                                    format!(
                                        "symbol '{}' in crate '{}' is private",
                                        orig_name, owner_crate
                                    ),
                                    &spec.name,
                                    expr.span,
                                    source_map,
                                    &format!(
                                        "mark '{}' as `pub` in crate '{}'",
                                        orig_name, owner_crate
                                    ),
                                ));
                            }
                        }
                    }
                    if let Some(&v) = values.get(name) {
                        vals.push(v);
                    } else {
                        return Err(span_error(
                            PkgErrorCode::ConstEval,
                            format!("unknown constant '{}' in const expression", name),
                            &spec.name,
                            expr.span,
                            source_map,
                            "const expressions may only reference compile-time integer constants",
                        ));
                    }
                }
                ExprKind::UnOp(UnOp::Neg, inner) => {
                    work.push(Work::ApplyNeg(expr.span));
                    work.push(Work::Eval(inner));
                }
                ExprKind::Cast(x, ty) => {
                    work.push(Work::ApplyCast(ty, expr.span));
                    work.push(Work::Eval(x));
                }
                ExprKind::BinOp(op, l, r) => {
                    work.push(Work::ApplyBin(*op, expr.span));
                    work.push(Work::Eval(r));
                    work.push(Work::Eval(l));
                }
                _ => {
                    return Err(span_error(
                        PkgErrorCode::ConstEval,
                        format!(
                            "unsupported expression '{}' in integer const",
                            expr.to_source()
                        ),
                        &spec.name,
                        expr.span,
                        source_map,
                        "use integer literals, other integer consts, and checked arithmetic operators",
                    ));
                }
            },
            Work::ApplyNeg(span) => {
                let v = vals.pop().unwrap_or(0);
                let res = v.checked_neg().filter(fits).ok_or_else(|| {
                    span_error(
                        PkgErrorCode::ConstEval,
                        "signed 64-bit overflow in const negation",
                        &spec.name,
                        span,
                        source_map,
                        "avoid negating i64::MIN",
                    )
                })?;
                vals.push(res);
            }
            Work::ApplyCast(ty, span) => {
                let v = vals.pop().unwrap_or(0);
                match ty.int_bounds() {
                    Some((lo, hi)) if (lo..=hi).contains(&v) => vals.push(v),
                    _ => {
                        return Err(span_error(
                            PkgErrorCode::ConstEval,
                            format!(
                                "cast of constant {} to {} is not value-preserving",
                                v,
                                ty.display()
                            ),
                            &spec.name,
                            span,
                            source_map,
                            "cast only to an integer type that holds the value",
                        ));
                    }
                }
            }
            Work::ApplyBin(op, span) => {
                let rv = vals.pop().unwrap_or(0);
                let lv = vals.pop().unwrap_or(0);
                let res = match op {
                    BinOp::Add => lv.checked_add(rv),
                    BinOp::Sub => lv.checked_sub(rv),
                    BinOp::Mul => lv.checked_mul(rv),
                    BinOp::Div => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_div(rv)
                        }
                    }
                    BinOp::Mod => {
                        if rv == 0 {
                            None
                        } else {
                            lv.checked_rem(rv)
                        }
                    }
                    BinOp::BitAnd => Some(lv & rv),
                    BinOp::BitOr => Some(lv | rv),
                    BinOp::BitXor => Some(lv ^ rv),
                    BinOp::Shl => u32::try_from(rv).ok().and_then(|s| {
                        if s < 64 {
                            if wide {
                                Some(i128::from((lv as u64).wrapping_shl(s)))
                            } else {
                                Some(i128::from((lv as i64).wrapping_shl(s)))
                            }
                        } else {
                            None
                        }
                    }),
                    BinOp::Shr => u32::try_from(rv).ok().and_then(|s| {
                        if s < 64 {
                            lv.checked_shr(s)
                        } else {
                            None
                        }
                    }),
                    _ => None,
                };
                let val = res.filter(fits).ok_or_else(|| {
                    span_error(
                        PkgErrorCode::ConstEval,
                        format!(
                            "checked arithmetic failure in const expression ({} {} {})",
                            lv,
                            op.sym(),
                            rv
                        ),
                        &spec.name,
                        span,
                        source_map,
                        "avoid overflow, division by zero, or invalid shifts in const expressions",
                    )
                })?;
                vals.push(val);
            }
        }
    }
    Ok(vals.pop().unwrap_or(0))
}
