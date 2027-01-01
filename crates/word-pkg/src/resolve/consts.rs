use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Add, Div, Mul, Sub};

use word_ast::ast::{BinOp, ConstDecl, Expr, ExprKind, Span, Type, UnOp};
use word_ast::sourcemap::SourceMap;
use word_parse::fold_module_consts;
use word_parse::lexer::{Token, TokenKind};

use super::aliases::referenced_names;
use super::errors::{extract_line_col, span_error};
use super::pipeline::CrateScope;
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum FloatTy {
    F32,
    F64,
}

#[derive(Clone, Copy)]
enum Number {
    Int(i128),
    Float(f64, Option<FloatTy>),
}

impl Number {
    fn as_float(self, ty: &Type) -> Self {
        match (self, ty) {
            (Self::Int(n), Type::F32) => Self::Float(f64::from(n as f32), Some(FloatTy::F32)),
            (Self::Float(x, _), Type::F32) => Self::Float(f64::from(x as f32), Some(FloatTy::F32)),
            (Self::Int(n), _) => Self::Float(n as f64, Some(FloatTy::F64)),
            (Self::Float(x, _), _) => Self::Float(x, Some(FloatTy::F64)),
        }
    }
}

fn checked_float_integer(value: f64, to: &Type) -> Option<i128> {
    let (lo, hi) = to.int_bounds()?;
    let n = value.trunc();
    (value.is_finite() && n >= lo as f64 && n < (hi + 1) as f64).then_some(n as i128)
}

fn float_binary<T>(op: BinOp, a: T, b: T) -> Option<T>
where
    T: Add<Output = T> + Sub<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    match op {
        BinOp::Add => Some(a + b),
        BinOp::Sub => Some(a - b),
        BinOp::Mul => Some(a * b),
        BinOp::Div => Some(a / b),
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct EvaluatedConsts {
    pub(super) integers: BTreeMap<String, i128>,
    floats: BTreeMap<String, Number>,
    pub(super) deferred: BTreeSet<String>,
}

impl EvaluatedConsts {
    fn get(&self, name: &str) -> Option<Number> {
        self.integers
            .get(name)
            .copied()
            .map(Number::Int)
            .or_else(|| self.floats.get(name).copied())
    }
}

pub(super) fn check_folded_bounds(
    scope: &CrateScope<'_>,
    files: &[TokenizedFile],
) -> Result<(), PkgError> {
    let deferred = &scope.globals.const_values.deferred;
    if deferred.is_empty() {
        return Ok(());
    }
    for (idx, file) in files.iter().enumerate() {
        let ctx = scope.ctx(idx, &[]);
        for tokens in file.tokens.windows(3).chain(file.tokens.windows(5)) {
            let [start, path @ .., end] = tokens else {
                continue;
            };
            if !matches!(
                (&start.kind, &end.kind),
                (TokenKind::Semi, TokenKind::RBracket)
                    | (TokenKind::LBrace, TokenKind::DotDot | TokenKind::DotDotEq)
                    | (TokenKind::DotDot | TokenKind::DotDotEq, TokenKind::RBrace)
            ) {
                continue;
            }
            let TokenKind::Ident(head) = &path[0].kind else {
                continue;
            };
            let name = if path.len() == 1 {
                head.clone()
            } else if let (TokenKind::ColonColon, TokenKind::Ident(sym)) =
                (&path[1].kind, &path[2].kind)
            {
                format!("{head}::{sym}")
            } else {
                continue;
            };
            let span = path[0].span;
            let Ok(key) = ctx.resolve_const_name(&name, span) else {
                continue;
            };
            if !deferred.contains(&key) {
                continue;
            }
            if start.kind == TokenKind::Semi {
                ctx.eval_const_len(&key, &name, span)?;
            } else {
                return Err(span_error(
                    PkgErrorCode::ConstEval,
                    format!("constant '{name}' is not a compile-time integer"),
                    &scope.spec.name,
                    span,
                    scope.source_map,
                    "use a valid integer constant for this bound",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn eval_local_consts_iteratively(
    local_consts: &BTreeMap<String, (ConstDecl, usize)>,
    values: &mut EvaluatedConsts,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
    let mut state: BTreeMap<String, u8> = BTreeMap::new();
    let mut order: Vec<String> = Vec::with_capacity(local_consts.len());

    for (root_name, (root_decl, _)) in local_consts {
        if !root_decl.ty.is_numeric()
            || values.get(root_name).is_some()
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
            if values.get(&name).is_some() {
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
        let (decl, _) = &local_consts[&mangled_name];
        let val = match eval_const_expr_iter(decl, values, const_vis, spec, source_map)? {
            Some(Number::Int(n)) if decl.ty.is_integer() => n,
            Some(v @ Number::Float(_, width))
                if decl.ty.is_float() && !(width == Some(FloatTy::F64) && decl.ty == Type::F32) =>
            {
                values.floats.insert(mangled_name, v.as_float(&decl.ty));
                continue;
            }
            _ => {
                values.deferred.insert(mangled_name);
                continue;
            }
        };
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
        values.integers.insert(mangled_name, val);
    }
    Ok(())
}

fn eval_const_expr_iter(
    decl: &ConstDecl,
    values: &EvaluatedConsts,
    const_vis: &BTreeMap<String, (String, String, bool)>,
    spec: &CrateSpec,
    source_map: &SourceMap,
) -> Result<Option<Number>, PkgError> {
    enum Work<'a> {
        Eval(&'a Expr),
        ApplyNeg(Span),
        ApplyCast(&'a Type, Span),
        ApplyBin(BinOp, Span),
    }

    let mut work = vec![Work::Eval(&decl.value)];
    let mut vals = Vec::new();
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
                    if n.0 > i128::from(i64::MAX) && u64::try_from(n.0).is_ok() =>
                {
                    vals.push(Number::Int(n.0))
                }
                ExprKind::Int(n) => vals.push(Number::Int(i128::from(*n))),
                ExprKind::Float(bits) => vals.push(Number::Float(f64::from_bits(*bits), None)),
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
                    if let Some(v) = values.get(name) {
                        vals.push(v);
                    } else if values.deferred.contains(name) {
                        return Ok(None);
                    } else {
                        return Err(span_error(
                            PkgErrorCode::ConstEval,
                            format!("unknown constant '{}' in const expression", name),
                            &spec.name,
                            expr.span,
                            source_map,
                            "const expressions may only reference compile-time numeric constants",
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
                            "unsupported expression '{}' in numeric const",
                            expr.to_source()
                        ),
                        &spec.name,
                        expr.span,
                        source_map,
                        "use numeric literals, other numeric consts, and checked arithmetic operators",
                    ));
                }
            },
            Work::ApplyNeg(span) => {
                let v = match vals.pop().unwrap() {
                    Number::Int(n) => n,
                    Number::Float(x, ty) => {
                        vals.push(Number::Float(-x, ty));
                        continue;
                    }
                };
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
                vals.push(Number::Int(res));
            }
            Work::ApplyCast(ty, span) => {
                let value = vals.pop().unwrap();
                if ty.is_float() {
                    vals.push(value.as_float(ty));
                    continue;
                }
                let v = match value {
                    Number::Int(n) => n,
                    Number::Float(x, _) => {
                        let Some(n) = checked_float_integer(x, ty) else {
                            return Ok(None);
                        };
                        vals.push(Number::Int(n));
                        continue;
                    }
                };
                match ty.int_bounds() {
                    Some((lo, hi)) if (lo..=hi).contains(&v) => vals.push(Number::Int(v)),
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
                let right = vals.pop().unwrap();
                let left = vals.pop().unwrap();
                let (lv, rv) = match (left, right) {
                    (Number::Int(a), Number::Int(b)) => (a, b),
                    (Number::Float(a, l), Number::Float(b, r)) => {
                        if l.is_some() && r.is_some() && l != r {
                            return Ok(None);
                        }
                        let ty = l.or(r);
                        let result = if ty == Some(FloatTy::F32) {
                            float_binary(op, a as f32, b as f32).map(f64::from)
                        } else {
                            float_binary(op, a, b)
                        };
                        let Some(x) = result else { return Ok(None) };
                        vals.push(Number::Float(x, ty));
                        continue;
                    }
                    _ => return Ok(None),
                };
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
                vals.push(Number::Int(val));
            }
        }
    }
    Ok(vals.pop())
}
