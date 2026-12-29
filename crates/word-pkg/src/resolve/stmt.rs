use std::collections::BTreeSet;

use word_ast::ast::{
    BoundLit, Expr, ExprKind, RangeSpec, RefinementKind, Span, Stmt, StmtKind, Subject, Type,
};

use super::errors::span_error;
use super::sources::resolve_declared_dep_crate;
use super::symbols::{RawCatalog, RawSymKind};
use super::types::ResolveCtx;
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

impl<'a> ResolveCtx<'a> {
    pub(super) fn resolve_stmts(
        &self,
        stmts: &mut [Stmt],
        bound_locals: &mut BTreeSet<String>,
    ) -> Result<(), PkgError> {
        for stmt in stmts {
            let span = stmt.span;
            match &mut stmt.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.in_proof().resolve_type(ty, span)?;
                    self.in_proof().resolve_expr(value, bound_locals)?;
                    if !*update {
                        bound_locals.insert(name.clone());
                    }
                }
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.resolve_type(ty, span)?;
                    self.resolve_expr(value, bound_locals)?;
                    if let Some(ref mut r) = refinement {
                        self.resolve_refinement_expr(r, bound_locals, Some(name))?;
                    }
                    bound_locals.insert(name.clone());
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.resolve_type(ty, span)?;
                    self.resolve_expr(scrutinee, bound_locals)?;
                    for arm in arms {
                        self.resolve_arm(arm, bound_locals, false)?;
                    }
                    if let Some(ref mut r) = refinement {
                        self.resolve_refinement_expr(r, bound_locals, Some(name))?;
                    }
                    bound_locals.insert(name.clone());
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.resolve_expr(value, bound_locals)?;
                }
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.resolve_expr(index, bound_locals)?;
                    self.resolve_expr(value, bound_locals)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.resolve_expr(cond, bound_locals)?;
                    let mut then_locals = bound_locals.clone();
                    self.resolve_stmts(then_body, &mut then_locals)?;
                    let mut else_locals = bound_locals.clone();
                    self.resolve_stmts(else_body, &mut else_locals)?;
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.resolve_expr(scrutinee, bound_locals)?;
                    for arm in arms {
                        self.resolve_arm(arm, bound_locals, false)?;
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    for inv in invariants {
                        self.in_proof().resolve_expr(inv, bound_locals)?;
                    }
                    if let Some(ref mut dec) = decreases {
                        self.in_proof().resolve_expr(dec, bound_locals)?;
                    }
                    let mut test_locals = bound_locals.clone();
                    self.resolve_stmts(test_prefix, &mut test_locals)?;
                    self.resolve_expr(cond, &test_locals)?;
                    let mut body_locals = bound_locals.clone();
                    self.resolve_stmts(body, &mut body_locals)?;
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.resolve_expr(e, bound_locals)?;
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        Ok(())
    }

    pub(super) fn resolve_expr(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
    ) -> Result<(), PkgError> {
        self.resolve_expr_inner(expr, bound_locals, false)
    }

    pub(super) fn resolve_refinement_expr(
        &self,
        expr: &mut Expr,
        bound_locals: &BTreeSet<String>,
        subject: Option<&str>,
    ) -> Result<BTreeSet<String>, PkgError> {
        let mut predicate_locals = bound_locals.clone();
        predicate_locals.insert("v".to_string());
        if let Some(name) = subject {
            predicate_locals.insert(name.to_string());
        }
        word_surface::surface::visit_refinement_mut(expr, |term, kind| {
            if let Some(spec) = term
                .range_spec()
                .filter(|spec| spec.subject == Subject::AliasParam)
            {
                if [spec.lower, spec.upper]
                    .iter()
                    .any(|e| !matches!(e.kind, ExprKind::Int(_) | ExprKind::SpecInt(_)))
                {
                    *term = RangeSpec {
                        lower: self.alias_bound(spec.lower)?,
                        upper: self.alias_bound(spec.upper)?,
                        subject: spec.subject,
                        origin: spec.origin,
                        upper_closed: spec.upper_closed,
                    }
                    .into_predicate(term.span);
                }
                return Ok(());
            }
            let locals = match kind {
                RefinementKind::Range => bound_locals,
                RefinementKind::Predicate => &predicate_locals,
            };
            self.in_proof().resolve_expr_inner(term, locals, true)
        })?;
        Ok(predicate_locals)
    }

    fn alias_bound(&self, bound: &Expr) -> Result<Expr, PkgError> {
        let span = bound.span;
        let invalid = || {
            span_error(
                PkgErrorCode::ConstEval,
                "a closed range alias requires integer constants",
                &self.spec.name,
                span,
                self.source_map,
                "use a fixed integer bound or a visible integer constant",
            )
        };
        let raw = match &bound.kind {
            ExprKind::Int(_) | ExprKind::SpecInt(_) => return Ok(bound.clone()),
            ExprKind::Var(name) => name.clone(),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                ..
            } => format!("{enum_name}::{variant}"),
            _ => return Err(invalid()),
        };
        let scope = self
            .file_scopes
            .iter()
            .find(|file| file.file_id == span.file_id)
            .ok_or_else(invalid)?;
        let owner = ResolveCtx { scope, ..*self };
        let name = owner.resolve_const_name(&raw, span)?;
        let value = *self.const_values.get(&name).ok_or_else(invalid)?;
        let kind = match i64::try_from(value) {
            Ok(n) => ExprKind::Int(n),
            Err(_) => ExprKind::SpecInt(BoundLit(value)),
        };
        Ok(Expr { kind, span })
    }

    pub(super) fn resolve_callee(
        &self,
        callee: &mut String,
        span: Span,
        allow_expanded_mangled: bool,
    ) -> Result<(), PkgError> {
        if let Some((type_part, method_name)) = callee.rsplit_once("::") {
            if self.active_tps.iter().any(|tp| tp == type_part) {
                return Ok(());
            }
            self.reject_ambiguous_path_head(type_part, method_name, span)?;
            if let Ok(Type::Struct(mangled_ty) | Type::Enum(mangled_ty)) =
                self.resolve_type_name(type_part, span)
            {
                if type_part.contains("::") || self.resolve_target_crate(type_part, span).is_err() {
                    *callee = format!("{}::{}", mangled_ty, method_name);
                    if let Some(hint) = collection_constructor_hint(callee) {
                        let name = callee.trim_start_matches("std_collections__");
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("undefined function '{name}'"),
                            &self.spec.name,
                            span,
                            self.source_map,
                            hint,
                        ));
                    }
                    return Ok(());
                }
            }
        }
        if let Some((crate_part, fn_name)) = callee.split_once("::") {
            if fn_name.contains("::") {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("invalid qualified function path '{}'", callee),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use `crate_name::fn_name(...)`",
                ));
            }
            let target_crate =
                self.resolve_target_crate(crate_part, span)
                    .map_err(|mut error| {
                        if let Some(hint) = collection_constructor_hint(callee) {
                            error.fix_hint = Some(hint.into());
                        }
                        error
                    })?;
            if target_crate == self.spec.name {
                if self.local.fns.contains_key(fn_name) {
                    *callee = self.local.symbol_name(self.spec, fn_name);
                    return Ok(());
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!(
                        "unknown function '{}' in crate '{}'",
                        fn_name, self.spec.name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the function name spelling",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.fns.get(fn_name) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, fn_name, span));
                }
                if let Some(mangled) = self.exports[&target_crate].pub_fns.get(fn_name) {
                    *callee = mangled.clone();
                    return Ok(());
                }
                return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!(
                                "function '{}' is not directly exported by crate '{}'",
                                fn_name, target_crate
                            ),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "call interface/type methods using method syntax instead of internal mangled names",
                        ));
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!(
                    "function '{}' not found in crate '{}'",
                    fn_name, target_crate
                ),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check public functions in crate '{}'", target_crate),
            ));
        }

        // Unqualified call
        if self.local.fns.contains_key(callee.as_str()) {
            *callee = self.local.symbol_name(self.spec, callee);
            return Ok(());
        }
        if let Some(entries) = self.scope.explicit.get(callee.as_str()) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Fn)
            {
                *callee = if dep_crate == &self.spec.name {
                    self.local.symbol_name(self.spec, orig_sym)
                } else if let Some(mangled) = self.exports[dep_crate].pub_fns.get(orig_sym) {
                    mangled.clone()
                } else {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!(
                            "function '{}' is not exported by crate '{}'",
                            orig_sym, dep_crate
                        ),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "check the imported function name",
                    ));
                };
                return Ok(());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(callee.as_str()) {
            let fn_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Fn)
                .collect();
            if fn_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = fn_cands[0];
                if let Some(mangled) = self.exports[dep_crate].pub_fns.get(orig_sym) {
                    *callee = mangled.clone();
                    return Ok(());
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!(
                        "function '{}' is not exported by crate '{}'",
                        orig_sym, dep_crate
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the imported function name",
                ));
            }
            if fn_cands.len() > 1 {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported function '{}'", callee),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "qualify the call as `crate_name::fn_name(...)`",
                ));
            }
        }
        if let Some(dep_crate) =
            self.find_private_in_wildcards(callee, |cat| cat.fns.get(callee.as_str()).copied())
        {
            return Err(self.vis_denied(&dep_crate, callee, span));
        }

        if let Some((owner_crate, orig_name, is_pub)) = self.fn_vis.get(callee.as_str()) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                if !allow_expanded_mangled {
                    return Err(span_error(
                        PkgErrorCode::VisibilityDenied,
                        format!(
                            "cannot call internal mangled function '{}' directly",
                            callee
                        ),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!(
                            "use '{}::{}' or `use {}::{};` instead",
                            self.graph.crates[owner_crate].ident,
                            orig_name,
                            self.graph.crates[owner_crate].ident,
                            orig_name
                        ),
                    ));
                }
                return Ok(());
            } else if allow_expanded_mangled {
                return Ok(());
            }
        }

        let visible = self
            .local
            .fns
            .keys()
            .map(String::as_str)
            .chain(self.scope.explicit.iter().filter_map(|(k, entries)| {
                entries
                    .iter()
                    .any(|(_, _, kind)| *kind == RawSymKind::Fn)
                    .then_some(k.as_str())
            }))
            .chain(self.scope.wildcard.iter().filter_map(|(k, entries)| {
                entries
                    .iter()
                    .any(|(_, _, kind)| *kind == RawSymKind::Fn)
                    .then_some(k.as_str())
            }));
        let hint = suggest_symbol(
            "define the function in this crate or import it with `use dep_crate::fn_name;`",
            callee,
            visible,
        );
        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unresolved function '{}'", callee),
            &self.spec.name,
            span,
            self.source_map,
            &hint,
        ))
    }

    pub(super) fn reject_ambiguous_path_head(
        &self,
        head: &str,
        item: &str,
        span: Span,
    ) -> Result<(), PkgError> {
        if head.contains("::") {
            return Ok(());
        }
        let Ok(crate_name) = self.resolve_target_crate(head, span) else {
            return Ok(());
        };
        let is_type = |k: &RawSymKind| {
            matches!(
                k,
                RawSymKind::Struct
                    | RawSymKind::Enum
                    | RawSymKind::Resource
                    | RawSymKind::TypeAlias
                    | RawSymKind::Iface
            )
        };
        let type_owner = if self.local.has_type_name(head) {
            Some(self.spec.name.clone())
        } else {
            self.scope
                .explicit
                .get(head)
                .into_iter()
                .chain(self.scope.wildcard.get(head))
                .flatten()
                .find(|(_, _, kind)| is_type(kind))
                .map(|(owner, _, _)| owner.clone())
        };
        let Some(type_owner) = type_owner else {
            return Ok(());
        };
        Err(span_error(
            PkgErrorCode::DuplicateSymbol,
            format!(
                "ambiguous path '{head}::{item}': '{head}' names both crate '{crate_name}' and type '{head}' from crate '{type_owner}'"
            ),
            &self.spec.name,
            span,
            self.source_map,
            "rename the local type, or import it under another name, so the path has one meaning",
        ))
    }

    pub(super) fn resolve_target_crate(
        &self,
        raw_ident: &str,
        span: Span,
    ) -> Result<String, PkgError> {
        let norm = normalize_crate_ident(raw_ident);
        if norm == self.spec.ident {
            return Ok(self.spec.name.clone());
        }
        resolve_declared_dep_crate(self.spec, raw_ident, span, self.graph, self.source_map)
    }

    pub(super) fn find_private_in_wildcards<F>(&self, _sym: &str, lookup: F) -> Option<String>
    where
        F: Fn(&RawCatalog) -> Option<bool>,
    {
        for wc_crate in &self.scope.wildcard_crates {
            if let Some(cat) = self.raw_catalogs.get(wc_crate) {
                if lookup(cat) == Some(false) {
                    return Some(wc_crate.clone());
                }
            }
        }
        None
    }

    pub(super) fn vis_denied(&self, target_crate: &str, sym: &str, span: Span) -> PkgError {
        span_error(
            PkgErrorCode::VisibilityDenied,
            format!("symbol '{}' in crate '{}' is private", sym, target_crate),
            &self.spec.name,
            span,
            self.source_map,
            &format!("mark '{}' as `pub` in crate '{}'", sym, target_crate),
        )
    }
}

pub(super) fn spawn_target_name(arg: &Expr) -> Option<String> {
    match &arg.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(format!("{}::{}", enum_name, variant)),
        _ => None,
    }
}

fn edit_distance(a: &str, b: &str) -> usize {
    if a.len().abs_diff(b.len()) > 2 {
        return 3;
    }
    let mut row: Vec<_> = (0..=b.len()).collect();
    for (i, x) in a.bytes().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, y) in b.bytes().enumerate() {
            let cost = (diagonal + usize::from(x != y)).min(1 + row[j].min(row[j + 1]));
            diagonal = row[j + 1];
            row[j + 1] = cost;
        }
        if row.iter().all(|&cost| cost > 2) {
            return 3;
        }
    }
    row[b.len()]
}

pub fn collection_constructor_hint(callee: &str) -> Option<&'static str> {
    let name = callee.strip_prefix("std_collections__").unwrap_or(callee);
    matches!(name, "Vec::new" | "HashMap::new" | "String::new").then_some(
        "use `vec_new::<T>()`, `map_new::<K, V>()`, or `string_new()` to construct standard collections",
    )
}

fn receiver_constructor<'a>(
    body: &'a [Stmt],
    location: (usize, usize),
    method: &str,
) -> Option<(Span, &'a str)> {
    let (index, receiver) = body.iter().enumerate().find_map(|(index, stmt)| {
        let expr = match &stmt.kind {
            StmtKind::Expr(e) | StmtKind::Return(e) | StmtKind::Let { value: e, .. } => e,
            _ => return None,
        };
        let ExprKind::MethodCall {
            receiver,
            method: name,
            ..
        } = &expr.kind
        else {
            return None;
        };
        (name == method && (expr.span.line, expr.span.col) == location)
            .then_some((index, receiver.as_ref()))
    })?;
    let value = match &receiver.kind {
        ExprKind::Var(var) => body[..index]
            .iter()
            .rev()
            .find_map(|stmt| match &stmt.kind {
                StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value }
                    if name == var =>
                {
                    Some(value)
                }
                _ => None,
            })?,
        _ => receiver,
    };
    match &value.kind {
        ExprKind::Call { callee, .. } => Some((value.span, callee)),
        _ => None,
    }
}

pub fn unresolved_constructor(
    program: &word_ast::Program,
    file_id: u32,
    message: &str,
) -> Option<(Span, String, &'static str)> {
    let (_, reason) = message.split_once(": ")?;
    let method = reason
        .strip_prefix("no method `")?
        .strip_suffix("` found for receiver of type `<unknown>`")?;
    let location = super::errors::extract_line_col(message)?;
    let (span, callee) = program
        .functions
        .iter()
        .filter(|f| f.span.file_id == file_id)
        .find_map(|f| receiver_constructor(&f.body, location, method))?;
    Some((
        span,
        format!("undefined function '{callee}'"),
        collection_constructor_hint(callee)?,
    ))
}

pub fn method_hint(program: &word_ast::Program, owner: &str, message: &str) -> Option<String> {
    let (_, reason) = message.split_once(": ")?;
    let (method, receiver) = reason
        .strip_prefix("no method `")?
        .strip_suffix('`')?
        .split_once("` found for receiver of type `")?;
    let base = receiver.split_once('<').map_or(receiver, |(name, _)| name);
    let visible = program.functions.iter().filter_map(|f| {
        let target = f.method_of.as_deref()?;
        if (target == base || target == receiver)
            && (f.is_pub || f.crate_name == owner || f.crate_name.is_empty())
        {
            f.method_name.as_deref()
        } else {
            None
        }
    });
    closest_symbol(method, visible).map(|best| format!("did you mean `{best}`?"))
}

fn closest_symbol<'a>(name: &str, choices: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    let query = name.to_ascii_lowercase();
    choices
        .filter(|&s| s != name && !s.contains("__"))
        .filter_map(|s| {
            let candidate = s.to_ascii_lowercase();
            let cost = edit_distance(&query, &candidate);
            (cost <= 2
                || (candidate.len().min(query.len()) >= 3
                    && (query.contains(&candidate) || candidate.contains(&query))))
            .then_some((cost, query.len().abs_diff(candidate.len()), s))
        })
        .min()
        .map(|(_, _, best)| best)
}

fn suggest_symbol<'a>(base: &str, name: &str, choices: impl Iterator<Item = &'a str>) -> String {
    match closest_symbol(name, choices) {
        Some(best) => format!("{base}; did you mean `{best}`?"),
        None => base.to_string(),
    }
}
