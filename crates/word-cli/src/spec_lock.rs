use crate::single::Request;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use word_ast::{ast, Expr, ExprKind, Span, Stmt, StmtKind};
use word_verify::{DiagCause, Diagnostic};

pub fn take_spec_lock_flag(args: &[String]) -> Result<(Vec<String>, Option<PathBuf>), String> {
    let mut rest = Vec::new();
    let mut lock = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let path = if arg == "--spec-lock" {
            args.next().ok_or("--spec-lock requires a baseline path")?
        } else if let Some(path) = arg.strip_prefix("--spec-lock=") {
            path
        } else {
            rest.push(arg.clone());
            continue;
        };
        if path.is_empty() || path.starts_with('-') || lock.is_some() {
            return Err("expected a single --spec-lock=<baseline.word>".into());
        }
        lock = Some(PathBuf::from(path));
    }
    Ok((rest, lock))
}

pub(crate) fn parse(src: &str) -> Result<ast::Program, String> {
    word_parse::Parser::new(word_parse::lexer::tokenize(src)?).parse_program_syntax()
}

#[derive(Default, Clone, Copy)]
pub struct LockOptions {
    pub allow_safe_effects: bool,
    pub tests: bool,
    pub asserts: bool,
}

pub fn check_baseline(
    baseline_path: &Path,
    candidate_program: &ast::Program,
    req: &Request,
    options: LockOptions,
) -> Result<Vec<Diagnostic>, String> {
    let baseline = read_baseline(baseline_path)?;
    if options.tests && !baseline.imports.is_empty() {
        let load = |file: &str| {
            crate::load_program_with_imports(file)
                .map_err(|e| format!("{file}: {}", crate::json::Issue::load(&e).message))
        };
        let (old, _) = load(&baseline_path.to_string_lossy())?;
        let (new, files) = load(req.file)?;
        let mut issues = compare(&old, &new, req.file, options, Some(req));
        for issue in &mut issues {
            if let Some((_, path)) = files.get(issue.span.file_id) {
                issue.file = path.into();
            }
        }
        return Ok(issues);
    }
    Ok(compare(
        &baseline,
        candidate_program,
        req.file,
        options,
        Some(req),
    ))
}

fn read_baseline(baseline_path: &Path) -> Result<ast::Program, String> {
    let baseline = std::fs::read_to_string(baseline_path)
        .map_err(|e| format!("{}: {e}", baseline_path.display()))?;
    parse(&baseline).map_err(|e| format!("{}: {e}", baseline_path.display()))
}

pub(super) fn check_repair(
    lock: Option<&Path>,
    previous: Option<&str>,
    candidate: &ast::Program,
    req: &Request,
) -> Result<Vec<Diagnostic>, String> {
    if let Some(path) = lock {
        let issues = check_baseline(
            path,
            candidate,
            req,
            LockOptions {
                allow_safe_effects: true,
                ..Default::default()
            },
        )?;
        if !issues.is_empty() {
            return Ok(issues);
        }
    }
    if let Some(before) = previous {
        return Ok(compare(
            &parse(before)?,
            candidate,
            req.file,
            LockOptions {
                allow_safe_effects: true,
                ..Default::default()
            },
            Some(req),
        ));
    }
    Ok(Vec::new())
}

pub fn check_spec_lock_sources(
    baseline_src: &str,
    candidate_src: &str,
    candidate_file: &str,
) -> Result<Vec<Diagnostic>, String> {
    Ok(compare(
        &parse(baseline_src)?,
        &parse(candidate_src)?,
        candidate_file,
        LockOptions::default(),
        None,
    ))
}

fn source(expr: &Option<Expr>) -> Option<String> {
    expr.as_ref().map(Expr::to_source)
}

fn clause_set(exprs: &[Expr]) -> BTreeSet<String> {
    exprs.iter().map(Expr::to_source).collect()
}

fn same_effects(old: &[String], new: &[String]) -> bool {
    old.iter().collect::<BTreeSet<_>>() == new.iter().collect()
}

fn same_params(old: &[ast::Param], new: &[ast::Param]) -> bool {
    old.len() == new.len()
        && old.iter().zip(new).all(|(a, b)| {
            a.name == b.name
                && a.ownership == b.ownership
                && a.ty == b.ty
                && source(&a.refinement) == source(&b.refinement)
        })
}

fn bounds(groups: &[(String, Vec<ast::Bound>)]) -> Vec<(String, Vec<ast::Bound>)> {
    let mut bounds = groups.to_vec();
    for (_, group) in &mut bounds {
        for bound in group {
            match bound {
                ast::Bound::Interface(b) => b.span = Span::new(1, 1),
                ast::Bound::Callable(b) => b.span = Span::new(1, 1),
            }
        }
    }
    bounds
}

fn impl_name(imp: &ast::IfaceImplDecl) -> String {
    let mut iface = imp.iface_name.clone();
    if !imp.iface_args.is_empty() {
        let args = imp
            .iface_args
            .iter()
            .map(ast::Type::display)
            .collect::<Vec<_>>();
        iface = format!("{iface}<{}>", args.join(", "));
    }
    format!("impl {iface} for {}", imp.target_ty.display())
}

pub(crate) fn body_source(f: &ast::FnDecl) -> String {
    block_source(&f.body, f.span)
}

fn block_source(body: &[Stmt], span: Span) -> String {
    ast::ClosureExpr {
        lexical_path: Vec::new(),
        move_kw: false,
        params: Vec::new(),
        result_hint: None,
        body: ast::ClosureBody::Block(body.to_vec()),
        origin: span,
    }
    .to_source()
}

fn same_method(a: &ast::IfaceMethodDecl, b: &ast::IfaceMethodDecl) -> bool {
    a.name == b.name
        && same_params(&a.params, &b.params)
        && a.ret_ty == b.ret_ty
        && a.ret_ownership == b.ret_ownership
        && source(&a.ret_refinement) == source(&b.ret_refinement)
        && clause_set(&a.requires) == clause_set(&b.requires)
        && clause_set(&a.ensures) == clause_set(&b.ensures)
        && source(&a.decreases) == source(&b.decreases)
        && same_effects(&a.effects, &b.effects)
}

fn same_model(a: &ast::ModelField, b: &ast::ModelField) -> bool {
    a.name == b.name
        && a.ty == b.ty
        && a.is_key == b.is_key
        && a.is_ghost == b.is_ghost
        && a.expr.to_source() == b.expr.to_source()
}

#[derive(Default)]
pub(crate) struct Comparison {
    pub diagnostics: Vec<Diagnostic>,
    pub test_break: bool,
    pub strengthened_invariants: BTreeSet<String>,
}

struct Guard<'a> {
    file: &'a str,
    options: LockOptions,
    result: Comparison,
}

pub(crate) fn weakened(file: &str, name: &str, span: Span, reason: String) -> Diagnostic {
    let hint = format!("restore the baseline contract of `{name}`");
    Diagnostic {
        code: "E_SPEC_WEAKENED",
        cause: DiagCause::Semantic,
        crate_name: String::new(),
        owner_crate: String::new(),
        file: file.into(),
        function: name.into(),
        line: span.line,
        col: span.col,
        span,
        message: format!("`{name}`: {reason}"),
        violated_contract: Some(reason),
        counterexample: None,
        known: Vec::new(),
        missing: None,
        repair_hint: hint.clone(),
        fix_hint: Some(hint),
        edits: Vec::new(),
    }
}

impl Guard<'_> {
    fn reject(&mut self, name: &str, span: Span, reason: String) {
        if let Some(issue) = self
            .result
            .diagnostics
            .iter_mut()
            .find(|d| d.function == name && d.span == span)
        {
            if let Some(detail) = &mut issue.violated_contract {
                if !detail.contains(&reason) {
                    detail.push_str(", ");
                    detail.push_str(&reason);
                    issue.message = format!("`{name}`: {detail}");
                }
            }
            return;
        }
        self.result
            .diagnostics
            .push(weakened(self.file, name, span, reason));
    }

    fn declarations<'a, T>(
        &mut self,
        kind: &str,
        old: &[T],
        new: &'a [T],
        identify: fn(&T) -> (&str, Span),
        mut compare: impl FnMut(&mut Self, &T, &T),
    ) -> BTreeMap<&'a str, &'a T> {
        let mut remaining = BTreeMap::new();
        for item in new {
            let (name, span) = identify(item);
            if remaining.insert(name, item).is_some() {
                self.reject(name, span, format!("duplicate {kind}"));
            }
        }
        for item in old {
            let (name, _) = identify(item);
            if let Some(next) = remaining.remove(name) {
                compare(self, item, next);
            } else {
                self.reject(name, Span::new(1, 1), format!("missing baseline {kind}"));
            }
        }
        remaining
    }

    fn structure(&mut self, program: &Baseline, a: &ast::StructDecl, b: &ast::StructDecl) {
        if a.is_opaque != b.is_opaque
            || a.is_pub != b.is_pub
            || a.type_params != b.type_params
            || a.fields != b.fields
            || a.view_fields != b.view_fields
            || !a
                .field_ranges
                .iter()
                .map(source)
                .eq(b.field_ranges.iter().map(source))
            || !a
                .defaults
                .iter()
                .map(source)
                .eq(b.defaults.iter().map(source))
            || a.models.len() != b.models.len()
            || !a
                .models
                .iter()
                .zip(&b.models)
                .all(|(x, y)| same_model(x, y))
        {
            self.reject(&b.name, b.span, "changed struct definition".into());
            return;
        }
        for (from, to, reverse) in [(b, a, false), (a, b, true)] {
            let actual: BTreeSet<_> = flatten_conjuncts(&from.invariants)
                .into_iter()
                .map(Expr::to_source)
                .collect();
            for goal in flatten_conjuncts(&to.invariants) {
                let text = goal.to_source();
                if !actual.contains(&text) && !implies_invariant(program, from, goal) {
                    let direction = if reverse {
                        self.result.strengthened_invariants.insert(b.name.clone());
                        "strengthened"
                    } else {
                        "removed"
                    };
                    self.reject(&b.name, b.span, format!("{direction} struct `inv {text}`"));
                }
            }
        }
    }

    fn effects(
        &mut self,
        name: &str,
        span: Span,
        effects: &[String],
        allowed: impl Fn(&String) -> bool,
    ) {
        for effect in effects {
            if !allowed(effect) {
                self.reject(name, span, format!("added effect `{effect}`"));
            }
        }
    }

    fn function_effects(&mut self, f: &ast::FnDecl, ceiling: &[String]) {
        let allow_safe = self.options.allow_safe_effects;
        self.effects(&f.name, f.span, &f.effects, |effect| {
            ceiling.contains(effect) || allow_safe && super::plan::safe_effect(effect)
        });
    }

    fn loops(&mut self, name: &str, old: &[(Span, bool)], new: &[(Span, bool)]) {
        if old.len() != new.len() {
            let unbounded = old.iter().filter(|(_, dec)| !dec).count();
            if let Some(&(at, _)) = new.iter().filter(|(_, dec)| !dec).nth(unbounded) {
                self.reject(name, at, "introduced unbounded loop without `dec`".into());
                return;
            }
            let (shorter, longer) = if old.len() < new.len() {
                (old, new)
            } else {
                (new, old)
            };
            let mut remaining = longer.iter();
            if shorter
                .iter()
                .all(|(_, dec)| remaining.any(|(_, other)| dec == other))
            {
                return;
            }
            if old.len() < new.len() {
                if let Some((i, &(at, _))) = new
                    .iter()
                    .enumerate()
                    .find(|(i, (_, dec))| !dec && !matches!(old.get(*i), Some((_, false))))
                {
                    self.reject(name, at, format!("removed `dec` from loop {}", i + 1));
                } else {
                    self.reject(name, new[0].0, "changed loop `dec` sequence".into());
                }
                return;
            }
        }
        for (i, (&(_, dec), &(at, has_dec))) in old.iter().zip(new).enumerate() {
            if dec && !has_dec {
                self.reject(name, at, format!("removed `dec` from loop {}", i + 1));
            }
        }
    }

    fn function(&mut self, old_prog: &Baseline, old: &ast::FnDecl, new: &ast::FnDecl) {
        let name = &new.name;
        if !same_params(&old.params, &new.params)
            || old.type_params != new.type_params
            || bounds(&old.type_bounds) != bounds(&new.type_bounds)
            || old.ret_ty != new.ret_ty
            || old.ret_ownership != new.ret_ownership
            || source(&old.ret_refinement) != source(&new.ret_refinement)
            || old.is_lemma != new.is_lemma
            || old.is_ghost != new.is_ghost
            || old.is_extern_c != new.is_extern_c
            || old.is_pub != new.is_pub
            || old.method_of != new.method_of
            || old.method_name != new.method_name
        {
            self.reject(name, new.span, "changed function signature".into());
            return;
        }
        if old_prog.test_bodies.contains(name.as_str()) && body_source(old) != body_source(new) {
            let reason = if name.starts_with("test_") {
                "changed locked test body"
            } else {
                "changed locked test helper body"
            };
            self.reject(name, new.span, reason.into());
        }
        let locked = old.is_proof() || old_prog.helpers.contains_key(name.as_str());
        let test = name.starts_with("test_") && old_prog.test_bodies.contains(name);
        if locked || old.is_extern_c || test {
            if clause_set(&old.requires) != clause_set(&new.requires)
                || clause_set(&old.ensures) != clause_set(&new.ensures)
                || source(&old.decreases) != source(&new.decreases)
                || !same_effects(&old.effects, &new.effects)
            {
                self.reject(name, new.span, "changed locked function contract".into());
            }
            if locked && body_source(old) != body_source(new) {
                let reason = if old_prog.helpers.contains_key(name.as_str()) {
                    "changed locked function body referenced by a contract, rt.trap() guard or locked assertion"
                } else {
                    "changed locked function body"
                };
                self.reject(name, new.span, reason.into());
            }
            return;
        }
        self.function_effects(new, &old.effects);
        let mut actual_ens: Vec<_> = flatten_conjuncts(&new.ensures)
            .into_iter()
            .map(Expr::to_source)
            .collect();
        for goal in flatten_conjuncts(&old.ensures) {
            let text = goal.to_source();
            if let Some(i) = actual_ens.iter().position(|e| e == &text) {
                actual_ens.swap_remove(i);
            } else if !proves_implication(old_prog, old, Some(&new.ensures), goal) {
                self.reject(name, new.span, format!("removed `ens {text}`"));
            }
        }
        let mut base_req: Vec<_> = flatten_conjuncts(&old.requires)
            .into_iter()
            .map(Expr::to_source)
            .collect();
        for goal in flatten_conjuncts(&new.requires) {
            let text = goal.to_source();
            if let Some(i) = base_req.iter().position(|e| e == &text) {
                base_req.swap_remove(i);
            } else if !proves_implication(old_prog, old, None, goal) {
                self.reject(name, new.span, format!("added `req {text}`"));
            }
        }
        if old.decreases.is_some() && new.decreases.is_none() {
            self.reject(name, new.span, "removed function `dec`".into());
        }
    }
}

fn flatten_conjuncts(exprs: &[Expr]) -> Vec<&Expr> {
    fn push<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let ExprKind::BinOp(ast::BinOp::And, a, b) = &e.kind {
            push(a, out);
            push(b, out);
        } else {
            out.push(e);
        }
    }
    let mut out = Vec::new();
    for e in exprs {
        push(e, &mut out);
    }
    out
}

#[derive(Default)]
struct OpaqueFields {
    receivers: BTreeSet<String>,
    paths: BTreeMap<(String, Vec<String>), String>,
}

impl OpaqueFields {
    fn project(
        &mut self,
        expr: &Expr,
        ret_var: Option<&str>,
        exits: &BTreeMap<&str, String>,
    ) -> Option<Expr> {
        let mut base = expr;
        let mut path = Vec::new();
        while let ExprKind::FieldAccess(receiver, field) = &base.kind {
            path.push(field.clone());
            base = receiver;
        }
        let ExprKind::Var(name) = &base.kind else {
            return None;
        };
        let root = if name == "ret" {
            ret_var?
        } else {
            exits.get(name.as_str()).unwrap_or(name)
        };
        if !self.receivers.contains(root) {
            return None;
        }
        let index = self.paths.len();
        let field = self
            .paths
            .entry((root.to_owned(), path))
            .or_insert_with(|| format!("$spec_lock_field_{index}"));
        Some(Expr {
            kind: ExprKind::Var(field.clone()),
            span: expr.span,
        })
    }
}

fn rewrite_contract(
    expr: &Expr,
    ret_var: Option<&str>,
    exits: &BTreeMap<&str, String>,
    opaque: &mut OpaqueFields,
) -> Option<Expr> {
    if matches!(expr.kind, ExprKind::FieldAccess(..)) {
        if let Some(field) = opaque.project(expr, ret_var, exits) {
            return Some(field);
        }
    }
    if matches!(&expr.kind, ExprKind::Quantifier { binder, .. } if opaque.receivers.contains(binder))
    {
        return None;
    }
    let mut rewrite = |e: &Expr| rewrite_contract(e, ret_var, exits, opaque);
    use ExprKind::*;
    let kind = match &expr.kind {
        Int(n) => Int(*n),
        SpecInt(lit) => SpecInt(*lit),
        Bool(b) => Bool(*b),
        Str(s) => Str(s.clone()),
        Float(f) => Float(*f),
        Unit => Unit,
        Var(name) => {
            let root = if name == "ret" {
                ret_var?
            } else {
                exits.get(name.as_str()).unwrap_or(name)
            };
            if opaque.receivers.contains(root) {
                return None;
            }
            Var(root.to_owned())
        }
        BinOp(op, a, b) => BinOp(*op, Box::new(rewrite(a)?), Box::new(rewrite(b)?)),
        UnOp(op, x) => UnOp(*op, Box::new(rewrite(x)?)),
        Cast(x, ty) => Cast(Box::new(rewrite(x)?), ty.clone()),
        Index(a, b) => Index(Box::new(rewrite(a)?), Box::new(rewrite(b)?)),
        FieldAccess(x, field) => FieldAccess(Box::new(rewrite(x)?), field.clone()),
        Call {
            callee,
            args,
            type_args,
        } => {
            if callee == "old" {
                let [entry] = args.as_slice() else {
                    return None;
                };
                return rewrite_contract(entry, None, &BTreeMap::new(), opaque);
            }
            let args = args.iter().map(rewrite).collect::<Option<Vec<_>>>()?;
            Call {
                callee: callee.clone(),
                args,
                type_args: type_args.clone(),
            }
        }
        MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => {
            let receiver = Box::new(rewrite(receiver)?);
            let args = args.iter().map(rewrite).collect::<Option<Vec<_>>>()?;
            MethodCall {
                receiver,
                method: method.clone(),
                args,
                type_args: type_args.clone(),
            }
        }
        Quantifier {
            forall,
            binder,
            lower,
            upper,
            inclusive,
            body,
        } if !exits.contains_key(binder.as_str()) => Quantifier {
            forall: *forall,
            binder: binder.clone(),
            lower: Box::new(rewrite(lower)?),
            upper: Box::new(rewrite(upper)?),
            inclusive: *inclusive,
            body: Box::new(rewrite(body)?),
        },
        ArrayLit(items) => ArrayLit(items.iter().map(rewrite).collect::<Option<Vec<_>>>()?),
        StructLit {
            name,
            fields,
            type_args,
        } => StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| Some((k.clone(), rewrite(v)?)))
                .collect::<Option<Vec<_>>>()?,
            type_args: type_args.clone(),
        },
        EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => EnumVariant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            payload: match payload {
                Some(p) => Some(Box::new(rewrite(p)?)),
                None => None,
            },
            type_args: type_args.clone(),
        },
        _ => return None,
    };
    Some(Expr {
        kind,
        span: expr.span,
    })
}

fn proves_implication(
    old_prog: &Baseline,
    old_fn: &ast::FnDecl,
    new_ensures: Option<&[Expr]>,
    goal: &Expr,
) -> bool {
    let include_ret = new_ensures.is_some() && old_fn.ret_ty != ast::Type::Unit;
    let unknown = |ty: &ast::Type| {
        let (ast::Type::Struct(name) | ast::Type::Enum(name) | ast::Type::Generic { name, .. }) =
            ty
        else {
            return false;
        };
        !old_prog.program.structs.iter().any(|s| s.name == *name)
            && !old_prog.program.enums.iter().any(|e| e.name == *name)
            && !old_prog
                .program
                .type_aliases
                .iter()
                .any(|a| a.name == *name)
    };
    let opaque_ret = include_ret && unknown(&old_fn.ret_ty);
    if !old_fn.type_params.is_empty()
        || (include_ret && !opaque_ret && old_fn.ret_ownership != ast::Ownership::Copy)
    {
        return false;
    }
    let span = old_fn.span;
    let mut params: Vec<ast::Param> = old_fn
        .params
        .iter()
        .map(|p| ast::Param {
            name: p.name.clone(),
            ty: p.ty.clone(),
            ownership: if p.ty.is_numeric() || p.ty == ast::Type::Bool {
                ast::Ownership::Copy
            } else {
                ast::Ownership::View
            },
            refinement: p.refinement.clone(),
            span: p.span,
        })
        .collect();
    let mut exits = BTreeMap::new();
    if new_ensures.is_some() {
        for (i, param) in old_fn.params.iter().enumerate() {
            if param.ownership == ast::Ownership::Inout {
                let name = format!("{}$exit", param.name);
                exits.insert(param.name.as_str(), name.clone());
                params.push(ast::Param {
                    name,
                    refinement: None,
                    ..params[i].clone()
                });
            }
        }
    }
    let ret_var = "$spec_lock_ret";
    let mut opaque = OpaqueFields::default();
    params.retain(|p| {
        if unknown(&p.ty) {
            opaque.receivers.insert(p.name.clone());
            false
        } else {
            true
        }
    });
    if opaque_ret {
        opaque.receivers.insert(ret_var.to_owned());
    }
    let goal_ret = include_ret.then_some(if opaque_ret { ret_var } else { "ret" });
    let Some(goal) = rewrite_contract(goal, goal_ret, &exits, &mut opaque) else {
        return false;
    };
    let (ret_ty, body) = if include_ret && !opaque_ret {
        params.push(ast::Param {
            name: ret_var.into(),
            ty: old_fn.ret_ty.clone(),
            ownership: if old_fn.ret_ty.is_numeric() || old_fn.ret_ty == ast::Type::Bool {
                ast::Ownership::Copy
            } else {
                ast::Ownership::View
            },
            refinement: old_fn.ret_refinement.clone(),
            span,
        });
        (
            old_fn.ret_ty.clone(),
            vec![Stmt {
                kind: StmtKind::Return(Expr {
                    kind: ExprKind::Var(ret_var.into()),
                    span,
                }),
                span,
            }],
        )
    } else {
        (ast::Type::Unit, Vec::new())
    };
    let mut requires = old_fn.requires.clone();
    if !opaque.receivers.is_empty() {
        for req in &mut requires {
            let Some(rewritten) = rewrite_contract(req, None, &BTreeMap::new(), &mut opaque) else {
                return false;
            };
            *req = rewritten;
        }
    }
    if let Some(ensures) = new_ensures {
        for clause in ensures {
            let Some(expr) =
                rewrite_contract(clause, include_ret.then_some(ret_var), &exits, &mut opaque)
            else {
                return false;
            };
            requires.push(expr);
        }
    }
    if opaque.paths.is_empty() {
        return verify_implication(old_prog, params, ret_ty, body, requires, &goal);
    }
    if opaque.paths.len() > 3 || requires.is_empty() {
        return false;
    }
    let mut opaque_names = Vec::new();
    for ((receiver, path), name) in opaque.paths {
        let Some(ty) = (old_prog.resolve_field)(&old_fn.name, &receiver, &path) else {
            opaque_names.push(name);
            continue;
        };
        if !ty.is_numeric() && ty != ast::Type::Bool {
            return false;
        }
        params.push(ast::Param {
            name,
            ty,
            ownership: ast::Ownership::Copy,
            refinement: None,
            span,
        });
    }
    if opaque_names.is_empty() {
        return verify_implication(old_prog, params, ret_ty, body, requires, &goal);
    }
    let types = [
        ast::Type::I64,
        ast::Type::U64,
        ast::Type::F64,
        ast::Type::F32,
    ];
    let combinations = types.len().pow(opaque_names.len() as u32);
    (0..combinations).all(|mut index| {
        let mut params = params.clone();
        for name in &opaque_names {
            params.push(ast::Param {
                name: name.clone(),
                ty: types[index % types.len()].clone(),
                ownership: ast::Ownership::Copy,
                refinement: None,
                span,
            });
            index /= types.len();
        }
        verify_implication(
            old_prog,
            params,
            ret_ty.clone(),
            body.clone(),
            requires.clone(),
            &goal,
        )
    })
}

fn implies_invariant(program: &Baseline, item: &ast::StructDecl, goal: &Expr) -> bool {
    if !item.type_params.is_empty()
        || rewrite_contract(goal, None, &BTreeMap::new(), &mut OpaqueFields::default()).is_none()
    {
        return false;
    }
    let params = item
        .fields
        .iter()
        .map(|(name, ty)| ast::Param {
            name: name.clone(),
            ownership: if ty.is_numeric() || *ty == ast::Type::Bool {
                ast::Ownership::Copy
            } else {
                ast::Ownership::View
            },
            ty: ty.clone(),
            refinement: None,
            span: item.span,
        })
        .collect();
    verify_implication(
        program,
        params,
        ast::Type::Unit,
        Vec::new(),
        item.invariants.clone(),
        goal,
    )
}

fn verify_implication(
    baseline: &Baseline,
    params: Vec<ast::Param>,
    ret_ty: ast::Type,
    body: Vec<Stmt>,
    requires: Vec<Expr>,
    goal: &Expr,
) -> bool {
    let check_fn = ast::FnDecl {
        is_pub: false,
        is_extern_c: false,
        is_lemma: false,
        is_ghost: false,
        crate_name: String::new(),
        name: "__spec_lock_check".into(),
        type_params: Vec::new(),
        type_bounds: Vec::new(),
        params,
        ret_ownership: ast::Ownership::Copy,
        ret_ty,
        ret_refinement: None,
        requires,
        ensures: vec![goal.clone()],
        decreases: None,
        effects: Vec::new(),
        body,
        mono_origin: None,
        method_of: None,
        method_name: None,
        span: goal.span,
    };
    let old_prog = baseline.program;
    let mut dependencies = Sites::default();
    dependencies.function(&check_fn, false);
    let mut functions = dependencies
        .reachable(old_prog, &baseline.helpers)
        .into_values()
        .cloned()
        .collect::<Vec<_>>();
    functions.push(check_fn);
    let mut synth = ast::Program {
        consts: old_prog.consts.clone(),
        resources: old_prog.resources.clone(),
        structs: old_prog.structs.clone(),
        enums: old_prog.enums.clone(),
        functions,
        ..ast::Program::default()
    };
    if word_surface::resolve_names_and_defaults(&mut synth).is_err() {
        return false;
    }
    let report = word_verify::Verifier::new(&synth).verify_uncached();
    report.diagnostics.is_empty()
}

type FieldResolver<'a> = dyn Fn(&str, &str, &[String]) -> Option<ast::Type> + 'a;

fn field_type(
    program: &ast::Program,
    ident: &str,
    function: &str,
    receiver: &str,
    path: &[String],
) -> Option<ast::Type> {
    use ast::Type;
    let f = program.functions.iter().find(|f| {
        crate::ws::demangle_local(ident, &f.name) == function
            && (ident.is_empty() || word_pkg::normalize_crate_ident(&f.crate_name) == ident)
    })?;
    let mut ty = if receiver == "$spec_lock_ret" {
        &f.ret_ty
    } else {
        &f.params
            .iter()
            .find(|p| p.name == receiver.trim_end_matches("$exit"))?
            .ty
    };
    for field in path.iter().rev() {
        let (name, args) = match ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        let item = program.structs.iter().find(|s| s.name == *name)?;
        ty = item
            .fields
            .iter()
            .find(|(n, _)| n == field)
            .map(|(_, ty)| ty)
            .or_else(|| item.models.iter().find(|m| m.name == *field).map(|m| &m.ty))?;
        if let Type::TypeParam(param) = ty {
            ty = args.get(item.type_params.iter().position(|p| p == param)?)?;
        }
    }
    Some(ty.clone())
}

struct Baseline<'a> {
    resolve_field: &'a FieldResolver<'a>,
    program: &'a ast::Program,
    helpers: BTreeMap<&'a str, &'a ast::FnDecl>,
    test_bodies: Cow<'a, BTreeSet<String>>,
    workspace_helpers: Option<&'a BTreeSet<String>>,
    locks: BTreeMap<TrapNode<'a>, BodyLock<'a>>,
}

struct BodyLock<'a> {
    params: &'a [ast::Param],
    trap: Option<TrapProjection<'a>>,
    assertions: BTreeMap<String, usize>,
    names: BTreeSet<&'a str>,
}

#[derive(Default)]
struct Scope<'a> {
    local: BTreeSet<&'a str>,
    explicit: BTreeMap<&'a str, BTreeSet<&'a str>>,
    wildcard: BTreeSet<&'a str>,
    exports: BTreeMap<String, BTreeSet<&'a str>>,
    files: BTreeSet<&'a str>,
}

impl<'a> Scope<'a> {
    fn declared(program: &'a ast::Program, public: bool) -> BTreeSet<&'a str> {
        let mut names = BTreeSet::new();
        macro_rules! declare {
            ($($items:ident),*) => {
                $(names.extend(program.$items.iter().filter(|d| !public || d.is_pub).map(|d| d.name.as_str()));)*
            };
        }
        declare!(
            functions,
            extern_fns,
            consts,
            structs,
            enums,
            ifaces,
            type_aliases,
            resources
        );
        names
    }

    fn new(program: &'a ast::Program) -> Self {
        let mut scope = Self {
            local: Self::declared(program, false),
            ..Self::default()
        };
        scope
            .files
            .extend(program.imports.iter().map(String::as_str));
        for decl in &program.uses {
            for symbol in &decl.symbols {
                if symbol == "*" {
                    scope.wildcard.insert(&decl.crate_name);
                } else {
                    scope
                        .explicit
                        .entry(symbol)
                        .or_default()
                        .insert(&decl.crate_name);
                }
            }
        }
        scope
    }

    fn resolve(&mut self, ws: &word_pkg::ResolvedWorkspace) {
        for &owner in &self.wildcard {
            let Some(key) = ws.graph.resolve_crate_name(owner) else {
                return;
            };
            let unit = &ws.crates[key];
            for name in Scope::declared(&unit.resolved_program, true) {
                let symbol = crate::ws::demangle_local(&unit.ident, name);
                self.exports
                    .entry(symbol.to_owned())
                    .or_default()
                    .insert(owner);
            }
        }
        self.wildcard.clear();
    }

    fn origins(&self, name: &str) -> &BTreeSet<&'a str> {
        self.explicit
            .get(name)
            .or_else(|| self.exports.get(name))
            .unwrap_or(&self.wildcard)
    }

    fn rebound(&self, next: &Self, name: &str) -> bool {
        if let Some((prefix, _)) = name.split_once("::") {
            return self.rebound(next, prefix);
        }
        if name.contains([':', '.']) || self.local.contains(name) {
            return false;
        }
        next.local.contains(name)
            || self.origins(name) != next.origins(name)
            || self.files != next.files
    }
}

fn may_contain_float<'a>(program: &'a ast::Program, ty: &'a ast::Type) -> bool {
    use ast::Type::*;
    let mut pending = vec![ty];
    let mut visited = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        match ty {
            F32 | F64 | Infer | TypeParam(_) => return true,
            Array(element, _) | NamedArray(element, _) | Slice(element) => pending.push(element),
            Struct(name) | Enum(name) | Generic { name, .. } => {
                if let Generic { args, .. } = ty {
                    pending.extend(args);
                }
                if !visited.insert(name) {
                    continue;
                }
                if let Some(item) = program.structs.iter().find(|s| s.name == *name) {
                    pending.extend(item.fields.iter().map(|(_, ty)| ty));
                } else if let Some(item) = program.enums.iter().find(|e| e.name == *name) {
                    pending.extend(item.variants.iter().filter_map(|v| v.payload.as_ref()));
                } else if let Some(alias) = program.type_aliases.iter().find(|a| a.name == *name) {
                    pending.push(&alias.base);
                } else {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn specifies_result(program: &ast::Program, ty: &ast::Type, ensures: &[Expr]) -> bool {
    fn independent(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Var(name) => name != "ret",
            ExprKind::FieldAccess(base, _) | ExprKind::UnOp(_, base) => independent(base),
            ExprKind::BinOp(_, a, b) => independent(a) && independent(b),
            ExprKind::Call { callee, args, .. }
                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) =>
            {
                args.len() == 2 && args.iter().all(independent)
            }
            _ => pure_operand(expr),
        }
    }
    flatten_conjuncts(ensures).into_iter().any(|expr| {
        let (left, right) = match &expr.kind {
            ExprKind::BinOp(ast::BinOp::Eq, a, b) if !may_contain_float(program, ty) => {
                (&**a, &**b)
            }
            ExprKind::Call { callee, args, .. } if callee == "same_value" => {
                let [a, b] = args.as_slice() else {
                    return false;
                };
                (a, b)
            }
            _ => return false,
        };
        [(left, right), (right, left)]
            .into_iter()
            .any(|(a, b)| matches!(&a.kind, ExprKind::Var(v) if v == "ret") && independent(b))
    })
}

fn is_deterministically_specified(program: &ast::Program, f: &ast::FnDecl) -> bool {
    f.effects.is_empty()
        && f.params
            .iter()
            .all(|p| p.ownership != ast::Ownership::Inout)
        && specifies_result(program, &f.ret_ty, &f.ensures)
}

#[derive(Default)]
struct TestGraph<'a> {
    roots: Vec<TrapNode<'a>>,
    callees: BTreeMap<TrapNode<'a>, Vec<TrapNode<'a>>>,
    bodies: Vec<(TrapNode<'a>, &'a str, String)>,
}

impl<'a> TestGraph<'a> {
    fn add(
        &mut self,
        targets: &TrapTargets<'a>,
        program: &'a ast::Program,
        sites: &BTreeMap<String, Sites<'a>>,
        owner: &'a str,
        prefix: &str,
    ) {
        targets.edges(program, sites, |from, to| {
            self.callees.entry(from).or_default().push(to);
        });
        let interfaces: BTreeMap<_, _> = program
            .iface_impls
            .iter()
            .flat_map(|imp| {
                imp.method_fns
                    .iter()
                    .map(|(method, name)| (name.as_str(), (&imp.iface_name, method)))
            })
            .collect();
        for f in &program.functions {
            let name = f.name.strip_prefix(prefix).unwrap_or(&f.name);
            let node = TrapNode::Function(&f.name);
            let test = name.starts_with("test_");
            if test {
                self.roots.push(node);
            }
            let lock_method = interfaces
                .get(f.name.as_str())
                .is_some_and(|&(iface, method)| {
                    !targets
                        .specified_methods
                        .contains(&(iface.as_str(), method.as_str()))
                });
            if test || lock_method || !is_deterministically_specified(program, f) {
                self.bodies.push((node, owner, name.to_owned()));
            }
        }
        for d in &program.drops {
            let name = d.type_name.strip_prefix(prefix).unwrap_or(&d.type_name);
            self.bodies
                .push((TrapNode::Drop(&d.type_name), owner, format!("drop {name}")));
        }
    }

    fn locked(self) -> BTreeMap<&'a str, BTreeSet<String>> {
        let reached = propagate(self.roots, self.callees);
        let mut locked = BTreeMap::<_, BTreeSet<_>>::new();
        for (node, owner, name) in self.bodies {
            if reached.contains(&node) {
                locked.entry(owner).or_default().insert(name);
            }
        }
        locked
    }
}

pub(crate) fn test_bodies(program: &ast::Program) -> BTreeSet<String> {
    let sites = sites(program);
    let targets = TrapTargets::new(program, &sites, None);
    let mut graph = TestGraph::default();
    graph.add(&targets, program, &sites, "", "");
    graph.locked().remove("").unwrap_or_default()
}

pub(crate) fn drop_changed(old: &ast::DropDecl, new: &ast::DropDecl) -> bool {
    old.self_name != new.self_name
        || block_source(&old.body, old.span) != block_source(&new.body, new.span)
}

pub(crate) fn workspace_test_bodies(
    ws: &word_pkg::ResolvedWorkspace,
) -> BTreeMap<&str, BTreeSet<String>> {
    let mut graph = TestGraph::default();
    let mut targets = TrapTargets::default();
    for unit in ws.crates.values() {
        targets.index(&unit.own_program);
    }
    for unit in ws.crates.values() {
        let program = &unit.own_program;
        graph.add(
            &targets,
            program,
            &sites(program),
            &unit.name,
            &format!("{}__", unit.ident),
        );
    }
    graph.locked()
}

fn contract_dependencies<'a>(
    program: &'a ast::Program,
    sites: &BTreeMap<String, Sites<'a>>,
    roots: &mut Sites<'a>,
) {
    for f in &program.functions {
        roots.function(f, f.is_proof());
    }
    for s in sites.values() {
        if s.declaration_span.is_some() {
            roots.calls.extend(&s.calls);
            roots.values.extend(&s.values);
            roots.methods.extend(&s.methods);
        }
        roots.exprs(s.local_contracts.iter().copied());
    }
}

pub(crate) fn merge_baseline(
    ws: &word_pkg::ResolvedWorkspace,
    sources: &BTreeMap<PathBuf, [Option<String>; 3]>,
) -> Result<word_pkg::ResolvedWorkspace, word_pkg::PkgError> {
    use word_pkg::{PkgError, PkgErrorCode, ResolvedWorkspace};
    let mut graph = ws.graph.clone();
    if let Some((path, [Some(old), _, _])) = sources.first_key_value() {
        let file = graph.root_dir.join(path);
        if sources.len() == 1
            && ws
                .crates
                .values()
                .any(|unit| unit.source_files.iter().any(|(_, path)| *path == file))
        {
            return ResolvedWorkspace::from_graph_with_source(graph, &file, old);
        }
    }
    let temp =
        crate::link::TempDir::create().map_err(|e| PkgError::new(PkgErrorCode::ManifestIo, e))?;
    let write = |relative: &Path, text: &str| {
        let path = temp.path.join(relative);
        std::fs::create_dir_all(path.parent().unwrap())
            .and_then(|_| std::fs::write(&path, text))
            .map_err(|e| {
                PkgError::new(PkgErrorCode::ManifestIo, e.to_string())
                    .with_file(relative.display().to_string())
            })
    };
    for unit in ws.crates.values() {
        for (id, path) in &unit.source_files {
            if let Ok(relative) = path.strip_prefix(&graph.root_dir) {
                if !sources.contains_key(relative) {
                    let source = ws.source_map.snapshot(*id).ok_or_else(|| {
                        PkgError::new(
                            PkgErrorCode::InvalidEntry,
                            format!("missing source for {}", path.display()),
                        )
                    })?;
                    write(relative, source.text())?;
                }
            }
        }
    }
    for (relative, [old, _, _]) in sources {
        if let Some(text) = old {
            write(relative, text)?;
        }
    }
    for spec in graph.crates.values_mut() {
        if let Ok(relative) = spec.root_dir.strip_prefix(&graph.root_dir) {
            spec.root_dir = temp.path.join(relative);
        }
    }
    graph.root_dir.clone_from(&temp.path);
    ResolvedWorkspace::from_graph(graph)
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct WorkspaceName<'a> {
    crate_ident: &'a str,
    item: &'a str,
    local: String,
    qualified: String,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum WorkspaceSink<'a> {
    Function(WorkspaceName<'a>),
    Drop(WorkspaceName<'a>),
    Default(WorkspaceName<'a>, &'a str),
    Method(&'a str),
}

fn base_name(owner: &str) -> &str {
    owner.split('<').next().unwrap_or(owner)
}

fn type_aliases<'a>(
    programs: impl Iterator<Item = &'a ast::Program>,
    public: bool,
) -> BTreeMap<&'a str, Vec<&'a str>> {
    use ast::Type::*;
    let aliases: BTreeMap<_, _> = programs
        .flat_map(|p| &p.type_aliases)
        .filter_map(|alias| {
            let name = match &alias.base {
                Struct(name) | Enum(name) | Resource { name, .. } | Generic { name, .. } => name,
                _ => return None,
            };
            Some((alias.name.as_str(), (base_name(name), alias.is_pub)))
        })
        .collect();
    let mut result = BTreeMap::<_, Vec<_>>::new();
    for (&alias, &(mut target, exported)) in &aliases {
        if public && !exported {
            continue;
        }
        let mut seen = BTreeSet::new();
        while let Some(&(next, _)) = aliases.get(target) {
            if !seen.insert(target) {
                break;
            }
            target = next;
        }
        result.entry(target).or_default().push(alias);
    }
    result
}

fn qualified_methods<'a>(
    functions: impl Iterator<Item = &'a ast::FnDecl>,
    aliases: &BTreeMap<&str, Vec<&str>>,
) -> BTreeMap<String, Vec<&'a str>> {
    let mut qualified = BTreeMap::<_, Vec<_>>::new();
    for f in functions {
        if let (Some(owner), Some(method)) = (&f.method_of, &f.method_name) {
            let base = base_name(owner);
            for name in
                std::iter::once(base).chain(aliases.get(base).into_iter().flatten().copied())
            {
                qualified
                    .entry(format!("{name}::{method}"))
                    .or_default()
                    .push(f.name.as_str());
            }
        }
    }
    qualified
}

#[derive(Default)]
pub(crate) struct WorkspaceTraps<'a> {
    bodies: BTreeSet<String>,
    sinks: BTreeSet<WorkspaceSink<'a>>,
}

pub(crate) fn workspace_trap_bodies(
    ws: &word_pkg::ResolvedWorkspace,
) -> BTreeMap<&str, WorkspaceTraps<'_>> {
    let units: Vec<_> = ws
        .crates
        .values()
        .map(|unit| (unit, sites(&unit.own_program)))
        .collect();
    let mut callees = BTreeMap::<_, Vec<_>>::new();
    let targets = TrapTargets::build(
        units.iter().map(|(unit, sites)| (&unit.own_program, sites)),
        Vec::new(),
        |from, to| callees.entry(from).or_default().push(to),
    );
    let mut roots = Vec::new();
    for (unit, sites) in &units {
        let program = &unit.own_program;
        let mut deps = Sites::default();
        contract_dependencies(program, sites, &mut deps);
        for f in &program.functions {
            if targets.function(&f.name) {
                targets.projection(&f.body, &sites[&f.name], &mut deps);
            }
        }
        for d in &program.drops {
            targets.projection(&d.body, &sites[&format!("drop {}", d.type_name)], &mut deps);
        }
        deps.definitions(program);
        roots.extend(targets.dependencies(&deps));
    }
    let reached = propagate(roots, callees);
    let mut locked = BTreeMap::new();
    let prefixes: Vec<_> = ws
        .crates
        .values()
        .map(|unit| (format!("{}__", unit.ident), &unit.ident))
        .collect();
    let aliases = type_aliases(units.iter().map(|(unit, _)| &unit.own_program), true);
    let names = |name, method: Option<&str>, include_aliases: bool| {
        std::iter::once(name)
            .chain(
                aliases
                    .get(name)
                    .filter(|_| include_aliases)
                    .into_iter()
                    .flatten()
                    .copied(),
            )
            .filter_map(|name: &str| {
                let (item, crate_ident) = prefixes
                    .iter()
                    .filter_map(|(prefix, ident)| {
                        name.strip_prefix(prefix).map(|item| (item, ident.as_str()))
                    })
                    .min_by_key(|(item, _)| item.len())?;
                let local = method.map_or_else(|| item.to_owned(), |m| format!("{item}::{m}"));
                Some(WorkspaceName {
                    crate_ident,
                    item,
                    qualified: format!("{crate_ident}::{local}"),
                    local,
                })
            })
            .collect::<Vec<_>>()
    };
    let methods: BTreeMap<_, _> = units
        .iter()
        .flat_map(|(unit, _)| &unit.own_program.functions)
        .filter_map(|f| {
            let owner = f.method_of.as_deref()?;
            let method = f.method_name.as_deref()?;
            Some((f.name.as_str(), (owner, method)))
        })
        .collect();
    for (unit, sites) in units {
        let mut traps = WorkspaceTraps::default();
        let mut dependencies: BTreeSet<_> = sites
            .values()
            .flat_map(|s| targets.dependencies(s))
            .collect();
        targets.edges(&unit.own_program, &sites, |_, to| {
            dependencies.insert(to);
        });
        for dep in &unit.deps {
            for alias in &ws.crates[dep].own_program.type_aliases {
                if alias.is_pub {
                    dependencies.insert(TrapNode::Drop(&alias.name));
                }
            }
        }
        for &node in dependencies.intersection(&targets.reached) {
            match node {
                TrapNode::Function(name) => {
                    traps.sinks.extend(
                        names(name, None, false)
                            .into_iter()
                            .map(WorkspaceSink::Function),
                    );
                    if let Some(&(owner, method)) = methods.get(name) {
                        traps.sinks.extend(
                            names(base_name(owner), Some(method), true)
                                .into_iter()
                                .map(WorkspaceSink::Function),
                        );
                    }
                }
                TrapNode::Drop(name) => traps.sinks.extend(
                    names(name, None, false)
                        .into_iter()
                        .map(WorkspaceSink::Drop),
                ),
                TrapNode::Default(name, field) => traps.sinks.extend(
                    names(name, None, true)
                        .into_iter()
                        .map(|item| WorkspaceSink::Default(item, field)),
                ),
                TrapNode::Method(method) => {
                    traps.sinks.insert(WorkspaceSink::Method(method));
                }
            }
        }
        for f in &unit.own_program.functions {
            if reached.contains(&TrapNode::Function(&f.name)) {
                traps
                    .bodies
                    .insert(crate::ws::demangle_local(&unit.ident, &f.name).to_owned());
            }
        }
        for d in &unit.own_program.drops {
            if reached.contains(&TrapNode::Drop(&d.type_name)) {
                traps.bodies.insert(format!(
                    "drop {}",
                    crate::ws::demangle_local(&unit.ident, &d.type_name)
                ));
            }
        }
        locked.insert(unit.name.as_str(), traps);
    }
    locked
}

#[derive(Default, Clone, Copy)]
pub(crate) struct WorkspaceLocks<'a> {
    pub tests: Option<&'a BTreeSet<String>>,
    pub helpers: Option<&'a WorkspaceTraps<'a>>,
}

impl<'a> Baseline<'a> {
    fn new(
        program: &'a ast::Program,
        sites: &BTreeMap<String, Sites<'a>>,
        options: LockOptions,
        workspace: WorkspaceLocks<'a>,
        resolve_field: &'a FieldResolver<'a>,
    ) -> Self {
        let prior = TrapTargets::new(program, sites, workspace.helpers);
        let mut roots = Sites::default();
        let mut functions = BTreeMap::new();
        let mut locks = BTreeMap::new();
        let mut lock =
            |node, params: &'a [ast::Param], body, span, sites: &Sites<'a>, lock_traps: bool| {
                if !lock_traps && (!options.asserts || sites.assertions.is_empty()) {
                    return;
                }
                let mut deps = Sites::default();
                let trap = lock_traps.then(|| prior.projection(body, sites, &mut deps));
                let assertions = if options.asserts {
                    prior.assertion_projections(body, span, sites, &mut deps)
                } else {
                    BTreeMap::new()
                };
                deps.definitions(program);
                roots.calls.extend(deps.calls);
                roots.values.extend(deps.values);
                roots.methods.extend(deps.methods);
                locks.insert(
                    node,
                    BodyLock {
                        params,
                        trap,
                        assertions,
                        names: deps.names,
                    },
                );
            };
        for f in &program.functions {
            functions.insert(f.name.as_str(), f);
            lock(
                TrapNode::Function(&f.name),
                &f.params,
                &f.body,
                f.span,
                &sites[&f.name],
                prior.function(&f.name),
            );
        }
        for d in &program.drops {
            lock(
                TrapNode::Drop(&d.type_name),
                &[],
                &d.body,
                d.span,
                &sites[&format!("drop {}", d.type_name)],
                true,
            );
        }
        contract_dependencies(program, sites, &mut roots);
        let test_bodies = if let Some(locked) = workspace.tests {
            Cow::Borrowed(locked)
        } else if options.tests {
            let mut graph = TestGraph::default();
            graph.add(&prior, program, sites, "", "");
            Cow::Owned(graph.locked().remove("").unwrap_or_default())
        } else {
            Cow::default()
        };
        let mut helpers = roots.reachable(program, &functions);
        if let Some(locks) = workspace.helpers {
            helpers.extend(
                functions
                    .into_iter()
                    .filter(|(name, _)| locks.bodies.contains(*name)),
            );
        }
        Self {
            program,
            resolve_field,
            test_bodies,
            workspace_helpers: workspace.helpers.map(|locks| &locks.bodies),
            helpers,
            locks,
        }
    }
}

fn root_var(mut expr: &Expr) -> Option<&str> {
    while let ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) = &expr.kind {
        expr = base;
    }
    match &expr.kind {
        ExprKind::Var(name) => Some(name),
        _ => None,
    }
}

fn write_target(stmt: &Stmt) -> Option<&str> {
    use StmtKind::*;
    match &stmt.kind {
        Assign { name, .. }
        | FieldAssign { target: name, .. }
        | IndexAssign { array: name, .. } => Some(name),
        PlaceAssign { target, .. } => root_var(target),
        _ => None,
    }
}

struct Argument<'a> {
    target: TrapNode<'a>,
    index: usize,
    variables: std::ops::Range<usize>,
    root: Option<&'a str>,
}

type LocalId = *const u8;

#[derive(Default)]
struct Sites<'a> {
    references: BTreeMap<LocalId, &'a str>,
    live: BTreeSet<LocalId>,
    declaration_span: Option<Span>,
    markers: BTreeMap<String, Vec<Span>>,
    loops: Vec<(Span, bool)>,
    assertions: Vec<&'a Expr>,
    local_contracts: Vec<&'a Expr>,
    calls: Vec<&'a str>,
    values: Vec<&'a str>,
    methods: Vec<&'a str>,
    variables: Vec<&'a str>,
    arguments: Vec<Argument<'a>>,
    literals: Vec<(&'a str, &'a [(String, Expr)])>,
    owned: Vec<&'a str>,
    owned_bindings: Vec<(&'a str, &'a str)>,
    names: BTreeSet<&'a str>,
    locals: Vec<&'a str>,
    bindings: Vec<(&'a str, &'a Stmt)>,
    payloads: Vec<(&'a str, &'a Expr)>,
    return_ty: Option<&'a ast::Type>,
    in_closure: bool,
    has_local_call: bool,
    writes: BTreeSet<&'a str>,
    captured_writes: BTreeSet<&'a str>,
    may_exit: bool,
}

impl<'a> Sites<'a> {
    fn declaration(span: Span) -> Self {
        Self {
            declaration_span: Some(span),
            ..Self::default()
        }
    }

    fn owned_type(&mut self, ty: &'a ast::Type) {
        use ast::Type::*;
        if ty.is_stored_fn() {
            return;
        }
        match ty {
            Struct(name) | Enum(name) | Resource { name, .. } => {
                self.owned.push(name);
            }
            Generic { name, args } => {
                self.construct(name, args);
            }
            Array(inner, _) | NamedArray(inner, _) | Slice(inner) => self.owned_type(inner),
            _ => {}
        }
    }

    fn construct(&mut self, name: &'a str, args: &'a [ast::Type]) {
        self.owned.push(name);
        for ty in args {
            self.owned_type(ty);
        }
    }

    fn owned_binding(&mut self, name: &'a str, ty: &'a ast::Type) {
        let start = self.owned.len();
        self.owned_type(ty);
        self.owned_bindings
            .extend(self.owned[start..].iter().map(|&ty| (name, ty)));
    }

    fn local(&mut self, name: &'a str) -> bool {
        if let Some(&decl) = self.locals.iter().rev().find(|&&local| local == name) {
            self.references.insert(name.as_ptr(), decl);
            true
        } else {
            false
        }
    }

    fn binding(&mut self, stmt: &'a Stmt) {
        if let StmtKind::Let { name, ty, .. } | StmtKind::LetMatch { name, ty, .. } = &stmt.kind {
            self.owned_binding(name, ty);
            self.bindings.push((name, stmt));
        } else if let Some(name) = write_target(stmt) {
            self.bindings.push((name, stmt));
            if !self.local(name) {
                self.writes.insert(name);
            }
        }
    }

    fn ty(&mut self, ty: &'a ast::Type, span: Span) {
        use ast::Type::*;
        match ty {
            Struct(name) | Enum(name) | Resource { name, .. } => {
                self.names.insert(name);
            }
            Generic { name, args } => {
                if let Some(sig) = ty.stored_signature() {
                    self.effects(&sig.allowed_effects, span);
                }
                self.names.insert(name);
                self.types(args, span);
            }
            Array(inner, _) | Slice(inner) => self.ty(inner, span),
            NamedArray(inner, name) => {
                self.names.insert(name);
                self.ty(inner, span);
            }
            _ => {}
        }
    }

    fn types(&mut self, types: &'a [ast::Type], span: Span) {
        for ty in types {
            self.ty(ty, span);
        }
    }

    fn definitions(&mut self, program: &'a ast::Program) {
        let mut visited = BTreeSet::new();
        self.expand_definitions(program, &mut visited);
        self.names = visited;
    }

    fn expand_definitions(&mut self, program: &'a ast::Program, visited: &mut BTreeSet<&'a str>) {
        while let Some(name) = self.names.pop_first() {
            if !visited.insert(name) {
                continue;
            }
            if let Some(c) = program.consts.iter().find(|c| c.name == name) {
                self.ty(&c.ty, c.span);
                self.expr(&c.value);
            }
            if let Some(alias) = program.type_aliases.iter().find(|t| t.name == name) {
                self.type_alias(alias);
            }
            if let Some(item) = program.structs.iter().find(|s| s.name == name) {
                self.structure(item);
                for model in &item.models {
                    self.ty(&model.ty, model.span);
                    self.expr(&model.expr);
                }
                self.locals.clear();
            }
            if let Some(item) = program.enums.iter().find(|e| e.name == name) {
                for ty in item.variants.iter().filter_map(|v| v.payload.as_ref()) {
                    self.ty(ty, item.span);
                }
            }
        }
    }

    fn structure(&mut self, item: &'a ast::StructDecl) {
        for (_, ty) in &item.fields {
            self.ty(ty, item.span);
        }
        self.exprs(item.defaults.iter().flatten());
        self.locals
            .extend(item.fields.iter().map(|(field, _)| field.as_str()));
        self.exprs(item.field_ranges.iter().flatten().chain(&item.invariants));
    }

    fn type_alias(&mut self, alias: &'a ast::TypeAlias) {
        self.ty(&alias.base, alias.span);
        self.locals.push("v");
        self.exprs(&alias.refinement);
        self.locals.pop();
    }

    fn params(&mut self, params: &'a [ast::Param]) {
        for param in params {
            self.locals.push(&param.name);
            self.ty(&param.ty, param.span);
        }
        self.exprs(params.iter().filter_map(|p| p.refinement.as_ref()));
    }

    fn type_bounds(&mut self, groups: &'a [(String, Vec<ast::Bound>)]) {
        for (_, bounds) in groups {
            for bound in bounds {
                match bound {
                    ast::Bound::Interface(b) => {
                        self.names.insert(&b.iface);
                        self.types(&b.args, b.span);
                    }
                    ast::Bound::Callable(b) => {
                        self.effects(&b.allowed_effects, b.span);
                        for param in &b.inputs {
                            self.ty(&param.ty, b.span);
                        }
                        self.ty(&b.result.ty, b.span);
                    }
                }
            }
        }
    }

    fn function(&mut self, f: &'a ast::FnDecl, include_body: bool) {
        self.ty(&f.ret_ty, f.span);
        self.type_bounds(&f.type_bounds);
        self.params(&f.params);
        self.exprs(
            f.requires
                .iter()
                .chain(&f.ensures)
                .chain(&f.ret_refinement)
                .chain(&f.decreases),
        );
        if include_body {
            self.body(&f.body);
        }
        self.locals.clear();
    }

    fn reachable(
        mut self,
        program: &'a ast::Program,
        functions: &BTreeMap<&'a str, &'a ast::FnDecl>,
    ) -> BTreeMap<&'a str, &'a ast::FnDecl> {
        let aliases = type_aliases(std::iter::once(program), false);
        let qualified = qualified_methods(functions.values().copied(), &aliases);
        let mut found = BTreeMap::new();
        let mut visited = BTreeSet::new();
        loop {
            self.expand_definitions(program, &mut visited);
            self.calls.append(&mut self.values);
            for method in self.methods.drain(..) {
                self.calls.extend(
                    functions
                        .values()
                        .filter(|f| f.method_name.as_deref() == Some(method))
                        .map(|f| f.name.as_str()),
                );
            }
            let Some(name) = self.calls.pop() else {
                break;
            };
            for key in
                std::iter::once(name).chain(qualified.get(name).into_iter().flatten().copied())
            {
                let Some(&f) = functions.get(key) else {
                    continue;
                };
                if found.insert(f.name.as_str(), f).is_none() {
                    self.function(f, true);
                }
            }
        }
        found
    }

    fn marker(&mut self, marker: &str, span: Span) {
        if matches!(
            marker,
            "raw_mem" | "ffi" | "diverge" | "rt.trap" | "trusted_model"
        ) {
            self.markers.entry(marker.into()).or_default().push(span);
        }
    }

    fn effects(&mut self, effects: &[String], span: Span) {
        for effect in effects {
            self.marker(effect, span);
        }
    }

    fn arm(&mut self, scrutinee: &'a Expr, arm: &'a ast::MatchArm) {
        self.exprs(&arm.pattern);
        let before = self.locals.len();
        if let Some(name) = arm.binding.as_deref() {
            self.payloads.push((name, scrutinee));
            self.locals.push(name);
        }
        if let Some(pattern) = &arm.pattern {
            self.locals
                .extend(pattern.pattern_bindings().into_iter().map(|(name, _)| name));
        }
        self.body(&arm.body);
        self.locals.truncate(before);
    }

    fn body(&mut self, body: &'a [Stmt]) {
        let scope = self.locals.len();
        for stmt in body {
            self.binding(stmt);
            if let StmtKind::Let { refinement, .. } | StmtKind::LetMatch { refinement, .. } =
                &stmt.kind
            {
                self.local_contracts.extend(refinement);
                self.exprs(refinement);
            }
            match &stmt.kind {
                StmtKind::While {
                    invariants,
                    decreases,
                    ..
                } => {
                    self.loops.push((stmt.span, decreases.is_some()));
                    self.local_contracts.extend(invariants);
                    self.exprs(invariants.iter().chain(decreases));
                }
                StmtKind::GhostLet { value, .. } => self.expr(value),
                StmtKind::Return(value) => {
                    self.may_exit = true;
                    if !self.in_closure {
                        if let (Some(name), Some(ty)) = (root_var(value), self.return_ty) {
                            self.owned_binding(name, ty);
                        }
                    }
                }
                StmtKind::Break | StmtKind::Continue => self.may_exit = true,
                _ => {}
            }
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| self.expr(e));
            if let StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } = &stmt.kind
            {
                for arm in arms {
                    self.arm(scrutinee, arm);
                }
            } else {
                for block in word_cap::items::child_blocks(stmt) {
                    self.body(block);
                }
            }
            if let StmtKind::Let { name, ty, .. }
            | StmtKind::LetMatch { name, ty, .. }
            | StmtKind::GhostLet { name, ty, .. } = &stmt.kind
            {
                self.ty(ty, stmt.span);
                self.locals.push(name);
            }
        }
        self.locals.truncate(scope);
    }

    fn exprs(&mut self, exprs: impl IntoIterator<Item = &'a Expr>) {
        for e in exprs {
            self.expr(e);
        }
    }

    fn arguments(
        &mut self,
        target: TrapNode<'a>,
        span: Span,
        type_args: &'a [ast::Type],
        args: impl IntoIterator<Item = &'a Expr>,
    ) {
        for ty in type_args {
            self.ty(ty, span);
            self.owned_type(ty);
        }
        for (index, arg) in args.into_iter().enumerate() {
            let start = self.variables.len();
            let free = self.values.len();
            self.expr(arg);
            if self.in_closure {
                self.captured_writes.extend(&self.values[free..]);
            }
            if start < self.variables.len() {
                self.arguments.push(Argument {
                    target,
                    index,
                    variables: start..self.variables.len(),
                    root: root_var(arg),
                });
            }
        }
    }

    fn expr(&mut self, e: &'a Expr) {
        use ExprKind::*;
        match &e.kind {
            Var(name) if name != "ret" => {
                self.variables.push(name);
                if !self.local(name) {
                    self.names.insert(name);
                    self.values.push(name);
                }
            }
            Call {
                callee,
                args,
                type_args,
            } => {
                if callee == "assert" {
                    self.assertions.push(e);
                }
                if !self.local(callee) {
                    if let Some((prefix, _)) = callee.split_once("::") {
                        self.names.insert(prefix);
                    }
                    self.names.insert(callee);
                    self.calls.push(callee);
                } else if !self.in_closure {
                    self.has_local_call = true;
                }
                self.marker(callee, e.span);
                for effect in word_cap::intrinsic_required_effects(callee) {
                    self.marker(effect, e.span);
                }
                self.arguments(TrapNode::Function(callee), e.span, type_args, args);
            }
            MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                self.methods.push(method);
                self.arguments(
                    TrapNode::Method(method),
                    e.span,
                    type_args,
                    std::iter::once(&**receiver).chain(args),
                );
            }
            Quantifier {
                lower,
                upper,
                body,
                binder,
                ..
            } => {
                self.exprs([&**lower, upper]);
                self.locals.push(binder);
                self.expr(body);
                self.locals.pop();
            }
            BinOp(_, a, b) | Index(a, b) => self.exprs([&**a, b]),
            Cast(x, ty) => {
                self.ty(ty, e.span);
                self.expr(x);
            }
            ArrayRepeatConst(x, name) => {
                self.names.insert(name);
                self.expr(x);
            }
            Try(x) => {
                self.may_exit = true;
                self.expr(x);
            }
            UnOp(_, x) | FieldAccess(x, _) | ArrayRepeat(x, _) => self.expr(x),
            ArrayLit(items) => self.exprs(items),
            StructLit {
                name,
                fields,
                type_args,
            } => {
                self.names.insert(name);
                self.literals.push((name, fields));
                self.construct(name, type_args);
                self.types(type_args, e.span);
                self.exprs(fields.iter().map(|(_, x)| x));
            }
            EnumVariant {
                enum_name,
                payload,
                type_args,
                ..
            } => {
                self.names.insert(enum_name);
                self.construct(enum_name, type_args);
                self.types(type_args, e.span);
                self.exprs(payload.as_deref());
            }
            Closure(c) => {
                let before = self.locals.len();
                let in_closure = std::mem::replace(&mut self.in_closure, true);
                let writes = std::mem::take(&mut self.writes);
                let may_exit = self.may_exit;
                for p in &c.params {
                    self.locals.push(&p.name);
                    if let Some(ty) = &p.ty {
                        self.ty(ty, p.origin);
                    }
                }
                if let Some(hint) = &c.result_hint {
                    self.ty(&hint.ty, e.span);
                }
                match &c.body {
                    ast::ClosureBody::Expr(x) => self.expr(x),
                    ast::ClosureBody::Block(block) => self.body(block),
                }
                self.captured_writes.append(&mut self.writes);
                self.in_closure = in_closure;
                self.writes = writes;
                self.may_exit = may_exit;
                self.locals.truncate(before);
            }
            IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond);
                self.body(then_body);
                self.body(else_body);
            }
            MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.arm(scrutinee, arm);
                }
            }
            _ => {}
        }
    }
}

fn sites(program: &ast::Program) -> BTreeMap<String, Sites<'_>> {
    let mut result = BTreeMap::<String, Sites>::new();
    for f in &program.functions {
        let s = result.entry(f.name.clone()).or_default();
        s.owned_type(&f.ret_ty);
        for param in &f.params {
            if matches!(param.ownership, ast::Ownership::Own | ast::Ownership::Inout) {
                s.owned_binding(&param.name, &param.ty);
            }
        }
        s.effects(&f.effects, f.span);
        if f.is_extern_c {
            s.marker("ffi", f.span);
        }
        s.return_ty = Some(&f.ret_ty);
        s.function(f, true);
    }
    for d in &program.drops {
        let s = result.entry(format!("drop {}", d.type_name)).or_default();
        s.owned_bindings.push((&d.self_name, &d.type_name));
        s.effects(&d.effects, d.span);
        s.locals.push(&d.self_name);
        s.body(&d.body);
        s.locals.clear();
    }
    for i in &program.ifaces {
        for m in &i.methods {
            let s = result
                .entry(format!("iface {}.{}", i.name, m.name))
                .or_insert_with(|| Sites::declaration(m.span));
            s.params(&m.params);
            s.ty(&m.ret_ty, m.span);
            s.effects(&m.effects, m.span);
            s.exprs(
                m.requires
                    .iter()
                    .chain(&m.ensures)
                    .chain(&m.ret_refinement)
                    .chain(&m.decreases),
            );
            s.locals.clear();
        }
    }
    for imp in &program.iface_impls {
        let mut s = Sites::declaration(imp.span);
        s.names.insert(&imp.iface_name);
        s.types(&imp.iface_args, imp.span);
        s.ty(&imp.target_ty, imp.span);
        s.type_bounds(&imp.type_bounds);
        result.insert(impl_name(imp), s);
    }
    for item in &program.structs {
        let mut s = Sites::declaration(item.span);
        s.structure(item);
        for m in &item.models {
            let model = result
                .entry(format!("model {}.{}", item.name, m.name))
                .or_insert_with(|| Sites::declaration(m.span));
            model.locals.clone_from(&s.locals);
            model.ty(&m.ty, m.span);
            model.expr(&m.expr);
            model.locals.clear();
        }
        result.insert(format!("struct {}", item.name), s);
    }
    for t in &program.type_aliases {
        let mut s = Sites::declaration(t.span);
        s.type_alias(t);
        result.insert(format!("type {}", t.name), s);
    }
    for c in &program.consts {
        let mut s = Sites::declaration(c.span);
        s.ty(&c.ty, c.span);
        s.expr(&c.value);
        result.insert(format!("const {}", c.name), s);
    }
    for e in &program.enums {
        let mut s = Sites::declaration(e.span);
        for ty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
            s.ty(ty, e.span);
        }
        result.insert(format!("enum {}", e.name), s);
    }
    for f in &program.extern_fns {
        let mut s = Sites::declaration(f.span);
        s.params(&f.params);
        s.ty(&f.ret_ty, f.span);
        s.effects(&f.effects, f.span);
        if !s.markers.contains_key("ffi") {
            s.marker("ffi", f.span);
        }
        s.exprs(f.requires.iter().chain(&f.ensures));
        result.insert(format!("extern {}", f.name), s);
    }
    result
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum TrapNode<'a> {
    Function(&'a str),
    Method(&'a str),
    Default(&'a str, &'a str),
    Drop(&'a str),
}

struct TrapProjection<'a> {
    body: Vec<Stmt>,
    implicit: BTreeSet<TrapNode<'a>>,
}

struct Aliases<'a> {
    references: BTreeMap<LocalId, &'a str>,
    borrowed: BTreeMap<LocalId, BTreeSet<LocalId>>,
    trapping: BTreeSet<&'a str>,
    trapping_drops: BTreeSet<&'a str>,
    closure_writes: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

impl Aliases<'_> {
    fn binding(&self, name: &str) -> Option<LocalId> {
        self.references
            .get(&name.as_ptr())
            .map(|decl| decl.as_ptr())
    }

    fn track(&self, deps: &mut Sites, exprs: &Sites) {
        for name in exprs.variables.iter().chain(&exprs.calls).copied().chain(
            exprs
                .bindings
                .iter()
                .filter_map(|(_, stmt)| write_target(stmt)),
        ) {
            if let Some(id) = self.binding(name) {
                deps.live.insert(id);
                if let Some(roots) = self.borrowed.get(&id) {
                    deps.live.extend(roots);
                }
            }
        }
    }

    fn affects(&self, name: &str, deps: &Sites) -> bool {
        let Some(id) = self.binding(name) else {
            return deps.names.contains(name);
        };
        deps.live.contains(&id)
            || self
                .borrowed
                .get(&id)
                .is_some_and(|roots| !roots.is_disjoint(&deps.live))
    }

    fn mutates(&self, exprs: &Sites, affected: impl Fn(&str) -> bool) -> bool {
        exprs
            .bindings
            .iter()
            .filter_map(|(_, stmt)| write_target(stmt))
            .any(&affected)
            || exprs.captured_writes.iter().any(|name| affected(name))
            || exprs.names.iter().any(|name| {
                self.closure_writes
                    .get(name)
                    .is_some_and(|writes| writes.iter().any(|name| affected(name)))
            })
    }
}

struct CallSignature<'a> {
    params: &'a [ast::Param],
    generic: bool,
    scalar: bool,
    returns_drop: bool,
}

impl CallSignature<'_> {
    fn may_mutate(&self, index: usize) -> bool {
        self.generic
            || self
                .params
                .get(index)
                .is_none_or(|p| matches!(p.ownership, ast::Ownership::Own | ast::Ownership::Inout))
    }
}

#[derive(Default)]
struct TrapTargets<'a> {
    direct: BTreeSet<&'a str>,
    specified_methods: BTreeSet<(&'a str, &'a str)>,
    reached: BTreeSet<TrapNode<'a>>,
    qualified: BTreeMap<String, Vec<&'a str>>,
    defaults: BTreeMap<&'a str, Vec<&'a str>>,
    signatures: BTreeMap<TrapNode<'a>, Vec<CallSignature<'a>>>,
}

fn propagate<T: Copy + Ord>(
    mut pending: Vec<T>,
    mut dependents: BTreeMap<T, Vec<T>>,
) -> BTreeSet<T> {
    let mut reached = BTreeSet::new();
    while let Some(node) = pending.pop() {
        if reached.insert(node) {
            pending.extend(dependents.remove(&node).into_iter().flatten());
        }
    }
    reached
}

impl<'a> TrapTargets<'a> {
    fn index(&mut self, program: &'a ast::Program) {
        for iface in &program.ifaces {
            for method in &iface.methods {
                if method.effects.is_empty()
                    && method
                        .params
                        .iter()
                        .all(|p| p.ownership != ast::Ownership::Inout)
                    && specifies_result(program, &method.ret_ty, &method.ensures)
                {
                    self.specified_methods.insert((&iface.name, &method.name));
                }
            }
        }
        for item in &program.structs {
            for ((field, _), default) in item.fields.iter().zip(&item.defaults) {
                if default.is_some() {
                    self.defaults.entry(&item.name).or_default().push(field);
                }
            }
        }
    }

    fn edges(
        &self,
        program: &'a ast::Program,
        sites: &BTreeMap<String, Sites<'a>>,
        mut edge: impl FnMut(TrapNode<'a>, TrapNode<'a>),
    ) -> Vec<TrapNode<'a>> {
        use TrapNode::*;
        let mut pending = Vec::new();
        for f in &program.functions {
            if let Some(method) = &f.method_name {
                edge(Method(method), Function(&f.name));
            }
        }
        let mut connect = |node, s: &Sites<'a>| {
            if s.markers.contains_key("rt.trap") {
                pending.push(node);
            }
            for target in self.dependencies(s) {
                edge(node, target);
            }
        };
        for f in &program.functions {
            connect(Function(&f.name), &sites[&f.name]);
        }
        for c in &program.consts {
            connect(Function(&c.name), &sites[&format!("const {}", c.name)]);
        }
        for f in &program.extern_fns {
            let mut result = Sites::default();
            result.owned_type(&f.ret_ty);
            connect(Function(&f.name), &result);
        }
        for d in &program.drops {
            connect(Drop(&d.type_name), &sites[&format!("drop {}", d.type_name)]);
        }
        for item in &program.structs {
            let mut members = Sites::default();
            for (field, ty) in &item.fields {
                if !item.view_fields.contains(field) {
                    members.owned_type(ty);
                }
            }
            connect(Drop(&item.name), &members);
            for ((field, _), default) in item.fields.iter().zip(&item.defaults) {
                if let Some(value) = default {
                    let mut s = Sites::default();
                    s.expr(value);
                    connect(Default(&item.name, field), &s);
                }
            }
        }
        for item in &program.enums {
            let mut members = Sites::default();
            for ty in item.variants.iter().filter_map(|v| v.payload.as_ref()) {
                members.owned_type(ty);
            }
            connect(Drop(&item.name), &members);
        }
        for alias in &program.type_aliases {
            let mut members = Sites::default();
            members.owned_type(&alias.base);
            connect(Drop(&alias.name), &members);
        }
        pending
    }

    fn new(
        program: &'a ast::Program,
        sites: &BTreeMap<String, Sites<'a>>,
        workspace: Option<&'a WorkspaceTraps<'a>>,
    ) -> Self {
        let mut pending = Vec::new();
        if let Some(locks) = workspace {
            let scope = Scope::new(program);
            for sink in &locks.sinks {
                let name = match sink {
                    WorkspaceSink::Function(n)
                    | WorkspaceSink::Drop(n)
                    | WorkspaceSink::Default(n, _) => n,
                    WorkspaceSink::Method(method) => {
                        pending.push(TrapNode::Method(method));
                        continue;
                    }
                };
                let imported = !scope.local.contains(name.item)
                    && scope.origins(name.item).contains(name.crate_ident)
                    && !(matches!(sink, WorkspaceSink::Drop(_))
                        && sites.contains_key(&format!("drop {}", name.item)));
                for key in std::iter::once(&name.qualified).chain(imported.then_some(&name.local)) {
                    pending.push(match sink {
                        WorkspaceSink::Function(_) => TrapNode::Function(key),
                        WorkspaceSink::Drop(_) => TrapNode::Drop(key),
                        WorkspaceSink::Default(_, field) => TrapNode::Default(key, field),
                        WorkspaceSink::Method(_) => unreachable!(),
                    });
                }
            }
        }
        Self::build([(program, sites)], pending, |_, _| {})
    }

    fn build<'b>(
        programs: impl IntoIterator<Item = (&'a ast::Program, &'b BTreeMap<String, Sites<'a>>)> + Clone,
        mut pending: Vec<TrapNode<'a>>,
        mut edge: impl FnMut(TrapNode<'a>, TrapNode<'a>),
    ) -> Self
    where
        'a: 'b,
    {
        let mut targets = Self::default();
        for (program, _) in programs.clone() {
            targets.index(program);
        }
        let aliases = type_aliases(programs.clone().into_iter().map(|(p, _)| p), false);
        targets.qualified = qualified_methods(
            programs.clone().into_iter().flat_map(|(p, _)| &p.functions),
            &aliases,
        );
        pending.retain(|node| {
            !matches!(node, TrapNode::Function(name) if targets.qualified.contains_key(*name))
        });
        for &node in &pending {
            if let TrapNode::Default(name, field) = node {
                targets.defaults.entry(name).or_default().push(field);
            }
        }
        let mut callers = BTreeMap::<_, Vec<_>>::new();
        for &node in &pending {
            if let TrapNode::Function(name) = node {
                if let Some((owner, method)) = name.rsplit_once("::") {
                    for alias in aliases.get(owner).into_iter().flatten() {
                        targets
                            .qualified
                            .entry(format!("{alias}::{method}"))
                            .or_default()
                            .push(name);
                    }
                }
            }
        }

        for (target, names) in aliases {
            for alias in names {
                if let Some(fields) = targets.defaults.get(target).cloned() {
                    for &field in &fields {
                        let from = TrapNode::Default(alias, field);
                        let to = TrapNode::Default(target, field);
                        callers.entry(to).or_default().push(from);
                        edge(from, to);
                    }
                    targets.defaults.insert(alias, fields);
                }
            }
        }
        for (program, sites) in programs.clone() {
            pending.extend(targets.edges(program, sites, |from, to| {
                callers.entry(to).or_default().push(from);
                edge(from, to);
            }));
        }
        targets.reached = propagate(pending, callers);
        for (program, sites) in programs {
            targets.signatures(program, sites);
        }
        targets
    }

    fn signatures(&mut self, program: &'a ast::Program, sites: &BTreeMap<String, Sites<'a>>) {
        use TrapNode::*;
        for f in &program.functions {
            if sites[&f.name].markers.contains_key("rt.trap") {
                self.direct.insert(&f.name);
            }
            let generic = !f.type_params.is_empty();
            self.signature(Function(&f.name), &f.params, generic, &f.ret_ty);
            if let Some(method) = f.method_name.as_deref() {
                self.signature(Method(method), &f.params, generic, &f.ret_ty);
            }
        }
        for f in &program.extern_fns {
            self.signature(Function(&f.name), &f.params, false, &f.ret_ty);
        }
    }

    fn type_drops(&self, ty: &'a ast::Type) -> bool {
        let mut sites = Sites::default();
        sites.owned_type(ty);
        self.reaches_target(&sites)
    }

    fn signature(
        &mut self,
        target: TrapNode<'a>,
        params: &'a [ast::Param],
        generic: bool,
        ty: &'a ast::Type,
    ) {
        let returns_drop = self.type_drops(ty);
        self.signatures
            .entry(target)
            .or_default()
            .push(CallSignature {
                params,
                generic,
                scalar: Self::scalar(ty),
                returns_drop,
            });
    }

    fn callees(&self, target: TrapNode<'a>) -> impl Iterator<Item = TrapNode<'a>> + '_ {
        let functions = match target {
            TrapNode::Function(name) => self.qualified.get(name),
            _ => None,
        };
        functions
            .into_iter()
            .flatten()
            .copied()
            .map(TrapNode::Function)
            .chain(functions.is_none().then_some(target))
    }

    fn function(&self, name: &'a str) -> bool {
        self.callees(TrapNode::Function(name))
            .any(|node| self.reached.contains(&node))
    }

    fn dependencies<'b>(&'b self, s: &'b Sites<'a>) -> impl Iterator<Item = TrapNode<'a>> + 'b {
        use TrapNode::*;
        let functions = s
            .calls
            .iter()
            .chain(&s.values)
            .flat_map(|name| self.callees(TrapNode::Function(name)));
        let defaults = s.literals.iter().flat_map(|&(name, fields)| {
            self.defaults
                .get(name)
                .into_iter()
                .flatten()
                .filter_map(move |&field| {
                    (!fields.iter().any(|(key, _)| key == field)).then_some(Default(name, field))
                })
        });
        functions
            .chain(s.methods.iter().map(|m| Method(m)))
            .chain(s.owned.iter().map(|ty| Drop(ty)))
            .chain(defaults)
    }

    fn reaches_target(&self, sites: &Sites<'a>) -> bool {
        sites.markers.contains_key("rt.trap")
            || self
                .dependencies(sites)
                .any(|target| self.reached.contains(&target))
    }

    fn signatures_for(
        &self,
        target: TrapNode<'a>,
    ) -> Option<impl Iterator<Item = &CallSignature<'a>>> {
        let mut signatures = self
            .callees(target)
            .filter_map(|node| self.signatures.get(&node))
            .flatten()
            .peekable();
        signatures.peek()?;
        Some(signatures)
    }

    fn passes_drop(&self, sites: &Sites<'a>, aliases: &Aliases) -> bool {
        self.passes_mutable(sites, |name| aliases.trapping_drops.contains(name))
    }

    fn passes_mutable(&self, sites: &Sites<'a>, affected: impl Fn(&str) -> bool) -> bool {
        sites.arguments.iter().any(|arg| {
            sites.variables[arg.variables.clone()]
                .iter()
                .any(|v| affected(v))
                && self
                    .signatures_for(arg.target)
                    .is_none_or(|mut signatures| signatures.any(|s| s.may_mutate(arg.index)))
        })
    }

    fn reached_by(&self, sites: &Sites<'a>, aliases: &Aliases) -> bool {
        self.reaches_target(sites)
            || self.passes_drop(sites, aliases)
            || aliases.mutates(sites, |name| aliases.trapping_drops.contains(name))
            || sites
                .calls
                .iter()
                .chain(&sites.values)
                .any(|n| aliases.trapping.contains(n))
    }

    fn scalar(ty: &ast::Type) -> bool {
        ty.is_numeric() || matches!(ty, ast::Type::Bool | ast::Type::Unit)
    }

    fn scalar_call(&self, value: &'a Expr) -> bool {
        let target = match &value.kind {
            ExprKind::Call { callee, .. } => TrapNode::Function(callee),
            ExprKind::MethodCall { method, .. } => TrapNode::Method(method),
            _ => return false,
        };
        self.signatures_for(target)
            .is_some_and(|mut s| s.all(|sig| sig.scalar))
    }

    fn aliases(&self, sites: &Sites<'a>) -> Aliases<'a> {
        use StmtKind::*;
        let mut dependents = BTreeMap::<_, Vec<_>>::new();
        let mut pending = Vec::new();
        let mut drop_dependents = BTreeMap::<_, Vec<_>>::new();
        let mut drops = Vec::new();
        for &(name, ty) in &sites.owned_bindings {
            if self.reached.contains(&TrapNode::Drop(ty)) {
                drops.push(name);
            }
        }
        for arg in &sites.arguments {
            let Some(root) = arg.root else { continue };
            if self.signatures_for(arg.target).is_some_and(|signatures| {
                signatures
                    .filter_map(|s| s.params.get(arg.index))
                    .any(|param| self.type_drops(&param.ty))
            }) {
                drops.push(root);
            }
        }
        let mut borrowed = BTreeMap::<LocalId, BTreeSet<LocalId>>::new();
        for &(name, stmt) in &sites.bindings {
            let mut inputs = Sites::default();
            match &stmt.kind {
                Let {
                    ownership: ast::Ownership::Inout | ast::Ownership::View,
                    value,
                    ..
                } => {
                    if let Some(root) = root_var(value) {
                        inputs.variables.push(root);
                    } else {
                        inputs.expr(value);
                    }
                }
                LetMatch {
                    ownership: ast::Ownership::Inout | ast::Ownership::View,
                    ..
                } => {
                    inputs.body(std::slice::from_ref(stmt));
                }
                _ => continue,
            }
            let mut roots = BTreeSet::new();
            for input in inputs.variables {
                if let Some(decl) = sites.references.get(&input.as_ptr()) {
                    let id = decl.as_ptr();
                    if let Some(prior) = borrowed.get(&id) {
                        roots.extend(prior);
                    } else {
                        roots.insert(id);
                    }
                }
            }
            borrowed.insert(name.as_ptr(), roots);
        }
        let bindings = sites.bindings.iter().filter_map(|&(name, stmt)| {
            let mut binding = Sites::default();
            match &stmt.kind {
                Let { ty, .. } | LetMatch { ty, .. } if Self::scalar(ty) => return None,
                LetMatch { .. } => binding.body(std::slice::from_ref(stmt)),
                Let { value, .. } | Assign { value, .. } if self.scalar_call(value) => return None,
                Let { value, .. }
                | Assign { value, .. }
                | FieldAssign { value, .. }
                | IndexAssign { value, .. }
                | PlaceAssign { value, .. } => binding.expr(value),
                _ => return None,
            }
            Some((name, binding))
        });
        let payloads = sites.payloads.iter().map(|&(name, scrutinee)| {
            let mut binding = Sites::default();
            binding.expr(scrutinee);
            (name, binding)
        });
        let mut writes = Vec::new();
        for (name, binding) in bindings.chain(payloads) {
            if self.reaches_target(&binding) {
                pending.push(name);
            }
            if self.dependencies(&binding).any(|node| match node {
                TrapNode::Drop(_) => self.reached.contains(&node),
                _ => self
                    .signatures
                    .get(&node)
                    .is_some_and(|s| s.iter().any(|sig| sig.returns_drop)),
            }) {
                drops.push(name);
            }
            for dep in binding.variables {
                drop_dependents.entry(dep).or_default().push(name);
            }
            writes.extend(binding.captured_writes.into_iter().map(|var| (name, var)));
            for dep in binding.calls.into_iter().chain(binding.values) {
                dependents.entry(dep).or_default().push(name);
            }
        }
        let mut closure_writes = BTreeMap::<_, BTreeSet<_>>::new();
        while let Some((name, var)) = writes.pop() {
            if closure_writes.entry(name).or_default().insert(var) {
                if let Some(aliases) = dependents.get(name) {
                    writes.extend(aliases.iter().map(|&alias| (alias, var)));
                }
            }
        }
        Aliases {
            references: sites.references.clone(),
            borrowed,
            trapping: propagate(pending, dependents),
            trapping_drops: propagate(drops, drop_dependents),
            closure_writes,
        }
    }

    fn direct_sinks(&self, expr: &'a Expr, calls: &mut Vec<&'a Expr>) -> bool {
        use ExprKind::*;
        match &expr.kind {
            Call { callee, .. } if self.function(callee) || callee == "rt.trap" => {
                calls.push(expr);
                true
            }
            MethodCall { method, .. } if self.reached.contains(&TrapNode::Method(method)) => {
                calls.push(expr);
                true
            }
            BinOp(ast::BinOp::And | ast::BinOp::Or, ..) => false,
            BinOp(_, a, b) => self.direct_sinks(a, calls) && self.direct_sinks(b, calls),
            UnOp(_, a) | Cast(a, _) => self.direct_sinks(a, calls),
            Call { callee, args, .. }
                if matches!(
                    callee.as_str(),
                    "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                ) =>
            {
                args.iter().all(|arg| self.direct_sinks(arg, calls))
            }
            Call { callee, args, .. } => {
                self.signatures_for(TrapNode::Function(callee))
                    .is_some_and(|mut signatures| {
                        signatures
                            .all(|sig| sig.scalar && (0..args.len()).all(|i| !sig.may_mutate(i)))
                    })
                    && args.iter().all(|arg| self.direct_sinks(arg, calls))
            }
            _ => pure_operand(expr),
        }
    }

    fn projection(
        &self,
        body: &'a [Stmt],
        sites: &Sites<'a>,
        deps: &mut Sites<'a>,
    ) -> TrapProjection<'a> {
        let aliases = self.aliases(sites);
        let mut slice = lock_slice(body, false, deps, self, &aliases, None);
        super::replay::strip_loop_proofs(&mut slice);
        normalize_guards(&mut slice);
        let implicit = self
            .dependencies(sites)
            .filter(|node| {
                matches!(node, TrapNode::Drop(_) | TrapNode::Default(..))
                    && self.reached.contains(node)
            })
            .collect();
        TrapProjection {
            body: slice,
            implicit,
        }
    }

    fn assertion_projections(
        &self,
        body: &'a [Stmt],
        span: Span,
        sites: &Sites<'a>,
        deps: &mut Sites<'a>,
    ) -> BTreeMap<String, usize> {
        let mut projections = BTreeMap::new();
        if sites.assertions.is_empty() {
            return projections;
        }
        let aliases = self.aliases(sites);
        for &assertion in &sites.assertions {
            let mut inputs = Sites::default();
            let slice = lock_slice(body, false, &mut inputs, self, &aliases, Some(assertion));
            *projections
                .entry(projection_source(slice, span))
                .or_default() += 1;
            deps.names.extend(inputs.names);
            deps.calls.extend(inputs.calls);
            deps.values.extend(inputs.values);
            deps.methods.extend(inputs.methods);
        }
        projections
    }
}

fn projection_source(mut slice: Vec<Stmt>, span: Span) -> String {
    if slice.is_empty() {
        return String::new();
    }
    super::replay::strip_loop_proofs(&mut slice);
    normalize_guards(&mut slice);
    block_source(&slice, span)
}

fn pure_operand(expr: &Expr) -> bool {
    use ExprKind::*;
    match &expr.kind {
        Var(_) | Int(_) | SpecInt(_) | Bool(_) | Str(_) | Float(_) | Unit => true,
        UnOp(ast::UnOp::Neg, value) => matches!(value.kind, Int(_) | SpecInt(_)),
        FieldAccess(base, _) => pure_operand(base),
        _ => false,
    }
}

fn normalize_comparison(expr: &mut Expr) {
    use ast::BinOp::*;
    match &mut expr.kind {
        ExprKind::BinOp(op, a, b) => {
            normalize_comparison(a);
            normalize_comparison(b);
            if matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
                && pure_operand(a)
                && pure_operand(b)
                && a.to_source() > b.to_source()
            {
                std::mem::swap(a, b);
                *op = match *op {
                    Lt => Gt,
                    Le => Ge,
                    Gt => Lt,
                    Ge => Le,
                    other => other,
                };
            }
        }
        ExprKind::UnOp(op, value) => {
            normalize_comparison(value);
            if *op == ast::UnOp::Not {
                if let ExprKind::BinOp(cmp @ (Eq | Ne), _, _) = &mut value.kind {
                    *cmp = if *cmp == Eq { Ne } else { Eq };
                    expr.kind = std::mem::replace(&mut value.kind, ExprKind::Unit);
                }
            }
        }
        ExprKind::Call { callee, args, .. } if callee == "assert" => {
            for arg in args {
                normalize_comparison(arg);
            }
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            normalize_comparison(cond);
            normalize_guards(then_body);
            normalize_guards(else_body);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            normalize_comparison(scrutinee);
            for arm in arms {
                normalize_guards(&mut arm.body);
            }
        }
        _ => {}
    }
}

fn normalize_guards(body: &mut [Stmt]) {
    use StmtKind::*;
    for stmt in body {
        match &mut stmt.kind {
            If {
                cond,
                then_body,
                else_body,
            } => {
                normalize_comparison(cond);
                normalize_guards(then_body);
                normalize_guards(else_body);
            }
            While {
                cond,
                test_prefix,
                body,
                ..
            } => {
                normalize_guards(test_prefix);
                normalize_comparison(cond);
                normalize_guards(body);
            }
            Match { scrutinee, arms }
            | LetMatch {
                scrutinee, arms, ..
            } => {
                normalize_comparison(scrutinee);
                for arm in arms {
                    normalize_guards(&mut arm.body);
                }
            }
            Let { value, .. } | Assign { value, .. } | Return(value) | Expr(value) => {
                normalize_comparison(value)
            }
            _ => {}
        }
    }
}

fn split_pattern_guard(arm: &ast::MatchArm) -> (&[Stmt], &[Stmt]) {
    let guarded = matches!(
        arm.body.first().map(|stmt| &stmt.kind),
        Some(StmtKind::Let { name, .. }) if name == ast::PATTERN_GUARD
    );
    arm.body.split_at(usize::from(guarded))
}

fn lock_slice<'a>(
    body: &'a [Stmt],
    later: bool,
    deps: &mut Sites<'a>,
    traps: &TrapTargets<'a>,
    aliases: &Aliases,
    assertion: Option<&'a Expr>,
) -> Vec<Stmt> {
    use StmtKind::*;
    let is_sink = |sites: &Sites<'a>| match assertion {
        Some(target) => sites.assertions.iter().any(|&e| std::ptr::eq(e, target)),
        None => traps.reached_by(sites, aliases),
    };
    let mut kept = Vec::new();
    for stmt in body.iter().rev() {
        if let (Some(target), Expr(e)) = (assertion, &stmt.kind) {
            if !std::ptr::eq(e, target)
                && matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "assert")
            {
                continue;
            }
        }
        let reaches = later || !kept.is_empty();
        let mut exprs = Sites::default();
        exprs.binding(stmt);
        if let GhostLet { value, .. } = &stmt.kind {
            exprs.expr(value);
        }
        word_cap::items::for_each_stmt_expr(stmt, &mut |e| exprs.expr(e));
        if let Match { arms, .. } = &stmt.kind {
            for arm in arms {
                let (guard, _) = split_pattern_guard(arm);
                exprs.body(guard);
            }
        }
        let drop_return = assertion.is_none()
            && !aliases.trapping_drops.is_empty()
            && matches!(stmt.kind, Return(_));
        let sink = drop_return || is_sink(&exprs);
        if sink && (drop_return || !word_cap::items::child_blocks(stmt).is_empty()) {
            let mut whole = Sites::default();
            whole.body(std::slice::from_ref(stmt));
            aliases.track(deps, &whole);
            deps.body(std::slice::from_ref(stmt));
            kept.push(stmt.clone());
            continue;
        }
        let mutates = reaches && aliases.mutates(&exprs, |name| aliases.affects(name, deps));
        let has_call = exprs.has_local_call || !exprs.calls.is_empty() || !exprs.methods.is_empty();
        let affects_call = assertion.is_some() && has_call && !exprs.names.is_disjoint(&deps.names)
            || traps.passes_mutable(&exprs, |name| aliases.affects(name, deps));
        let affects_later = mutates
            || reaches
                && (exprs.may_exit
                    || assertion.is_some() && traps.reached_by(&exprs, aliases)
                    || affects_call);
        let kind = match &stmt.kind {
            _ if sink => stmt.kind.clone(),
            If {
                cond,
                then_body,
                else_body,
            } => {
                let then_body = lock_slice(then_body, reaches, deps, traps, aliases, assertion);
                let else_body = lock_slice(else_body, reaches, deps, traps, aliases, assertion);
                if then_body.is_empty() && else_body.is_empty() && !affects_later {
                    continue;
                }
                If {
                    cond: cond.clone(),
                    then_body,
                    else_body,
                }
            }
            Match { scrutinee, arms } => {
                let mut retain = affects_later;
                let projected: Vec<_> = arms
                    .iter()
                    .map(|arm| {
                        let (guard, body) = split_pattern_guard(arm);
                        let mut body = lock_slice(body, reaches, deps, traps, aliases, assertion);
                        retain |= !body.is_empty();
                        if let Some(guard) = guard.first() {
                            body.insert(0, guard.clone());
                        }
                        ast::MatchArm {
                            body,
                            ..arm.clone()
                        }
                    })
                    .collect();
                if !retain {
                    continue;
                }
                exprs.exprs(arms.iter().filter_map(|a| a.pattern.as_ref()));
                Match {
                    scrutinee: scrutinee.clone(),
                    arms: projected,
                }
            }
            While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                if assertion.is_none() {
                    let mut nested = Sites::default();
                    nested.body(test_prefix);
                    nested.body(body);
                    if !is_sink(&nested)
                        && !affects_later
                        && !(reaches
                            && (nested.may_exit
                                || aliases.mutates(&nested, |name| aliases.affects(name, deps))
                                || traps
                                    .passes_mutable(&nested, |name| aliases.affects(name, deps))))
                    {
                        continue;
                    }
                } else if !reaches {
                    let mut nested = Sites::default();
                    nested.body(test_prefix);
                    nested.body(body);
                    if !is_sink(&nested) {
                        continue;
                    }
                }
                deps.names.extend(&exprs.names);
                aliases.track(deps, &exprs);
                loop {
                    let before = (deps.names.len(), deps.live.len());
                    let body = lock_slice(body, true, deps, traps, aliases, assertion);
                    let test_prefix =
                        lock_slice(test_prefix, true, deps, traps, aliases, assertion);
                    if before == (deps.names.len(), deps.live.len()) {
                        break While {
                            test_prefix,
                            cond: cond.clone(),
                            invariants: Vec::new(),
                            decreases: None,
                            body,
                        };
                    }
                }
            }
            LetMatch { .. } => {
                let mut nested = Sites::default();
                nested.body(std::slice::from_ref(stmt));
                if !reaches && !is_sink(&nested) {
                    continue;
                }
                aliases.track(deps, &nested);
                deps.body(std::slice::from_ref(stmt));
                stmt.kind.clone()
            }
            Return(_) if reaches && !mutates => Return(ast::Expr {
                kind: ExprKind::Unit,
                span: stmt.span,
            }),
            Break | Continue if reaches => stmt.kind.clone(),
            Let { name, .. } | GhostLet { name, .. }
                if reaches && deps.live.contains(&name.as_ptr()) =>
            {
                stmt.kind.clone()
            }
            PlaceAssign { .. } if reaches && (assertion.is_some() || mutates) => stmt.kind.clone(),
            _ if affects_later => stmt.kind.clone(),
            _ => continue,
        };
        if sink || !matches!(kind, Return(_)) {
            let discarded = match &stmt.kind {
                Return(e) | Expr(e) => Some(e),
                Let { name, value, .. } | Assign { name, value }
                    if !deps.names.contains(name.as_str()) =>
                {
                    Some(value)
                }
                _ => None,
            };
            if let Some(value) = discarded.filter(|_| {
                sink && assertion.is_none()
                    && !affects_later
                    && !traps.passes_drop(&exprs, aliases)
                    && !exprs.may_exit
                    && exprs.captured_writes.is_empty()
            }) {
                let mut calls = Vec::new();
                if traps.direct_sinks(value, &mut calls) && !calls.is_empty() {
                    if reaches && matches!(stmt.kind, Return(_)) {
                        kept.push(Stmt {
                            kind: Return(ast::Expr {
                                kind: ExprKind::Unit,
                                span: stmt.span,
                            }),
                            span: stmt.span,
                        });
                    }
                    for call in calls.into_iter().rev() {
                        let mut inputs = Sites::default();
                        inputs.expr(call);
                        aliases.track(deps, &inputs);
                        match &call.kind {
                            ExprKind::Call { callee, args, .. } => {
                                deps.names.insert(callee);
                                deps.exprs(args);
                            }
                            ExprKind::MethodCall { receiver, args, .. } => {
                                deps.expr(receiver);
                                deps.exprs(args);
                            }
                            _ => unreachable!(),
                        }
                        kept.push(Stmt {
                            kind: Expr(call.clone()),
                            span: stmt.span,
                        });
                    }
                    continue;
                }
            }
            aliases.track(deps, &exprs);
            deps.owned.extend(exprs.owned);
            deps.literals.extend(exprs.literals);
            deps.calls.extend(exprs.calls);
            deps.methods.extend(exprs.methods);
            deps.calls.extend(exprs.values);
            deps.names.extend(exprs.names);
        }
        kept.push(Stmt {
            kind,
            span: stmt.span,
        });
    }
    kept.reverse();
    kept
}

fn equivalent_integer_guard(
    baseline: &Baseline,
    integers: &BTreeMap<String, ast::Type>,
    old: &Expr,
    new: &Expr,
) -> bool {
    use ast::BinOp::*;
    fn comparison(expr: &Expr) -> Option<(Expr, BTreeSet<&str>)> {
        let (inner, negated) = match &expr.kind {
            ExprKind::UnOp(ast::UnOp::Not, value) => (&**value, true),
            _ => (expr, false),
        };
        let ExprKind::BinOp(op, a, b) = &inner.kind else {
            return None;
        };
        let complement = match op {
            Lt => Ge,
            Le => Gt,
            Gt => Le,
            Ge => Lt,
            Eq => Ne,
            Ne => Eq,
            _ => return None,
        };
        let mut names = BTreeSet::new();
        for operand in [a, b] {
            if let ExprKind::Var(name) = &operand.kind {
                names.insert(name.as_str());
            } else {
                operand.pattern_integer()?;
            }
        }
        let op = if negated { complement } else { *op };
        Some((
            Expr {
                kind: ExprKind::BinOp(op, a.clone(), b.clone()),
                span: expr.span,
            },
            names,
        ))
    }
    let (Some((left, names)), Some((right, next))) = (comparison(old), comparison(new)) else {
        return false;
    };
    if names != next || !names.iter().all(|name| integers.contains_key(*name)) {
        return false;
    }
    if left.to_source() == right.to_source() {
        return true;
    }
    let params: Vec<_> = names
        .into_iter()
        .map(|name| ast::Param {
            name: name.to_owned(),
            ty: integers[name].clone(),
            refinement: None,
            ownership: ast::Ownership::Copy,
            span: old.span,
        })
        .collect();
    !params.is_empty()
        && [(&left, &right), (&right, &left)]
            .into_iter()
            .all(|(assumption, goal)| {
                verify_implication(
                    baseline,
                    params.clone(),
                    ast::Type::Unit,
                    Vec::new(),
                    vec![assumption.clone()],
                    goal,
                )
            })
}

#[derive(Clone)]
struct TrapScope<'a> {
    baseline: &'a Baseline<'a>,
    integers: BTreeMap<String, ast::Type>,
}

impl TrapScope<'_> {
    fn bind(&mut self, name: &str) {
        self.integers.remove(name);
    }

    fn align_trap_guards(&mut self, old: &[Stmt], new: &mut [Stmt]) {
        use StmtKind::*;
        for (a, b) in old.iter().zip(new) {
            self.align_trap_stmt(&a.kind, &mut b.kind);
            if let (
                Let {
                    name, ty, value, ..
                },
                Let {
                    name: next,
                    ty: next_ty,
                    ..
                },
            ) = (&a.kind, &b.kind)
            {
                if name == next && ty == next_ty {
                    let inferred = match (&ty, &value.kind) {
                        (ast::Type::Infer, ExprKind::Var(source)) => {
                            self.integers.get(source).cloned()
                        }
                        _ if ty.is_integer() => Some(ty.clone()),
                        _ => None,
                    };
                    if let Some(ty) = inferred {
                        self.integers.insert(name.clone(), ty);
                        continue;
                    }
                }
            }
            for kind in [&a.kind, &b.kind] {
                if let Let { name, .. }
                | LetMatch { name, .. }
                | GhostLet {
                    name,
                    update: false,
                    ..
                } = kind
                {
                    self.bind(name);
                }
            }
        }
    }

    fn guard(&self, left: &Expr, right: &mut Expr) {
        if left.to_source() != right.to_source()
            && equivalent_integer_guard(self.baseline, &self.integers, left, right)
        {
            right.clone_from(left);
        } else {
            self.align_trap_expr(left, right);
        }
    }

    fn arms(&self, old: &[ast::MatchArm], new: &mut [ast::MatchArm]) {
        for (a, b) in old.iter().zip(new) {
            let mut scope = self.clone();
            for arm in [a, &*b] {
                if let Some(name) = &arm.binding {
                    scope.bind(name);
                }
                if let Some(pattern) = &arm.pattern {
                    for (name, _) in pattern.pattern_bindings() {
                        scope.bind(name);
                    }
                }
            }
            scope.align_trap_guards(&a.body, &mut b.body);
        }
    }

    fn align_trap_stmt(&self, old: &StmtKind, new: &mut StmtKind) {
        use StmtKind::*;
        match (old, new) {
            (
                Let { name, value, .. },
                Let {
                    name: next,
                    value: right,
                    ..
                },
            ) if name == ast::PATTERN_GUARD && next == name => self.guard(value, right),
            (
                If {
                    cond,
                    then_body,
                    else_body,
                },
                If {
                    cond: next,
                    then_body: yes,
                    else_body: no,
                },
            ) => {
                self.guard(cond, next);
                self.clone().align_trap_guards(then_body, yes);
                self.clone().align_trap_guards(else_body, no);
            }
            (
                While {
                    test_prefix,
                    cond,
                    body,
                    ..
                },
                While {
                    test_prefix: prefix,
                    cond: next,
                    body: inner,
                    ..
                },
            ) => {
                let mut scope = self.clone();
                scope.align_trap_guards(test_prefix, prefix);
                scope.guard(cond, next);
                scope.align_trap_guards(body, inner);
            }
            (
                Match { scrutinee, arms }
                | LetMatch {
                    scrutinee, arms, ..
                },
                Match {
                    scrutinee: value,
                    arms: next,
                }
                | LetMatch {
                    scrutinee: value,
                    arms: next,
                    ..
                },
            ) => {
                self.align_trap_expr(scrutinee, value);
                self.arms(arms, next);
            }
            (
                Let { value: a, .. }
                | Assign { value: a, .. }
                | FieldAssign { value: a, .. }
                | Return(a)
                | Expr(a),
                Let { value: b, .. }
                | Assign { value: b, .. }
                | FieldAssign { value: b, .. }
                | Return(b)
                | Expr(b),
            ) => self.align_trap_expr(a, b),
            (
                IndexAssign {
                    index: a, value: x, ..
                }
                | PlaceAssign {
                    target: a,
                    value: x,
                },
                IndexAssign {
                    index: b, value: y, ..
                }
                | PlaceAssign {
                    target: b,
                    value: y,
                },
            ) => {
                self.align_trap_expr(a, b);
                self.align_trap_expr(x, y);
            }
            _ => {}
        }
    }

    fn align_trap_expr(&self, old: &Expr, new: &mut Expr) {
        use ExprKind::*;
        match (&old.kind, &mut new.kind) {
            (
                IfExpr {
                    cond,
                    then_body,
                    else_body,
                },
                IfExpr {
                    cond: next,
                    then_body: yes,
                    else_body: no,
                },
            ) => {
                self.guard(cond, next);
                self.clone().align_trap_guards(then_body, yes);
                self.clone().align_trap_guards(else_body, no);
            }
            (
                MatchExpr { scrutinee, arms },
                MatchExpr {
                    scrutinee: value,
                    arms: next,
                },
            ) => {
                self.align_trap_expr(scrutinee, value);
                self.arms(arms, next);
            }
            (Closure(a), Closure(b)) => {
                let mut scope = self.clone();
                for p in a.params.iter().chain(&b.params) {
                    scope.bind(&p.name);
                }
                match (&a.body, &mut b.body) {
                    (ast::ClosureBody::Expr(x), ast::ClosureBody::Expr(y)) => {
                        scope.align_trap_expr(x, y)
                    }
                    (ast::ClosureBody::Block(x), ast::ClosureBody::Block(y)) => {
                        scope.align_trap_guards(x, y)
                    }
                    _ => {}
                }
            }
            (BinOp(_, a, x), BinOp(_, b, y)) | (Index(a, x), Index(b, y)) => {
                self.align_trap_expr(a, b);
                self.align_trap_expr(x, y);
            }
            (UnOp(_, a), UnOp(_, b))
            | (Cast(a, _), Cast(b, _))
            | (Try(a), Try(b))
            | (FieldAccess(a, _), FieldAccess(b, _))
            | (ArrayRepeat(a, _), ArrayRepeat(b, _))
            | (ArrayRepeatConst(a, _), ArrayRepeatConst(b, _))
            | (
                EnumVariant {
                    payload: Some(a), ..
                },
                EnumVariant {
                    payload: Some(b), ..
                },
            ) => self.align_trap_expr(a, b),
            (Call { args: a, .. }, Call { args: b, .. }) | (ArrayLit(a), ArrayLit(b)) => {
                for (x, y) in a.iter().zip(b) {
                    self.align_trap_expr(x, y);
                }
            }
            (
                MethodCall {
                    receiver: a,
                    args: x,
                    ..
                },
                MethodCall {
                    receiver: b,
                    args: y,
                    ..
                },
            ) => {
                self.align_trap_expr(a, b);
                for (x, y) in x.iter().zip(y) {
                    self.align_trap_expr(x, y);
                }
            }
            (StructLit { fields: a, .. }, StructLit { fields: b, .. }) => {
                for ((_, x), (_, y)) in a.iter().zip(b) {
                    self.align_trap_expr(x, y);
                }
            }
            _ => {}
        }
    }
}

impl BodyLock<'_> {
    fn check(
        &self,
        guard: &mut Guard,
        baseline: &Baseline,
        (name, span): (&str, Span),
        body: &[Stmt],
        sites: &Sites,
        traps: &TrapTargets,
    ) {
        if let Some(previous) = &self.trap {
            let mut current = traps.projection(body, sites, &mut Sites::default());
            TrapScope {
                baseline,
                integers: self
                    .params
                    .iter()
                    .filter(|p| p.ty.is_integer())
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect(),
            }
            .align_trap_guards(&previous.body, &mut current.body);
            if previous.implicit != current.implicit
                || block_source(&previous.body, span) != block_source(&current.body, span)
            {
                guard.reject(name, span, "changed reachability of `rt.trap`".into());
            }
        }
        if !self.assertions.is_empty() {
            let current = traps.assertion_projections(body, span, sites, &mut Sites::default());
            if self
                .assertions
                .iter()
                .any(|(key, count)| current.get(key) < Some(count))
            {
                guard.reject(
                    name,
                    span,
                    "removed or changed a locked assertion or its reachability".into(),
                );
            }
        }
    }
}

fn check_bindings(
    guard: &mut Guard,
    baseline: &Baseline,
    new: &ast::Program,
    old_sites: &BTreeMap<String, Sites>,
    sites: &BTreeMap<String, Sites>,
    traps: &TrapTargets,
    req: Option<&Request>,
) {
    let old = baseline.program;
    let mut before = Scope::new(old);
    let mut after = Scope::new(new);
    if let Some(req) =
        req.filter(|_| before.wildcard != after.wildcard || before.explicit != after.explicit)
    {
        let imports: String = before
            .wildcard
            .union(&after.wildcard)
            .map(|name| format!("use {name}::*;\n"))
            .collect();
        if let Ok(Some(loaded)) =
            crate::load::single_input(req.file, req.target, req.std_dir, Some(&imports))
        {
            before.resolve(&loaded.ws);
            after.resolve(&loaded.ws);
        }
    }
    for (key, refs) in old_sites {
        let Some(span) = refs.declaration_span else {
            continue;
        };
        for &name in &refs.names {
            if before.rebound(&after, name) {
                let span = sites
                    .get(key)
                    .and_then(|s| s.declaration_span)
                    .unwrap_or(span);
                guard.reject(key, span, format!("rebound contract symbol `{name}`"));
            }
        }
    }
    let functions: BTreeMap<_, _> = new.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    for f in &old.functions {
        let Some(next) = functions.get(f.name.as_str()) else {
            continue;
        };
        let mut refs = Sites::default();
        let lock = baseline.locks.get(&TrapNode::Function(&f.name));
        if let Some(lock) = lock {
            refs.names.extend(&lock.names);
            lock.check(
                guard,
                baseline,
                (&f.name, next.span),
                &next.body,
                &sites[&next.name],
                traps,
            );
        }
        if lock.is_none_or(|l| l.trap.is_none())
            && traps.function(&f.name)
            && !traps.direct.contains(f.name.as_str())
        {
            guard.reject(
                &f.name,
                next.span,
                "introduced reachability of `rt.trap`".into(),
            );
        }
        refs.names
            .retain(|name| !f.params.iter().any(|p| p.name == *name));
        refs.function(
            f,
            f.is_proof()
                || baseline.helpers.contains_key(f.name.as_str())
                || baseline.test_bodies.contains(f.name.as_str()),
        );
        refs.definitions(old);
        for name in refs.names {
            if before.rebound(&after, name) {
                guard.reject(
                    &f.name,
                    next.span,
                    format!("rebound contract symbol `{name}`"),
                );
            }
        }
    }
    let mut drops: BTreeMap<_, _> = new
        .drops
        .iter()
        .map(|d| (d.type_name.as_str(), d))
        .collect();
    for d in &old.drops {
        let key = format!("drop {}", d.type_name);
        let Some(next) = drops.remove(d.type_name.as_str()) else {
            guard.reject(&key, d.span, "missing baseline drop".into());
            continue;
        };
        guard.effects(&key, next.span, &next.effects, |effect| {
            d.effects.contains(effect)
        });
        let lock = &baseline.locks[&TrapNode::Drop(&d.type_name)];
        lock.check(
            guard,
            baseline,
            (&key, next.span),
            &next.body,
            &sites[&key],
            traps,
        );
        let test = baseline.test_bodies.contains(&key);
        let locked = test
            || baseline
                .workspace_helpers
                .is_some_and(|names| names.contains(&key));
        if locked && drop_changed(d, next) {
            let reason = if test {
                "changed locked test drop body"
            } else {
                "changed locked drop body referenced by a contract or rt.trap() guard"
            };
            guard.reject(&key, next.span, reason.into());
        }
        for &name in lock
            .names
            .iter()
            .chain(old_sites[&key].names.iter().filter(|_| locked))
        {
            if name != d.self_name && before.rebound(&after, name) {
                guard.reject(&key, next.span, format!("rebound contract symbol `{name}`"));
            }
        }
    }
    for d in drops.values() {
        let key = format!("drop {}", d.type_name);
        if !d.effects.is_empty() {
            guard.reject(&key, d.span, "introduced effect in drop".into());
        }
        if (old.structs.iter().any(|s| s.name == d.type_name)
            || old.enums.iter().any(|e| e.name == d.type_name))
            && (traps.reaches_target(&sites[&key])
                || traps.reached.contains(&TrapNode::Drop(&d.type_name)))
        {
            guard.reject(&key, d.span, "introduced reachability of `rt.trap`".into());
        }
    }
}

fn compare(
    old: &ast::Program,
    new: &ast::Program,
    file: &str,
    options: LockOptions,
    req: Option<&Request>,
) -> Vec<Diagnostic> {
    compare_single(old, new, file, options, req).diagnostics
}

pub(crate) fn compare_single(
    old: &ast::Program,
    new: &ast::Program,
    file: &str,
    options: LockOptions,
    req: Option<&Request>,
) -> Comparison {
    let loaded = std::cell::OnceCell::new();
    compare_in(
        old,
        new,
        file,
        options,
        req,
        WorkspaceLocks::default(),
        &|function, receiver, path| {
            let (ident, program) = loaded
                .get_or_init(|| {
                    let req = req?;
                    if let Ok(Some(mut loaded)) =
                        crate::load::single_file(req.file, req.target, req.std_dir)
                    {
                        let root = loaded.ws.crates.remove("root")?;
                        Some((root.ident, root.verify_program))
                    } else {
                        Some((
                            String::new(),
                            crate::load_program_with_imports(req.file).ok()?.0,
                        ))
                    }
                })
                .as_ref()?;
            field_type(program, ident, function, receiver, path)
        },
    )
}

pub(crate) fn compare_workspace(
    old: &ast::Program,
    new: &ast::Program,
    file: &str,
    options: LockOptions,
    unit: Option<&word_pkg::resolve::ResolvedCrate>,
    workspace: WorkspaceLocks,
) -> Comparison {
    compare_in(
        old,
        new,
        file,
        options,
        None,
        workspace,
        &|function, receiver, path| {
            let unit = unit?;
            field_type(&unit.verify_program, &unit.ident, function, receiver, path)
        },
    )
}

fn compare_in(
    old: &ast::Program,
    new: &ast::Program,
    file: &str,
    options: LockOptions,
    req: Option<&Request>,
    workspace: WorkspaceLocks,
    resolve_field: &FieldResolver,
) -> Comparison {
    let old_sites = sites(old);
    let next_sites = sites(new);
    let traps = TrapTargets::new(new, &next_sites, workspace.helpers);
    let baseline = Baseline::new(old, &old_sites, options, workspace, resolve_field);
    let mut guard = Guard {
        file,
        options,
        result: Comparison::default(),
    };
    let old_imports: BTreeSet<_> = old.imports.iter().collect();
    let new_imports: BTreeSet<_> = new.imports.iter().collect();
    for path in old_imports.difference(&new_imports) {
        guard.reject(
            &format!("import {path}"),
            Span::new(1, 1),
            format!("missing baseline import `{path}`"),
        );
    }
    for path in new_imports.difference(&old_imports) {
        guard.reject(
            &format!("import {path}"),
            Span::new(1, 1),
            format!("introduced import `{path}`"),
        );
    }
    check_bindings(
        &mut guard,
        &baseline,
        new,
        &old_sites,
        &next_sites,
        &traps,
        req,
    );
    guard.declarations(
        "const",
        &old.consts,
        &new.consts,
        |c| (&c.name, c.span),
        |g, a, b| {
            if a.is_pub != b.is_pub || a.ty != b.ty || a.value.to_source() != b.value.to_source() {
                g.reject(&b.name, b.span, "changed constant definition".into());
            }
        },
    );
    guard.declarations(
        "type alias",
        &old.type_aliases,
        &new.type_aliases,
        |t| (&t.name, t.span),
        |g, a, b| {
            if a.is_pub != b.is_pub
                || a.base != b.base
                || source(&a.refinement) != source(&b.refinement)
            {
                g.reject(&b.name, b.span, "changed type alias".into());
            }
        },
    );
    guard.declarations(
        "struct",
        &old.structs,
        &new.structs,
        |s| (&s.name, s.span),
        |g, a, b| g.structure(&baseline, a, b),
    );
    guard.declarations(
        "enum",
        &old.enums,
        &new.enums,
        |e| (&e.name, e.span),
        |g, a, b| {
            if a.is_pub != b.is_pub || a.type_params != b.type_params || a.variants != b.variants {
                g.reject(&b.name, b.span, "changed enum definition".into());
            }
        },
    );
    guard.declarations(
        "resource",
        &old.resources,
        &new.resources,
        |r| (&r.name, r.span),
        |g, a, b| {
            if a.is_pub != b.is_pub || a.states != b.states {
                g.reject(&b.name, b.span, "changed resource definition".into());
            }
        },
    );
    guard.declarations(
        "iface",
        &old.ifaces,
        &new.ifaces,
        |i| (&i.name, i.span),
        |g, a, b| {
            if a.is_pub != b.is_pub
                || a.type_params != b.type_params
                || a.methods.len() != b.methods.len()
                || !a
                    .methods
                    .iter()
                    .zip(&b.methods)
                    .all(|(x, y)| same_method(x, y))
            {
                g.reject(&b.name, b.span, "changed interface definition".into());
            }
        },
    );
    let mut implementations = BTreeMap::new();
    for imp in &new.iface_impls {
        let key = impl_name(imp);
        if implementations.insert(key.clone(), imp).is_some() {
            guard.reject(&key, imp.span, "duplicate interface implementation".into());
        }
    }
    for imp in &old.iface_impls {
        let key = impl_name(imp);
        let Some(next) = implementations.remove(&key) else {
            guard.reject(&key, imp.span, "missing baseline impl".into());
            continue;
        };
        if imp.iface_args != next.iface_args
            || imp.target_ty != next.target_ty
            || imp.type_params != next.type_params
            || bounds(&imp.type_bounds) != bounds(&next.type_bounds)
            || imp.method_fns != next.method_fns
        {
            guard.reject(&key, next.span, "changed interface implementation".into());
        }
    }
    let externs = guard.declarations(
        "extern function",
        &old.extern_fns,
        &new.extern_fns,
        |f| (&f.name, f.span),
        |g, a, b| {
            if a.is_pub != b.is_pub
                || !same_params(&a.params, &b.params)
                || a.ret_ty != b.ret_ty
                || clause_set(&a.requires) != clause_set(&b.requires)
                || clause_set(&a.ensures) != clause_set(&b.ensures)
                || !same_effects(&a.effects, &b.effects)
            {
                g.reject(&b.name, b.span, "changed extern declaration".into());
            }
        },
    );
    for f in externs.values() {
        guard.reject(&f.name, f.span, "added extern declaration".into());
    }
    let added = guard.declarations(
        "function",
        &old.functions,
        &new.functions,
        |f| (&f.name, f.span),
        |g, a, b| g.function(&baseline, a, b),
    );
    for f in added.values() {
        if f.is_extern_c {
            guard.reject(&f.name, f.span, "added extern function".into());
        } else {
            guard.function_effects(f, &[]);
        }
    }
    for (name, next) in next_sites {
        let previous = old_sites.get(&name);
        for (marker, spans) in next.markers {
            let count = previous
                .and_then(|s| s.markers.get(&marker))
                .map_or(0, Vec::len);
            for span in spans.into_iter().skip(count) {
                guard.reject(&name, span, format!("introduced trust marker `{marker}`"));
            }
        }
        if let Some(previous) = previous {
            guard.loops(&name, &previous.loops, &next.loops);
        }
    }
    guard.result.test_break = guard
        .result
        .diagnostics
        .iter()
        .any(|issue| baseline.test_bodies.contains(&issue.function));
    guard.result
}
