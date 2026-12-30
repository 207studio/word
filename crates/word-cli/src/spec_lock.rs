use crate::single::Request;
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

pub fn check_baseline(
    baseline_path: &Path,
    candidate_program: &ast::Program,
    req: &Request,
    allow_safe_effects: bool,
) -> Result<Vec<Diagnostic>, String> {
    Ok(compare(
        &read_baseline(baseline_path)?,
        candidate_program,
        req.file,
        allow_safe_effects,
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
        let issues = check_baseline(path, candidate, req, true)?;
        if !issues.is_empty() {
            return Ok(issues);
        }
    }
    if let Some(before) = previous {
        return Ok(compare(
            &parse(before)?,
            candidate,
            req.file,
            true,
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
        false,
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

fn bounds(f: &ast::FnDecl) -> Vec<(String, Vec<ast::Bound>)> {
    let mut bounds = f.type_bounds.clone();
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

fn body_source(f: &ast::FnDecl) -> String {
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

struct Guard<'a> {
    file: &'a str,
    allow_safe_effects: bool,
    diagnostics: Vec<Diagnostic>,
}

impl Guard<'_> {
    fn reject(&mut self, name: &str, span: Span, reason: String) {
        let hint = format!("restore the baseline contract of `{name}`");
        self.diagnostics.push(Diagnostic {
            code: "E_SPEC_WEAKENED",
            cause: DiagCause::Semantic,
            crate_name: String::new(),
            owner_crate: String::new(),
            file: self.file.into(),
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
        });
    }

    fn clauses(&mut self, name: &str, span: Span, kind: &str, required: &[Expr], actual: &[Expr]) {
        let mut remaining: Vec<_> = flatten_conjuncts(actual)
            .into_iter()
            .map(Expr::to_source)
            .collect();
        for clause in flatten_conjuncts(required).into_iter().map(Expr::to_source) {
            if let Some(i) = remaining.iter().position(|e| e == &clause) {
                remaining.swap_remove(i);
            } else {
                let change = if kind == "req" { "added" } else { "removed" };
                self.reject(name, span, format!("{change} `{kind} {clause}`"));
            }
        }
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
        let actual: BTreeSet<_> = flatten_conjuncts(&b.invariants)
            .into_iter()
            .map(Expr::to_source)
            .collect();
        for goal in flatten_conjuncts(&a.invariants) {
            let text = goal.to_source();
            if !actual.contains(&text) && !implies_invariant(program, b, goal) {
                self.reject(&b.name, b.span, format!("removed struct `inv {text}`"));
            }
        }
    }

    fn effects(&mut self, f: &ast::FnDecl, ceiling: &[String]) {
        for effect in &f.effects {
            if !(ceiling.contains(effect)
                || self.allow_safe_effects && super::plan::safe_effect(effect))
            {
                self.reject(&f.name, f.span, format!("added effect `{effect}`"));
            }
        }
    }

    fn function(&mut self, old_prog: &Baseline, old: &ast::FnDecl, new: &ast::FnDecl) {
        let name = &new.name;
        if !same_params(&old.params, &new.params)
            || old.type_params != new.type_params
            || bounds(old) != bounds(new)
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
        let locked = old.is_proof() || old_prog.helpers.contains_key(name.as_str());
        if locked || old.is_extern_c {
            if clause_set(&old.requires) != clause_set(&new.requires)
                || clause_set(&old.ensures) != clause_set(&new.ensures)
                || source(&old.decreases) != source(&new.decreases)
                || !same_effects(&old.effects, &new.effects)
            {
                self.reject(name, new.span, "changed locked function contract".into());
            }
            if locked && body_source(old) != body_source(new) {
                self.reject(name, new.span, "changed locked function body".into());
            }
            return;
        }
        self.effects(new, &old.effects);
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

fn rewrite_contract(
    expr: &Expr,
    ret_var: Option<&str>,
    exits: &BTreeMap<&str, String>,
) -> Option<Expr> {
    let rewrite = |e: &Expr| rewrite_contract(e, ret_var, exits);
    use ExprKind::*;
    let kind = match &expr.kind {
        Int(n) => Int(*n),
        SpecInt(lit) => SpecInt(*lit),
        Bool(b) => Bool(*b),
        Str(s) => Str(s.clone()),
        Float(f) => Float(*f),
        Unit => Unit,
        Var(name) => {
            if name == "ret" {
                Var(ret_var?.to_owned())
            } else {
                Var(exits.get(name.as_str()).unwrap_or(name).clone())
            }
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
                return rewrite_contract(entry, None, &BTreeMap::new());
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
    if !old_fn.type_params.is_empty()
        || (include_ret && old_fn.ret_ownership != ast::Ownership::Copy)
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
    let Some(goal) = rewrite_contract(goal, include_ret.then_some("ret"), &exits) else {
        return false;
    };
    let ret_var = "$spec_lock_ret";
    let (ret_ty, body) = if include_ret {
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
    if let Some(ensures) = new_ensures {
        for clause in ensures {
            let Some(expr) = rewrite_contract(clause, include_ret.then_some(ret_var), &exits)
            else {
                return false;
            };
            requires.push(expr);
        }
    }
    verify_implication(old_prog, params, ret_ty, body, requires, &goal)
}

fn implies_invariant(program: &Baseline, item: &ast::StructDecl, goal: &Expr) -> bool {
    if item.invariants.is_empty()
        || !item.type_params.is_empty()
        || rewrite_contract(goal, None, &BTreeMap::new()).is_none()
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
    dependencies.signature(&check_fn);
    let mut functions = dependencies
        .reachable(&baseline.helpers)
        .into_values()
        .cloned()
        .collect::<Vec<_>>();
    functions.push(check_fn);
    let synth = ast::Program {
        consts: old_prog.consts.clone(),
        resources: old_prog.resources.clone(),
        structs: old_prog.structs.clone(),
        enums: old_prog.enums.clone(),
        functions,
        ..ast::Program::default()
    };
    let report = word_verify::Verifier::new(&synth).verify_uncached();
    report.diagnostics.is_empty()
}

struct Baseline<'a> {
    program: &'a ast::Program,
    helpers: BTreeMap<&'a str, &'a ast::FnDecl>,
    traps: BTreeMap<&'a str, (String, BTreeSet<&'a str>)>,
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
        if name.contains([':', '.']) || self.local.contains(name) {
            return false;
        }
        next.local.contains(name)
            || self.origins(name) != next.origins(name)
            || self.files != next.files
    }
}

impl<'a> Baseline<'a> {
    fn new(
        program: &'a ast::Program,
        sites: &BTreeMap<String, Sites<'a>>,
        next: &BTreeMap<String, Sites>,
    ) -> Self {
        let mut roots = Sites::default();
        let mut functions = BTreeMap::new();
        let mut traps = BTreeMap::new();
        for f in &program.functions {
            functions.insert(f.name.as_str(), f);
            roots.signature(f);
            if f.is_proof() {
                roots.body(&f.body);
            }
            let prior = sites[&f.name].markers.get("rt.trap").map_or(0, Vec::len);
            let retained = next
                .get(&f.name)
                .and_then(|s| s.markers.get("rt.trap"))
                .map_or(0, Vec::len);
            if retained > 0 && retained <= prior {
                let mut deps = Sites::default();
                let slice = trap_slice(&f.body, false, &mut deps);
                roots.calls.extend(deps.calls);
                roots.methods.extend(deps.methods);
                traps.insert(f.name.as_str(), (block_source(&slice, f.span), deps.names));
            }
        }
        for f in &program.extern_fns {
            roots.params(&f.params);
            roots.exprs(f.requires.iter().chain(&f.ensures));
        }
        for m in program.ifaces.iter().flat_map(|i| &i.methods) {
            roots.params(&m.params);
            roots.exprs(
                m.requires
                    .iter()
                    .chain(&m.ensures)
                    .chain(&m.ret_refinement)
                    .chain(&m.decreases),
            );
        }
        for item in &program.structs {
            roots.exprs(item.field_ranges.iter().flatten().chain(&item.invariants));
            roots.exprs(item.models.iter().map(|m| &m.expr));
        }
        roots.exprs(
            program
                .type_aliases
                .iter()
                .filter_map(|t| t.refinement.as_ref()),
        );
        for s in sites.values() {
            roots.exprs(s.local_contracts.iter().copied());
        }
        Self {
            program,
            helpers: roots.reachable(&functions),
            traps,
        }
    }
}

#[derive(Default)]
struct Sites<'a> {
    markers: BTreeMap<String, Vec<Span>>,
    loops: Vec<(Span, &'a [Expr], bool)>,
    local_contracts: Vec<&'a Expr>,
    calls: Vec<&'a str>,
    methods: Vec<&'a str>,
    names: BTreeSet<&'a str>,
    locals: Vec<&'a str>,
    may_exit: bool,
}

impl<'a> Sites<'a> {
    fn ty(&mut self, ty: &'a ast::Type) {
        use ast::Type::*;
        match ty {
            Struct(name) | Enum(name) | Resource { name, .. } => {
                self.names.insert(name);
            }
            Generic { name, args } => {
                self.names.insert(name);
                self.types(args);
            }
            Array(inner, _) | Slice(inner) => self.ty(inner),
            NamedArray(inner, name) => {
                self.names.insert(name);
                self.ty(inner);
            }
            _ => {}
        }
    }

    fn types(&mut self, types: &'a [ast::Type]) {
        for ty in types {
            self.ty(ty);
        }
    }

    fn definitions(&mut self, program: &'a ast::Program) {
        let mut visited = BTreeSet::new();
        while let Some(name) = self.names.pop_first() {
            if !visited.insert(name) {
                continue;
            }
            if let Some(c) = program.consts.iter().find(|c| c.name == name) {
                self.ty(&c.ty);
                self.expr(&c.value);
            }
            if let Some(item) = program.structs.iter().find(|s| s.name == name) {
                for (_, ty) in &item.fields {
                    self.ty(ty);
                }
                self.locals
                    .extend(item.fields.iter().map(|(field, _)| field.as_str()));
                self.exprs(item.field_ranges.iter().flatten().chain(&item.invariants));
                for model in &item.models {
                    self.ty(&model.ty);
                    self.expr(&model.expr);
                }
                self.locals.clear();
            }
            if let Some(item) = program.enums.iter().find(|e| e.name == name) {
                for ty in item.variants.iter().filter_map(|v| v.payload.as_ref()) {
                    self.ty(ty);
                }
            }
        }
        self.names = visited;
    }

    fn params(&mut self, params: &'a [ast::Param]) {
        for param in params {
            self.ty(&param.ty);
        }
        self.exprs(params.iter().filter_map(|p| p.refinement.as_ref()));
    }

    fn signature(&mut self, f: &'a ast::FnDecl) {
        self.ty(&f.ret_ty);
        for (_, bounds) in &f.type_bounds {
            for bound in bounds {
                match bound {
                    ast::Bound::Interface(b) => {
                        self.names.insert(&b.iface);
                        self.types(&b.args);
                    }
                    ast::Bound::Callable(b) => {
                        for param in &b.inputs {
                            self.ty(&param.ty);
                        }
                        self.ty(&b.result.ty);
                    }
                }
            }
        }
        self.params(&f.params);
        self.exprs(
            f.requires
                .iter()
                .chain(&f.ensures)
                .chain(&f.ret_refinement)
                .chain(&f.decreases),
        );
    }

    fn reachable(
        mut self,
        functions: &BTreeMap<&'a str, &'a ast::FnDecl>,
    ) -> BTreeMap<&'a str, &'a ast::FnDecl> {
        let mut found = BTreeMap::new();
        while !self.calls.is_empty() || !self.methods.is_empty() {
            for method in self.methods.drain(..) {
                self.calls.extend(
                    functions
                        .values()
                        .filter(|f| f.method_name.as_deref() == Some(method))
                        .map(|f| f.name.as_str()),
                );
            }
            while let Some(name) = self.calls.pop() {
                if let Some(&f) = functions.get(name) {
                    if found.insert(name, f).is_none() {
                        self.signature(f);
                        self.body(&f.body);
                    }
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

    fn body(&mut self, body: &'a [Stmt]) {
        let scope = self.locals.len();
        for stmt in body {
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
                    self.loops
                        .push((stmt.span, invariants, decreases.is_some()));
                    self.local_contracts
                        .extend(invariants.iter().chain(decreases));
                    self.exprs(invariants.iter().chain(decreases));
                }
                StmtKind::GhostLet { value, .. } => self.expr(value),
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    self.exprs(arms.iter().filter_map(|a| a.pattern.as_ref()));
                }
                _ => {}
            }
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| self.expr(e));
            for (index, block) in word_cap::items::child_blocks(stmt).into_iter().enumerate() {
                let before = self.locals.len();
                if let StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } = &stmt.kind {
                    self.locals.extend(arms[index].binding.as_deref());
                }
                self.body(block);
                self.locals.truncate(before);
            }
            if let StmtKind::Let { name, ty, .. }
            | StmtKind::LetMatch { name, ty, .. }
            | StmtKind::GhostLet { name, ty, .. } = &stmt.kind
            {
                self.ty(ty);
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

    fn expr(&mut self, e: &'a Expr) {
        use ExprKind::*;
        match &e.kind {
            Var(name) if name != "ret" && !self.locals.contains(&name.as_str()) => {
                self.names.insert(name);
            }
            Call {
                callee,
                args,
                type_args,
            } => {
                self.types(type_args);
                if !self.locals.contains(&callee.as_str()) {
                    self.names.insert(callee);
                }
                self.calls.push(callee);
                self.marker(callee, e.span);
                for effect in word_cap::intrinsic_required_effects(callee) {
                    self.marker(effect, e.span);
                }
                self.exprs(args);
            }
            MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                self.types(type_args);
                self.methods.push(method);
                self.expr(receiver);
                self.exprs(args);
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
                self.ty(ty);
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
                self.types(type_args);
                self.exprs(fields.iter().map(|(_, x)| x));
            }
            EnumVariant {
                enum_name,
                payload,
                type_args,
                ..
            } => {
                self.names.insert(enum_name);
                self.types(type_args);
                self.exprs(payload.as_deref());
            }
            Closure(c) => {
                let before = self.locals.len();
                for p in &c.params {
                    self.locals.push(&p.name);
                    if let Some(ty) = &p.ty {
                        self.ty(ty);
                    }
                }
                if let Some(hint) = &c.result_hint {
                    self.ty(&hint.ty);
                }
                match &c.body {
                    ast::ClosureBody::Expr(x) => self.expr(x),
                    ast::ClosureBody::Block(block) => self.body(block),
                }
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
                    self.exprs(&arm.pattern);
                    self.body(&arm.body);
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
        s.effects(&f.effects, f.span);
        if f.is_extern_c {
            s.marker("ffi", f.span);
        }
        for (_, bounds) in &f.type_bounds {
            for bound in bounds.iter().filter_map(ast::Bound::callable) {
                s.effects(&bound.allowed_effects, bound.span);
            }
        }
        s.exprs(f.requires.iter().chain(&f.ensures).chain(&f.decreases));
        s.body(&f.body);
    }
    for d in &program.drops {
        let s = result.entry(format!("drop {}", d.type_name)).or_default();
        s.effects(&d.effects, d.span);
        s.body(&d.body);
    }
    for i in &program.ifaces {
        for m in &i.methods {
            let s = result
                .entry(format!("iface {}.{}", i.name, m.name))
                .or_default();
            s.effects(&m.effects, m.span);
            s.exprs(m.requires.iter().chain(&m.ensures).chain(&m.decreases));
        }
    }
    for item in &program.structs {
        let s = result.entry(format!("struct {}", item.name)).or_default();
        s.exprs(item.defaults.iter().flatten().chain(&item.invariants));
        for m in &item.models {
            result
                .entry(format!("model {}.{}", item.name, m.name))
                .or_default()
                .expr(&m.expr);
        }
    }
    for c in &program.consts {
        result
            .entry(format!("const {}", c.name))
            .or_default()
            .expr(&c.value);
    }
    result
}

fn trap_slice<'a>(body: &'a [Stmt], later: bool, deps: &mut Sites<'a>) -> Vec<Stmt> {
    use StmtKind::*;
    let mut kept = Vec::new();
    for stmt in body.iter().rev() {
        let reaches = later || !kept.is_empty();
        let mut exprs = Sites::default();
        word_cap::items::for_each_stmt_expr(stmt, &mut |e| exprs.expr(e));
        let kind = match &stmt.kind {
            _ if exprs.markers.contains_key("rt.trap") => stmt.kind.clone(),
            If {
                cond,
                then_body,
                else_body,
            } => {
                let then_body = trap_slice(then_body, reaches, deps);
                let else_body = trap_slice(else_body, reaches, deps);
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                If {
                    cond: cond.clone(),
                    then_body,
                    else_body,
                }
            }
            Match { scrutinee, arms } => {
                let projected: Vec<_> = arms
                    .iter()
                    .map(|arm| ast::MatchArm {
                        body: trap_slice(&arm.body, reaches, deps),
                        ..arm.clone()
                    })
                    .collect();
                if projected.iter().all(|a| a.body.is_empty()) {
                    continue;
                }
                deps.exprs(arms.iter().filter_map(|a| a.pattern.as_ref()));
                Match {
                    scrutinee: scrutinee.clone(),
                    arms: projected,
                }
            }
            While { .. } | LetMatch { .. } => {
                let mut nested = Sites::default();
                nested.body(std::slice::from_ref(stmt));
                if !reaches && !nested.markers.contains_key("rt.trap") {
                    continue;
                }
                deps.body(std::slice::from_ref(stmt));
                stmt.kind.clone()
            }
            Return(_) if reaches => Return(ast::Expr {
                kind: ExprKind::Unit,
                span: stmt.span,
            }),
            Break | Continue if reaches => stmt.kind.clone(),
            Let { name, .. }
            | Assign { name, .. }
            | FieldAssign { target: name, .. }
            | IndexAssign { array: name, .. }
                if reaches && deps.names.contains(name.as_str()) =>
            {
                stmt.kind.clone()
            }
            PlaceAssign { .. } if reaches => stmt.kind.clone(),
            _ if reaches
                && (exprs.may_exit
                    || (!exprs.calls.is_empty() || !exprs.methods.is_empty())
                        && !exprs.names.is_disjoint(&deps.names)) =>
            {
                stmt.kind.clone()
            }
            _ => continue,
        };
        if !matches!(kind, Return(_)) {
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| deps.expr(e));
        }
        kept.push(Stmt {
            kind,
            span: stmt.span,
        });
    }
    kept.reverse();
    kept
}

fn check_bindings(
    guard: &mut Guard,
    baseline: &Baseline,
    new: &ast::Program,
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
    let functions: BTreeMap<_, _> = new.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    for f in &old.functions {
        let Some(next) = functions.get(f.name.as_str()) else {
            continue;
        };
        let mut refs = Sites::default();
        if let Some((previous, names)) = baseline.traps.get(f.name.as_str()) {
            refs.names.extend(names);
            let current = trap_slice(&next.body, false, &mut Sites::default());
            if *previous != block_source(&current, next.span) {
                guard.reject(
                    &f.name,
                    next.span,
                    "changed reachability of `rt.trap`".into(),
                );
            }
        }
        refs.locals.extend(f.params.iter().map(|p| p.name.as_str()));
        refs.names.retain(|name| !refs.locals.contains(name));
        refs.signature(f);
        if f.is_proof() || baseline.helpers.contains_key(f.name.as_str()) {
            refs.body(&f.body);
        }
        refs.locals.clear();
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
}

pub(crate) fn compare(
    old: &ast::Program,
    new: &ast::Program,
    file: &str,
    allow_safe_effects: bool,
    req: Option<&Request>,
) -> Vec<Diagnostic> {
    let old_sites = sites(old);
    let next_sites = sites(new);
    let baseline = Baseline::new(old, &old_sites, &next_sites);
    let mut guard = Guard {
        file,
        allow_safe_effects,
        diagnostics: Vec::new(),
    };
    check_bindings(&mut guard, &baseline, new, req);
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
            guard.effects(f, &[]);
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
            for (i, &(span, inv, dec)) in previous.loops.iter().enumerate() {
                let (at, remaining, has_dec) =
                    next.loops.get(i).copied().unwrap_or((span, &[], false));
                guard.clauses(&name, at, "inv", inv, remaining);
                if dec && !has_dec {
                    guard.reject(&name, at, format!("removed `dec` from loop {}", i + 1));
                }
            }
        }
    }
    guard.diagnostics
}
