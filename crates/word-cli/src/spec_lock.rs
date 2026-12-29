use std::collections::BTreeMap;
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

pub(super) fn parse(src: &str) -> Result<ast::Program, String> {
    word_parse::Parser::new(word_parse::lexer::tokenize(src)?).parse_program_syntax()
}

pub fn check_spec_lock(
    baseline_path: &Path,
    candidate_program: &ast::Program,
    candidate_file: &str,
) -> Result<Vec<Diagnostic>, String> {
    let baseline = std::fs::read_to_string(baseline_path)
        .map_err(|e| format!("{}: {e}", baseline_path.display()))?;
    let program = parse(&baseline).map_err(|e| format!("{}: {e}", baseline_path.display()))?;
    Ok(compare(&program, candidate_program, candidate_file))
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
    ))
}

fn callable_types(f: &ast::FnDecl) -> Vec<ast::CallableBound> {
    f.type_bounds
        .iter()
        .flat_map(|(_, bounds)| bounds.iter().filter_map(ast::Bound::callable))
        .map(|bound| ast::CallableBound {
            span: Span::new(1, 1),
            ..bound.clone()
        })
        .collect()
}

struct Guard<'a> {
    file: &'a str,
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

    fn function(&mut self, old_prog: &ast::Program, old: &ast::FnDecl, new: &ast::FnDecl) {
        let name = &new.name;
        let signature = |p: &ast::Param| {
            (
                p.ownership,
                p.ty.clone(),
                p.refinement.as_ref().map(Expr::to_source),
            )
        };
        if !old
            .params
            .iter()
            .map(signature)
            .eq(new.params.iter().map(signature))
            || old.type_params != new.type_params
            || callable_types(old) != callable_types(new)
            || old.ret_ty != new.ret_ty
            || old.ret_ownership != new.ret_ownership
            || old.ret_refinement.as_ref().map(Expr::to_source)
                != new.ret_refinement.as_ref().map(Expr::to_source)
            || old.is_lemma != new.is_lemma
            || old.is_ghost != new.is_ghost
        {
            self.reject(name, new.span, "changed function signature".into());
        }
        let mut actual_ens: Vec<_> = flatten_conjuncts(&new.ensures)
            .into_iter()
            .map(Expr::to_source)
            .collect();
        for goal in flatten_conjuncts(&old.ensures) {
            let text = goal.to_source();
            if let Some(i) = actual_ens.iter().position(|e| e == &text) {
                actual_ens.swap_remove(i);
            } else if !proves_implication(old_prog, old, &old.requires, &new.ensures, goal, true) {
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
            } else if !proves_implication(old_prog, old, &old.requires, &[], goal, false) {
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

fn rewrite_ret(expr: &Expr, ret_var: Option<&str>) -> Option<Expr> {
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
                Var(name.clone())
            }
        }
        BinOp(op, a, b) => BinOp(
            *op,
            Box::new(rewrite_ret(a, ret_var)?),
            Box::new(rewrite_ret(b, ret_var)?),
        ),
        UnOp(op, x) => UnOp(*op, Box::new(rewrite_ret(x, ret_var)?)),
        Cast(x, ty) => Cast(Box::new(rewrite_ret(x, ret_var)?), ty.clone()),
        Index(a, b) => Index(
            Box::new(rewrite_ret(a, ret_var)?),
            Box::new(rewrite_ret(b, ret_var)?),
        ),
        FieldAccess(x, field) => FieldAccess(Box::new(rewrite_ret(x, ret_var)?), field.clone()),
        Call {
            callee,
            args,
            type_args,
        } => {
            if callee == "old" {
                return None;
            }
            let args = args
                .iter()
                .map(|a| rewrite_ret(a, ret_var))
                .collect::<Option<Vec<_>>>()?;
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
            let receiver = Box::new(rewrite_ret(receiver, ret_var)?);
            let args = args
                .iter()
                .map(|a| rewrite_ret(a, ret_var))
                .collect::<Option<Vec<_>>>()?;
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
        } => Quantifier {
            forall: *forall,
            binder: binder.clone(),
            lower: Box::new(rewrite_ret(lower, ret_var)?),
            upper: Box::new(rewrite_ret(upper, ret_var)?),
            inclusive: *inclusive,
            body: Box::new(rewrite_ret(body, ret_var)?),
        },
        ArrayLit(items) => ArrayLit(
            items
                .iter()
                .map(|x| rewrite_ret(x, ret_var))
                .collect::<Option<Vec<_>>>()?,
        ),
        StructLit {
            name,
            fields,
            type_args,
        } => StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| Some((k.clone(), rewrite_ret(v, ret_var)?)))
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
                Some(p) => Some(Box::new(rewrite_ret(p, ret_var)?)),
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
    old_prog: &ast::Program,
    old_fn: &ast::FnDecl,
    base_reqs: &[Expr],
    extra_assumptions: &[Expr],
    goal: &Expr,
    include_ret: bool,
) -> bool {
    if !old_fn.type_params.is_empty()
        || old_fn.ret_ownership != ast::Ownership::Copy
        || (include_ret && old_fn.ret_ty == ast::Type::Unit)
    {
        return false;
    }
    if rewrite_ret(goal, if include_ret { Some("ret") } else { None }).is_none() {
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
    let ret_var = "__spec_lock_ret";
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
    let mut requires = Vec::with_capacity(base_reqs.len() + extra_assumptions.len());
    for req in base_reqs {
        if let Some(r) = rewrite_ret(req, None) {
            requires.push(r);
        }
    }
    for extra in extra_assumptions {
        if let Some(r) = rewrite_ret(extra, include_ret.then_some(ret_var)) {
            requires.push(r);
        }
    }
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
        span,
    };
    let synth = ast::Program {
        consts: old_prog.consts.clone(),
        resources: old_prog.resources.clone(),
        structs: old_prog.structs.clone(),
        enums: old_prog.enums.clone(),
        functions: vec![check_fn],
        ..ast::Program::default()
    };
    let report = word_verify::Verifier::new(&synth).verify_uncached();
    report.diagnostics.is_empty()
}

#[derive(Default)]
struct Sites<'a> {
    markers: BTreeMap<String, Vec<Span>>,
    loops: Vec<(Span, &'a [Expr], bool)>,
}

impl<'a> Sites<'a> {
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
        for stmt in body {
            match &stmt.kind {
                StmtKind::While {
                    invariants,
                    decreases,
                    ..
                } => {
                    self.loops
                        .push((stmt.span, invariants, decreases.is_some()));
                    self.exprs(invariants.iter().chain(decreases));
                }
                StmtKind::GhostLet { value, .. } => self.expr(value),
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    self.exprs(arms.iter().filter_map(|a| a.pattern.as_ref()));
                }
                _ => {}
            }
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| self.expr(e));
            for block in word_cap::items::child_blocks(stmt) {
                self.body(block);
            }
        }
    }

    fn exprs(&mut self, exprs: impl IntoIterator<Item = &'a Expr>) {
        for e in exprs {
            self.expr(e);
        }
    }

    fn expr(&mut self, e: &'a Expr) {
        use ExprKind::*;
        match &e.kind {
            Call { callee, args, .. } => {
                self.marker(callee, e.span);
                for effect in word_cap::intrinsic_required_effects(callee) {
                    self.marker(effect, e.span);
                }
                self.exprs(args);
            }
            MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                self.exprs(args);
            }
            Quantifier {
                lower, upper, body, ..
            } => self.exprs([&**lower, upper, body]),
            BinOp(_, a, b) | Index(a, b) => self.exprs([&**a, b]),
            UnOp(_, x)
            | Cast(x, _)
            | Try(x)
            | FieldAccess(x, _)
            | ArrayRepeat(x, _)
            | ArrayRepeatConst(x, _) => self.expr(x),
            ArrayLit(items) => self.exprs(items),
            StructLit { fields, .. } => self.exprs(fields.iter().map(|(_, x)| x)),
            EnumVariant { payload, .. } => self.exprs(payload.as_deref()),
            Closure(c) => match &c.body {
                ast::ClosureBody::Expr(x) => self.expr(x),
                ast::ClosureBody::Block(block) => self.body(block),
            },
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
    for f in &program.extern_fns {
        let s = result.entry(format!("extern {}", f.name)).or_default();
        s.marker("ffi", f.span);
        s.effects(&f.effects, f.span);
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

fn compare(old: &ast::Program, new: &ast::Program, file: &str) -> Vec<Diagnostic> {
    let mut guard = Guard {
        file,
        diagnostics: Vec::new(),
    };
    let functions: BTreeMap<_, _> = new.functions.iter().map(|f| (&f.name, f)).collect();
    for f in &old.functions {
        if let Some(next) = functions.get(&f.name) {
            guard.function(old, f, next);
        } else {
            guard.reject(&f.name, Span::new(1, 1), "missing baseline function".into());
        }
    }
    let old = sites(old);
    for (name, next) in sites(new) {
        let previous = old.get(&name);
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
