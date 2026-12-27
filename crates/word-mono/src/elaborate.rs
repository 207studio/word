use std::collections::HashMap;

use word_ast::{
    builtin_os_result_enums, Expr, ExprKind, MatchArm, Program, Span, Stmt, StmtKind, TryExpansion,
};

use crate::mono::{Mono, MonoPlan, MonoSeeds, PlanMode};
use std::collections::BTreeSet;

pub fn elaborate_program(program: &Program) -> Result<Program, String> {
    elaborate_program_with(program, word_hir::plan_closures)
}

pub fn elaborate_program_with(
    program: &Program,
    plan: impl FnOnce(&Program) -> Result<word_hir::Elaboration, String>,
) -> Result<Program, String> {
    plan_with(program, &MonoSeeds::default(), PlanMode::Check, plan).map(|p| p.program)
}

pub fn public_instances(program: &Program) -> Result<std::collections::BTreeSet<String>, String> {
    if !program
        .functions
        .iter()
        .any(|f| f.is_pub && f.mono_origin.is_some())
    {
        return Ok(Default::default());
    }
    let seeds = MonoSeeds {
        functions: program
            .functions
            .iter()
            .filter(|f| !f.is_proof() && f.mono_origin.is_none() && f.type_params.is_empty())
            .map(|f| word_hir::canonical_key(&f.crate_name, &f.name))
            .collect(),
        ..Default::default()
    };
    let runtime = plan(program, &seeds, PlanMode::Emit)?;
    Ok(runtime
        .program
        .functions
        .into_iter()
        .filter(|f| f.is_pub && f.mono_origin.is_some() && !f.is_proof())
        .map(|f| word_hir::canonical_key(&f.crate_name, &f.name))
        .collect())
}

pub fn plan(program: &Program, seeds: &MonoSeeds, mode: PlanMode) -> Result<MonoPlan, String> {
    plan_with(program, seeds, mode, word_hir::plan_closures)
}

pub fn plan_with(
    program: &Program,
    seeds: &MonoSeeds,
    mode: PlanMode,
    closures: impl FnOnce(&Program) -> Result<word_hir::Elaboration, String>,
) -> Result<MonoPlan, String> {
    expand_plan(
        program,
        seeds,
        mode,
        |resolved, _| closures(resolved),
        None,
        None,
    )
}

pub fn diagnose_program(
    program: &Program,
    closures: impl FnOnce(&Program, &mut Vec<String>) -> word_hir::Elaboration,
) -> (Option<Program>, Vec<String>, BTreeSet<String>) {
    let mut issues = Vec::new();
    let mut dropped_returns = BTreeSet::new();
    let result = expand_plan(
        program,
        &MonoSeeds::default(),
        PlanMode::Check,
        |resolved, issues| Ok(closures(resolved, issues)),
        Some(&mut issues),
        Some(&mut dropped_returns),
    );
    let program = match result {
        Ok(plan) => Some(plan.program),
        Err(issue) => {
            issues.push(issue);
            None
        }
    };
    (program, issues, dropped_returns)
}

fn expand_plan(
    program: &Program,
    seeds: &MonoSeeds,
    mode: PlanMode,
    closures: impl FnOnce(&Program, &mut Vec<String>) -> Result<word_hir::Elaboration, String>,
    mut issues: Option<&mut Vec<String>>,
    dropped_returns: Option<&mut BTreeSet<String>>,
) -> Result<MonoPlan, String> {
    let mut resolved = program.clone();
    word_surface::resolve_names_and_defaults(&mut resolved)?;
    let rewrite = resolved.has_generics();
    if !rewrite && mode == PlanMode::Check {
        return Ok(MonoPlan {
            program: expand_identity(resolved)?,
            reason: Default::default(),
        });
    }
    let plans = if rewrite {
        closures(&resolved, issues.as_deref_mut().unwrap_or(&mut Vec::new()))?
    } else {
        Default::default()
    };
    plans.bind_closure_paths(&mut resolved)?;
    let builtins = builtin_os_result_enums();
    let mut mono = Mono::new(&resolved, &builtins, plans);
    mono.issues = issues;
    mono.dropped_returns = dropped_returns;
    let (mut result, origins) = mono.run(seeds, mode, rewrite)?;
    if word_surface::program_has_control_exprs(&result.program) {
        let expansions = expansions(&resolved, &result.program, &origins)?;
        expand(&mut result.program, expansions)?;
    }
    crate::receivers::bind(&mut result.program);
    Ok(result)
}

pub fn elaborate_templates(program: &Program) -> Result<Program, String> {
    let mut resolved = program.clone();
    word_surface::resolve_names_and_defaults(&mut resolved)?;
    expand_identity(resolved)
}

fn expand_identity(mut program: Program) -> Result<Program, String> {
    if word_surface::program_has_control_exprs(&program) {
        let origins: Vec<_> = (0..program.enums.len()).collect();
        let expansions = expansions(&program, &program, &origins)?;
        expand(&mut program, expansions)?;
    }
    crate::receivers::bind(&mut program);
    Ok(program)
}

fn expand(program: &mut Program, plans: Vec<HashMap<Span, TryExpansion>>) -> Result<(), String> {
    word_surface::desugar_with_try(program, &plans)?;
    for (f, mut sites) in program.functions.iter().zip(plans) {
        if sites.is_empty() {
            continue;
        }
        let mut pending: Vec<_> = f.body.iter().collect();
        while let Some(stmt) = pending.pop() {
            match &stmt.kind {
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    pending.extend(then_body);
                    pending.extend(else_body);
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => {
                    pending.extend(test_prefix);
                    pending.extend(body);
                }
                StmtKind::LetMatch { arms, .. } | StmtKind::Match { arms, .. } => {
                    pending.extend(arms.iter().flat_map(|a| &a.body));
                    if !arms.first().is_some_and(|arm| {
                        arm.binding
                            .as_deref()
                            .is_some_and(|n| n.starts_with("__try_ok_"))
                            && arm.pattern.as_ref().is_some_and(|p| p.span == stmt.span)
                    }) {
                        continue;
                    }
                    if !sites
                        .remove(&stmt.span)
                        .is_some_and(|plan| matches_plan(stmt, arms, &plan))
                    {
                        return Err(expansion_error(stmt.span));
                    }
                }
                _ => {}
            }
        }
        if let Some(origin) = sites.keys().min_by_key(|s| (s.file_id, s.line, s.col)) {
            return Err(expansion_error(*origin));
        }
    }
    Ok(())
}

fn expansion_error(span: Span) -> String {
    format!(
        "line {}:{}: E_TYPE_MISMATCH: expansion disagrees with typed `?` plan [file_id={}]",
        span.line, span.col, span.file_id
    )
}

fn matches_plan(stmt: &Stmt, arms: &[MatchArm], plan: &TryExpansion) -> bool {
    if let StmtKind::LetMatch { ownership, ty, .. } = &stmt.kind {
        if *ownership != plan.mode || *ty != plan.payload_ty {
            return false;
        }
    }
    let [success, residual] = arms else {
        return false;
    };
    let [Stmt {
        kind: StmtKind::Return(ret),
        ..
    }] = residual.body.as_slice()
    else {
        return false;
    };
    let variant = |expr: &Expr, name: &str, tag: &str| {
        expr.span == plan.origin
            && matches!(&expr.kind,
            ExprKind::EnumVariant { enum_name, variant, .. } if enum_name == name && variant == tag)
    };
    success
        .pattern
        .as_ref()
        .is_some_and(|e| variant(e, &plan.source_enum, &plan.success_variant))
        && residual
            .pattern
            .as_ref()
            .is_some_and(|e| variant(e, &plan.source_enum, &plan.residual_variant))
        && residual.binding.is_some() == plan.residual_ty.is_some()
        && variant(ret, &plan.return_enum, &plan.residual_variant)
}

fn expansions(
    original: &Program,
    program: &Program,
    origins: &[usize],
) -> Result<Vec<HashMap<Span, TryExpansion>>, String> {
    let plans = word_hir::plan_tries(original, program, origins).map_err(|e| {
        format!(
            "line {}:{}: E_TYPE_MISMATCH: {} [file_id={}]",
            e.span.line, e.span.col, e.message, e.span.file_id
        )
    })?;
    let defs = &plans.defs;
    let mut expansions = Vec::with_capacity(plans.functions.len());
    for body in plans.functions {
        let mut sites = HashMap::with_capacity(body.len());
        for plan in body {
            let owner = &defs.get(plan.return_owner).crate_name;
            let expansion = TryExpansion {
                source_enum: defs.get(plan.source_enum).name.clone(),
                return_enum: defs.get(plan.return_enum).name.clone(),
                success_variant: plan.success_variant,
                residual_variant: plan.residual_variant,
                payload_ty: plan.payload_ty.to_ast_in(defs, owner),
                residual_ty: plan.residual_ty.map(|ty| ty.to_ast_in(defs, owner)),
                mode: plan.mode,
                origin: plan.origin,
            };
            if let Some(previous) = sites.insert(plan.origin, expansion) {
                if previous != sites[&plan.origin] {
                    return Err(Mono::error(
                        plan.origin,
                        "E_TYPE_MISMATCH",
                        "ambiguous `?` expansion",
                    ));
                }
            }
        }
        expansions.push(sites);
    }
    Ok(expansions)
}
