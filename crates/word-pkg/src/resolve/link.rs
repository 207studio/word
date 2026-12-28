use std::collections::BTreeSet;

use word_ast::ast::{Expr, ExprKind, Program, Stmt, StmtKind};

use super::symbols::mangle;
use super::verify::{extend_consts, extend_structs};
use super::ResolvedWorkspace;
use crate::dce::{eliminate_dead_code, DceStats};
use crate::ffi::unify_foreign_symbols;
use crate::{PkgError, PkgErrorCode};

impl ResolvedWorkspace {
    /// Merges `bin_crate` and all of its transitive dependencies into a single linked [`Program`]
    /// ready for `word-codegen`, validating target compatibility across the dependency closure
    /// and ensuring `main` is preserved unmangled exclusively for `bin_crate`.
    pub fn linked_program(&self, bin_crate: &str, target: &str) -> Result<Program, PkgError> {
        let canonical_bin = self
            .graph
            .resolve_crate_name(bin_crate)
            .ok_or_else(|| {
                PkgError::new(
                    PkgErrorCode::UnknownCrate,
                    format!("unknown binary crate '{}'", bin_crate),
                )
                .with_hint(format!(
                    "available crates: {}",
                    self.graph
                        .crates
                        .keys()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(", ")
                ))
            })?
            .to_string();

        let closure = self.graph.transitive_closure(&canonical_bin)?;

        // Validate every crate in the linked transitive closure supports `target`.
        for cname in &closure {
            let spec = &self.graph.crates[cname];
            if !spec.supports_target(target) {
                let supported = spec
                    .targets
                    .as_ref()
                    .map(|t| t.iter().cloned().collect::<Vec<_>>().join(", "))
                    .unwrap_or_else(|| "all".to_string());
                return Err(PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    format!(
                        "cannot link '{}' for target '{}': crate '{}' only supports [{}]",
                        canonical_bin, target, cname, supported
                    ),
                )
                .with_crate(cname)
                .with_file(spec.manifest_path.display().to_string())
                .with_hint(format!(
                    "add \"{}\" to `targets` in {} or build for a supported target",
                    target,
                    spec.manifest_path.display()
                )));
            }
        }

        if target != self.graph.target {
            if let Some(cname) = closure
                .iter()
                .find(|c| !self.graph.crates[*c].target_entries.is_empty())
            {
                return Err(PkgError::new(
                    PkgErrorCode::TargetUnsupported,
                    format!(
                        "workspace was loaded for '{}' but crate '{}' has per-target sources; reload it for '{}'",
                        self.graph.target, cname, target
                    ),
                )
                .with_crate(cname));
            }
        }

        let mut merged = Program::default();
        let mut resolve_stored = false;

        for cname in &closure {
            let rc = &self.crates[cname];
            resolve_stored |= rc.has_stored_functions();
            let mut prog = rc.composition_input().clone();
            let is_target_bin = cname == &canonical_bin;
            let mangled_main = mangle(&rc.ident, "main");

            if is_target_bin {
                // Ensure target bin crate's entry `main` is unmangled.
                let has_unmangled_main = prog.functions.iter().any(|f| f.name == "main");
                if !has_unmangled_main && prog.functions.iter().any(|f| f.name == mangled_main) {
                    rename_fn_in_program(&mut prog, &mangled_main, "main");
                }
            } else {
                // Ensure non-target dependency crates never collide on unmangled `"main"`.
                if prog.functions.iter().any(|f| f.name == "main") {
                    rename_fn_in_program(&mut prog, "main", &mangled_main);
                }
            }

            extend_consts(&mut merged.consts, prog.consts);
            merged.resources.extend(prog.resources);
            extend_structs(&mut merged.structs, prog.structs);
            merged.enums.extend(prog.enums);
            merged.type_aliases.extend(prog.type_aliases);
            merged.ifaces.extend(prog.ifaces);
            merged.iface_impls.extend(prog.iface_impls);
            merged.functions.extend(prog.functions);
            merged.dispatch_tables.extend(prog.dispatch_tables);
            merged.drops.extend(prog.drops);
            merged.extern_fns.extend(prog.extern_fns);
        }

        unify_foreign_symbols(&mut merged, &BTreeSet::new())?;
        if resolve_stored {
            super::format::resolve(&mut merged, &canonical_bin, &self.source_map)?;
        }
        Ok(merged)
    }

    pub fn linked_program_for(
        &self,
        bin_crate: &str,
        target: &str,
        roots: impl FnOnce(&Program) -> BTreeSet<String>,
    ) -> Result<(Program, DceStats), PkgError> {
        let mut program = self.linked_program(bin_crate, target)?;
        let names = roots(&program);
        let roots = names.iter().map(String::as_str).collect::<Vec<_>>();
        let stats = eliminate_dead_code(&mut program, &roots);
        Ok((program, stats))
    }

    /// Convenience helper combining [`Self::linked_program`] and [`eliminate_dead_code`] rooted at `"main"`.
    pub fn linked_program_with_dce(
        &self,
        bin_crate: &str,
        target: &str,
    ) -> Result<(Program, DceStats), PkgError> {
        self.linked_program_for(bin_crate, target, |_| BTreeSet::from(["main".to_owned()]))
    }
}

pub(super) fn rename_fn_in_program(prog: &mut Program, old_name: &str, new_name: &str) {
    for target in prog.dispatch_tables.values_mut().flatten() {
        if target == old_name {
            new_name.clone_into(target);
        }
    }
    for f in &mut prog.functions {
        if f.name == old_name {
            f.name = new_name.to_string();
        }
        if f.params.iter().any(|p| p.name == old_name) {
            continue;
        }
        for p in &mut f.params {
            if let Some(ref mut r) = p.refinement {
                rename_callee_in_expr(r, old_name, new_name);
            }
        }
        if let Some(ref mut r) = f.ret_refinement {
            rename_callee_in_expr(r, old_name, new_name);
        }
        for req in &mut f.requires {
            rename_callee_in_expr(req, old_name, new_name);
        }
        for ens in &mut f.ensures {
            rename_callee_in_expr(ens, old_name, new_name);
        }
        if let Some(ref mut dec) = f.decreases {
            rename_callee_in_expr(dec, old_name, new_name);
        }
        rename_callee_in_stmts(&mut f.body, old_name, new_name);
    }
    for d in &mut prog.drops {
        rename_callee_in_stmts(&mut d.body, old_name, new_name);
    }
}

pub(super) fn rename_callee_in_stmts(stmts: &mut [Stmt], old_name: &str, new_name: &str) {
    for stmt in stmts {
        match &mut stmt.kind {
            StmtKind::Let {
                refinement, value, ..
            } => {
                rename_callee_in_expr(value, old_name, new_name);
                if let Some(ref mut r) = refinement {
                    rename_callee_in_expr(r, old_name, new_name);
                }
            }
            StmtKind::LetMatch {
                refinement,
                scrutinee,
                arms,
                ..
            } => {
                rename_callee_in_expr(scrutinee, old_name, new_name);
                for arm in arms {
                    if let Some(ref mut p) = arm.pattern {
                        rename_callee_in_expr(p, old_name, new_name);
                    }
                    if arm.binding.as_deref() != Some(old_name) {
                        rename_callee_in_stmts(&mut arm.body, old_name, new_name);
                    }
                }
                if let Some(ref mut r) = refinement {
                    rename_callee_in_expr(r, old_name, new_name);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                rename_callee_in_expr(value, old_name, new_name);
            }
            StmtKind::PlaceAssign {
                target: index,
                value,
            }
            | StmtKind::IndexAssign { index, value, .. } => {
                rename_callee_in_expr(index, old_name, new_name);
                rename_callee_in_expr(value, old_name, new_name);
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                rename_callee_in_expr(cond, old_name, new_name);
                rename_callee_in_stmts(then_body, old_name, new_name);
                rename_callee_in_stmts(else_body, old_name, new_name);
            }
            StmtKind::Match { scrutinee, arms } => {
                rename_callee_in_expr(scrutinee, old_name, new_name);
                for arm in arms {
                    if let Some(ref mut p) = arm.pattern {
                        rename_callee_in_expr(p, old_name, new_name);
                    }
                    if arm.binding.as_deref() != Some(old_name) {
                        rename_callee_in_stmts(&mut arm.body, old_name, new_name);
                    }
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                rename_callee_in_stmts(test_prefix, old_name, new_name);
                rename_callee_in_expr(cond, old_name, new_name);
                for inv in invariants {
                    rename_callee_in_expr(inv, old_name, new_name);
                }
                if let Some(ref mut dec) = decreases {
                    rename_callee_in_expr(dec, old_name, new_name);
                }
                rename_callee_in_stmts(body, old_name, new_name);
            }
            StmtKind::GhostLet { value: e, .. } | StmtKind::Return(e) | StmtKind::Expr(e) => {
                rename_callee_in_expr(e, old_name, new_name);
            }
            StmtKind::Break
            | StmtKind::Continue
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
        if matches!(&stmt.kind,StmtKind::Let{name,..} | StmtKind::GhostLet{name,update:false,..} | StmtKind::LetMatch{name,..} if name == old_name)
        {
            break;
        }
    }
}

pub(super) fn rename_callee_in_expr(expr: &mut Expr, old_name: &str, new_name: &str) {
    match &mut expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if callee == old_name {
                *callee = new_name.to_string();
            }
            if callee == "thread.spawn" {
                if let Some(ExprKind::Var(spawned)) = args.first_mut().map(|a| &mut a.kind) {
                    if spawned == old_name {
                        *spawned = new_name.to_string();
                    }
                }
            }
            for a in args {
                rename_callee_in_expr(a, old_name, new_name);
            }
        }
        ExprKind::BinOp(_, _, _) => {
            let mut stack: Vec<&mut Expr> = vec![expr];
            while let Some(cur) = stack.pop() {
                if matches!(&cur.kind, ExprKind::BinOp(_, _, _)) {
                    if let ExprKind::BinOp(_, l, r) = &mut cur.kind {
                        stack.push(r.as_mut());
                        stack.push(l.as_mut());
                    }
                } else {
                    rename_callee_in_expr(cur, old_name, new_name);
                }
            }
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) | ExprKind::Cast(x, _) => {
            rename_callee_in_expr(x, old_name, new_name);
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                rename_callee_in_expr(e, old_name, new_name);
            }
        }
        ExprKind::ArrayRepeat(v, _) | ExprKind::ArrayRepeatConst(v, _) => {
            rename_callee_in_expr(v, old_name, new_name);
        }
        ExprKind::Index(a, i) => {
            rename_callee_in_expr(a, old_name, new_name);
            rename_callee_in_expr(i, old_name, new_name);
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                rename_callee_in_expr(v, old_name, new_name);
            }
        }
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                rename_callee_in_expr(p, old_name, new_name);
            }
        }
        ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
        ExprKind::MethodCall { receiver, args, .. } => {
            rename_callee_in_expr(receiver, old_name, new_name);
            for a in args {
                rename_callee_in_expr(a, old_name, new_name);
            }
        }
        ExprKind::Quantifier {
            lower,
            upper,
            binder,
            body,
            ..
        } => {
            rename_callee_in_expr(lower, old_name, new_name);
            rename_callee_in_expr(upper, old_name, new_name);
            if binder != old_name {
                rename_callee_in_expr(body, old_name, new_name);
            }
        }
        ExprKind::Closure(c) => {
            if c.params.iter().any(|p| p.name == old_name) {
                return;
            }
            match &mut c.body {
                word_ast::ClosureBody::Expr(e) => rename_callee_in_expr(e, old_name, new_name),
                word_ast::ClosureBody::Block(body) => {
                    rename_callee_in_stmts(body, old_name, new_name)
                }
            }
        }
        ExprKind::Try(x) => rename_callee_in_expr(x, old_name, new_name),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            rename_callee_in_expr(cond, old_name, new_name);
            rename_callee_in_stmts(then_body, old_name, new_name);
            rename_callee_in_stmts(else_body, old_name, new_name);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            rename_callee_in_expr(scrutinee, old_name, new_name);
            for arm in arms {
                if let Some(ref mut p) = arm.pattern {
                    rename_callee_in_expr(p, old_name, new_name);
                }
                if arm.binding.as_deref() != Some(old_name) {
                    rename_callee_in_stmts(&mut arm.body, old_name, new_name);
                }
            }
        }
    }
}
