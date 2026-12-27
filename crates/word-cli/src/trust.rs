use std::collections::BTreeMap;

use word_ast::ast::{self, Expr, ExprKind, MatchArm, Stmt, StmtKind};
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::{audit_program_effects, has_recursive_calls, ProofOptions, SolverStats};

use crate::audit;
use crate::json::json_str_array;

pub fn proof_flag(arg: &str, options: &mut ProofOptions) -> bool {
    match arg {
        "--solver=z3" => options.enable_z3(),
        "--runtime-checks" => options.runtime_checks = true,
        _ => return false,
    }
    true
}

pub fn solver_field(options: &ProofOptions) -> String {
    if let Some(SolverStats {
        unsat,
        sat,
        unknown,
        errors,
    }) = options.solver_stats()
    {
        let queries = unsat + sat + unknown + errors;
        format!(
            r#""solver": "word-smt", "solver_fallback": {{"name": "z3", "queries": {queries}, "unsat": {unsat}, "sat": {sat}, "unknown": {unknown}, "errors": {errors}}}, "#
        )
    } else {
        String::new()
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Trust {
    raw_mem: bool,
    ffi: bool,
    diverge: bool,
    stack_bound: bool,
    rt_trap: bool,
    runtime_checks: usize,
    crate_runtime_checks: usize,
    z3: bool,
    unverified_generic: bool,
}

impl Trust {
    pub fn of_program(program: &ast::Program) -> Self {
        let report = audit_program_effects(program, &BTreeMap::new());
        let audited = report
            .fn_direct_effects
            .values()
            .chain(report.fn_transitive_effects.values())
            .flatten();
        let declared = (program.functions.iter().flat_map(|f| &f.effects))
            .chain(program.drops.iter().flat_map(|d| &d.effects))
            .chain(program.extern_fns.iter().flat_map(|e| &e.effects))
            .chain(
                program
                    .ifaces
                    .iter()
                    .flat_map(|i| &i.methods)
                    .flat_map(|m| &m.effects),
            );
        let mut trust = Trust {
            ffi: !program.extern_fns.is_empty(),
            stack_bound: has_recursive_calls(program),
            rt_trap: calls_trap(program),
            ..Trust::default()
        };
        for effect in audited.chain(declared) {
            match effect.as_str() {
                "raw_mem" => trust.raw_mem = true,
                "ffi" => trust.ffi = true,
                "diverge" => trust.diverge = true,
                _ => {}
            }
        }
        trust
    }

    pub fn of_crates<'a>(
        ws: &ResolvedWorkspace,
        crates: impl IntoIterator<Item = &'a String>,
    ) -> Self {
        Self::of_program(&audit::declarations(ws, crates))
    }

    pub fn union(self, other: Self) -> Self {
        Trust {
            raw_mem: self.raw_mem || other.raw_mem,
            ffi: self.ffi || other.ffi,
            diverge: self.diverge || other.diverge,
            stack_bound: self.stack_bound || other.stack_bound,
            rt_trap: self.rt_trap || other.rt_trap,
            runtime_checks: self.runtime_checks + other.runtime_checks,
            crate_runtime_checks: self.crate_runtime_checks + other.crate_runtime_checks,
            z3: self.z3 || other.z3,
            unverified_generic: self.unverified_generic || other.unverified_generic,
        }
    }

    pub fn with_proof(self, proof: &ProofOptions, runtime_checks: usize) -> Self {
        Self {
            runtime_checks,
            z3: proof.solver_stats().is_some_and(|s| s.unsat > 0),
            ..self
        }
    }

    pub fn with_crate_checks(self, crate_runtime_checks: usize) -> Self {
        Self {
            crate_runtime_checks,
            ..self
        }
    }

    pub fn has_guards(&self) -> bool {
        self.runtime_checks > 0 || self.crate_runtime_checks > 0
    }

    pub fn status(&self) -> &'static str {
        if !self.has_guards() {
            "proven"
        } else {
            "runtime_checked"
        }
    }

    pub fn with_unverified(self, unverified: &[String]) -> Self {
        Trust {
            unverified_generic: self.unverified_generic || !unverified.is_empty(),
            ..self
        }
    }

    pub fn assumptions(&self) -> Vec<&'static str> {
        [
            (self.raw_mem, "raw_mem"),
            (self.ffi, "ffi"),
            (self.diverge, "diverge"),
            (self.stack_bound, "stack_bound"),
            (self.rt_trap, "rt.trap"),
            (self.has_guards(), "runtime_check"),
            (self.z3, "z3"),
            (self.unverified_generic, "unverified_generic"),
        ]
        .into_iter()
        .filter_map(|(present, name)| present.then_some(name))
        .collect()
    }

    pub fn qualifier(&self) -> Option<String> {
        let names = self.assumptions();
        (!names.is_empty()).then(|| format!("with trusted assumptions: {}", names.join(", ")))
    }

    pub fn verdict(&self) -> String {
        match self.qualifier() {
            Some(_) => self.proven(),
            None => "PROVEN OK".to_string(),
        }
    }

    pub fn proven(&self) -> String {
        match self.qualifier() {
            Some(q) if self.has_guards() => format!("RUNTIME CHECKED ({q})"),
            Some(q) => format!("PROVEN ({q})"),
            None => "PROVEN".to_string(),
        }
    }

    pub fn json_field(&self) -> String {
        let mut count = String::new();
        if self.has_guards() {
            count = format!("\"runtime_checks\": {}, ", self.runtime_checks);
            if self.crate_runtime_checks > 0 {
                count.push_str(&format!(
                    "\"crate_runtime_checks\": {}, ",
                    self.crate_runtime_checks
                ));
            }
        }
        format!(
            "{count}\"trust_assumptions\": {}",
            json_str_array(self.assumptions().into_iter())
        )
    }

    pub fn print_proof(&self, options: &ProofOptions, agent: bool) {
        if options.is_default() {
            return;
        }
        if agent {
            eprintln!(
                r#"{{{}"status": "{}", {}}}"#,
                solver_field(options),
                self.status(),
                self.json_field(),
            );
        } else {
            eprintln!("[wordc] {}", self.proven());
        }
    }
}

fn calls_trap(program: &ast::Program) -> bool {
    let opt = |e: &Option<Expr>| e.as_ref().is_some_and(expr_traps);
    let any = |es: &[Expr]| es.iter().any(expr_traps);
    let params = |ps: &[ast::Param]| ps.iter().any(|p| opt(&p.refinement));
    program.consts.iter().any(|c| expr_traps(&c.value))
        || program.type_aliases.iter().any(|a| opt(&a.refinement))
        || program.structs.iter().any(|s| {
            s.defaults.iter().any(opt)
                || any(&s.invariants)
                || s.models.iter().any(|m| expr_traps(&m.expr))
        })
        || program.functions.iter().any(|f| {
            params(&f.params)
                || opt(&f.ret_refinement)
                || any(&f.requires)
                || any(&f.ensures)
                || opt(&f.decreases)
                || stmts_trap(&f.body)
        })
        || program.ifaces.iter().flat_map(|i| &i.methods).any(|m| {
            params(&m.params)
                || opt(&m.ret_refinement)
                || any(&m.requires)
                || any(&m.ensures)
                || opt(&m.decreases)
        })
        || program.drops.iter().any(|d| stmts_trap(&d.body))
        || program.extern_fns.iter().any(|e| params(&e.params))
}

fn arms_trap(arms: &[MatchArm]) -> bool {
    arms.iter()
        .any(|a| a.pattern.as_ref().is_some_and(expr_traps) || stmts_trap(&a.body))
}

fn stmts_trap(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Let {
            refinement, value, ..
        } => refinement.as_ref().is_some_and(expr_traps) || expr_traps(value),
        StmtKind::LetMatch {
            refinement,
            scrutinee,
            arms,
            ..
        } => {
            refinement.as_ref().is_some_and(expr_traps) || expr_traps(scrutinee) || arms_trap(arms)
        }
        StmtKind::GhostLet { value, .. }
        | StmtKind::Assign { value, .. }
        | StmtKind::FieldAssign { value, .. } => expr_traps(value),
        StmtKind::PlaceAssign { target, value } => expr_traps(target) || expr_traps(value),
        StmtKind::IndexAssign { index, value, .. } => expr_traps(index) || expr_traps(value),
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => expr_traps(cond) || stmts_trap(then_body) || stmts_trap(else_body),
        StmtKind::Match { scrutinee, arms } => expr_traps(scrutinee) || arms_trap(arms),
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            stmts_trap(test_prefix)
                || expr_traps(cond)
                || invariants.iter().any(expr_traps)
                || decreases.as_ref().is_some_and(expr_traps)
                || stmts_trap(body)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => expr_traps(e),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => false,
    })
}

fn expr_traps(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => expr_traps(lower) || expr_traps(upper) || expr_traps(body),
        ExprKind::Closure(closure) => match &closure.body {
            ast::ClosureBody::Expr(body) => expr_traps(body),
            ast::ClosureBody::Block(body) => stmts_trap(body),
        },
        ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::Float(_)
        | ExprKind::NewResource { .. } => false,
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => expr_traps(l) || expr_traps(r),
        ExprKind::UnOp(_, e)
        | ExprKind::Cast(e, _)
        | ExprKind::Try(e)
        | ExprKind::ArrayRepeat(e, _)
        | ExprKind::ArrayRepeatConst(e, _)
        | ExprKind::FieldAccess(e, _) => expr_traps(e),
        ExprKind::Call { callee, args, .. } => callee == "rt.trap" || args.iter().any(expr_traps),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_traps(receiver) || args.iter().any(expr_traps)
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => expr_traps(cond) || stmts_trap(then_body) || stmts_trap(else_body),
        ExprKind::MatchExpr { scrutinee, arms } => expr_traps(scrutinee) || arms_trap(arms),
        ExprKind::ArrayLit(elems) => elems.iter().any(expr_traps),
        ExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_traps(e)),
        ExprKind::EnumVariant { payload, .. } => payload.as_deref().is_some_and(expr_traps),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use word_parse::{lexer, parser};

    fn parse(source: &str) -> ast::Program {
        let tokens = lexer::tokenize_with_file(source, 0).expect("tokens");
        parser::Parser::new_with_file(tokens, 0)
            .parse_program_syntax()
            .expect("parse")
    }

    fn names(source: &str) -> Vec<&'static str> {
        Trust::of_program(&parse(source)).assumptions()
    }

    #[test]
    fn pure_program_has_no_assumptions() {
        let trust = Trust::of_program(&parse("fn main() -> i64 { ret 0; }"));
        assert!(trust.assumptions().is_empty());
        assert_eq!(trust.verdict(), "PROVEN OK");
        assert_eq!(trust.proven(), "PROVEN");
        assert_eq!(trust.json_field(), "\"trust_assumptions\": []");
    }

    #[test]
    fn stack_bounds_are_independent_of_termination() {
        let direct = parse("fn f(n: i64) -> i64 dec n { if n == 0 { ret 0; } ret f(n - 1); }");
        let mutual = parse(
            "fn a() eff { diverge } { b(); }
             fn b() eff { diverge } { a(); }",
        );
        let recursive = Trust::of_program(&direct);
        assert_eq!(recursive.assumptions(), ["stack_bound"]);
        let diverging = Trust::of_program(&mutual);
        assert_eq!(diverging.assumptions(), ["diverge", "stack_bound"]);
        assert_eq!(recursive.union(diverging), diverging);
        assert!(names("fn f() {} fn g() { f(); f(); }").is_empty());
    }

    #[test]
    fn assumptions_are_ordered_and_deduplicated() {
        let program = parse(
            "extern \"C\" { fn puts(x: i64) -> i64; }
             fn c() eff { diverge } { rt.trap(); rt.trap(); }
             fn b(p: i64) -> i64 eff { raw_mem, mem, diverge } { ret mem.load_i64(p); }
             fn a(p: i64) -> i64 eff { raw_mem, mem } { ret b(p); }",
        );
        let trust = Trust::of_program(&program)
            .union(Trust::of_program(&program))
            .with_unverified(&["fn id".to_string()]);
        assert_eq!(
            trust.assumptions(),
            ["raw_mem", "ffi", "diverge", "rt.trap", "unverified_generic"]
        );
        assert_eq!(
            trust.verdict(),
            "PROVEN (with trusted assumptions: raw_mem, ffi, diverge, rt.trap, unverified_generic)"
        );
    }

    #[test]
    fn effects_come_from_bodies_and_drops_as_well_as_declarations() {
        assert_eq!(
            names("fn f(p: i64) -> i64 { ret mem.load_i64(p); }"),
            ["raw_mem"]
        );
        assert_eq!(
            names("struct B { n: i64 } drop B(self) eff { diverge } {}"),
            ["diverge"]
        );
        assert!(names("fn f() eff { mem, io } {}").is_empty());
    }

    #[test]
    fn trap_is_found_in_every_statement_and_expression_position() {
        for body in [
            "rt.trap();",
            "let x = rt.trap();",
            "let x = 0; x = rt.trap();",
            "let a = [0; 2]; a[rt.trap()] = 1;",
            "let a = [0; 2]; a[0] = rt.trap();",
            "grid[rt.trap()][0] = 1;",
            "rows[0].cells[rt.trap()].n = 1;",
            "rows[0].cells[1].n = rt.trap();",
            "ret rt.trap();",
            "ret 1 + rt.trap();",
            "ret -rt.trap();",
            "ret g(rt.trap());",
            "ret a[rt.trap()];",
            "ret [rt.trap()];",
            "if rt.trap() { }",
            "if true { rt.trap(); }",
            "if true { } else { rt.trap(); }",
            "while rt.trap() { }",
            "while true inv rt.trap() { }",
            "while true dec rt.trap() { }",
            "while true { rt.trap(); }",
            "match x { 0 => { rt.trap(); }, _ => { } }",
            "let v = match x { 0 => rt.trap(), _ => 1 };",
            "let v = if true { rt.trap() } else { 1 };",
            "let v = B { n: rt.trap() };",
            "let v = O::S(rt.trap());",
        ] {
            let source = format!("fn f(x: i64) -> i64 {{ {body} }}");
            assert_eq!(names(&source), ["rt.trap"], "{body}");
        }
        assert_eq!(
            names("struct B { n: i64 } drop B(self) { rt.trap(); }"),
            ["rt.trap"]
        );
        assert!(names("fn f() eff { io } { io.println(\"rt.trap\"); }").is_empty());
    }
}
