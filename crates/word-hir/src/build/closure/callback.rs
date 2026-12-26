use word_ast::{CallableBound, Expr, ExprKind, FnDecl, Type};

use super::{callable, Builder};
use crate::typeck::{self, Solver};
use crate::{HirExpr, HirTy};

pub(in crate::build) struct Callback<'a> {
    pub(in crate::build) index: usize,
    parameter: &'a HirTy,
    arg: &'a Expr,
    bound: &'a CallableBound,
    inputs: Vec<HirTy>,
    result: HirTy,
}

impl Builder<'_, '_> {
    pub(in crate::build) fn callback_arguments<'a>(
        &mut self,
        declaration: Option<&'a FnDecl>,
        patterns: &'a [HirTy],
        args: &[&'a Expr],
        solver: &mut Solver<'_>,
    ) -> Vec<Callback<'a>> {
        let Some(decl) =
            declaration.filter(|d| self.planning.is_some() && !d.type_bounds.is_empty())
        else {
            return Vec::new();
        };
        let resolve = |ty: &Type| {
            self.env
                .resolve(ty, &decl.crate_name, &decl.type_params)
                .unwrap_or_else(typeck::unknown)
        };
        let mut pending = Vec::new();
        for (index, (&arg, pattern)) in args.iter().zip(patterns).enumerate() {
            let Some(bound) = callable(&decl.type_bounds, pattern) else {
                continue;
            };
            let inputs = bound
                .inputs
                .iter()
                .map(|p| resolve(&p.ty))
                .collect::<Vec<_>>();
            let result = resolve(&bound.result.ty);
            let mut seed = |pattern: &HirTy, ty: &Type| {
                if let Ok(actual) = self.env.resolve(ty, self.crate_name, self.type_params) {
                    solver.unify(pattern, &actual);
                }
            };
            match &arg.kind {
                ExprKind::Closure(c) => {
                    for (param, pattern) in c.params.iter().zip(&inputs) {
                        if let Some(t) = &param.ty {
                            seed(pattern, t);
                        }
                    }
                    if let Some(hint) = &c.result_hint {
                        seed(&result, &hint.ty);
                    }
                    pending.push(Callback {
                        index,
                        parameter: pattern,
                        arg,
                        bound,
                        inputs,
                        result,
                    });
                }
                ExprKind::Var(name) => {
                    if let Some((sig, _)) = self.local_callable(name) {
                        for (param, pattern) in sig.inputs.iter().zip(&inputs) {
                            seed(pattern, &param.ty);
                        }
                        seed(&result, &sig.result.ty);
                    }
                }
                _ => {}
            }
        }
        pending
    }

    pub(in crate::build) fn solve_callbacks(
        &mut self,
        mut callbacks: Vec<Callback<'_>>,
        solver: &mut Solver<'_>,
        values: &mut [Option<HirExpr>],
        offsets: &[u32],
    ) {
        while !callbacks.is_empty() {
            let ready = callbacks
                .iter()
                .position(|c| c.inputs.iter().all(|p| solver.solved(p)))
                .unwrap_or(0);
            let callback = callbacks.remove(ready);
            let ExprKind::Closure(c) = &callback.arg.kind else {
                unreachable!()
            };
            let mut sig = callback.bound.clone();
            let expected = |pattern: &HirTy| {
                solver.expectation(pattern).map_or(Type::Infer, |t| {
                    t.to_ast_in(&self.env.defs, self.crate_name)
                })
            };
            for (input, pattern) in sig.inputs.iter_mut().zip(&callback.inputs) {
                input.ty = expected(pattern);
            }
            sig.result.ty = expected(&callback.result);
            self.planning
                .as_mut()
                .expect("callback sites")
                .seek(offsets[callback.index]);
            let (value, actual) = self.closure_value(c, Some(&sig), None);
            solver.unify(callback.parameter, &value.ty);
            let result = self.ty(&actual.result.ty, c.origin);
            solver.unify(&callback.result, &result);
            values[callback.index] = Some(value);
        }
    }
}
