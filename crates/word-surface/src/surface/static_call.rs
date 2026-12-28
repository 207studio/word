use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};

use word_ast::ast::*;

use super::{
    collect_ident_names_drop, collect_ident_names_fn, collect_ident_names_items, desugar,
    expr_mutates_var_with_map, needs_value_hoist, scan, CallSite, Mutations, SurfaceResolver,
};

pub struct StaticCall<'a> {
    pub span: Span,
    pub crate_name: &'a str,
    pub args: &'a mut Vec<Expr>,
    pub types: Vec<Option<Type>>,
    pub type_args: &'a [Type],
    pub ordinal: usize,
}

pub trait StaticCallLowering {
    fn target(&self) -> &str;
    fn is_slice_view(&self, callee: &str) -> bool;
    fn lower(&self, call: StaticCall<'_>) -> Result<FnDecl, (Span, String)>;
}

pub(super) struct StaticCalls {
    lowering: Box<dyn StaticCallLowering>,
    helpers: RefCell<BTreeMap<String, FnDecl>>,
    names: RefCell<HashSet<String>>,
    inout: HashMap<String, Vec<bool>>,
    error: Cell<Option<Span>>,
}

impl StaticCalls {
    fn fresh(&self, mut name: String) -> String {
        let mut names = self.names.borrow_mut();
        while !names.insert(name.clone()) {
            name.push('_');
        }
        name
    }

    pub(super) fn bind_values(&self, stmts: &mut Vec<Stmt>) {
        let helpers = self.helpers.borrow();
        if helpers.is_empty() {
            return;
        }
        let mut bindings = Vec::new();
        for (index, stmt) in stmts.iter_mut().enumerate() {
            let StmtKind::Expr(Expr {
                kind: ExprKind::Call { callee, args, .. },
                ..
            }) = &mut stmt.kind
            else {
                continue;
            };
            let Some(helper) = helpers.get(callee) else {
                continue;
            };
            let [dst, values @ ..] = args.as_mut_slice() else {
                continue;
            };
            let ExprKind::Var(root) = &dst.kind else {
                continue;
            };
            let mutations = Mutations {
                params: &self.inout,
                elements: true,
            };
            if values
                .iter()
                .any(|a| expr_mutates_var_with_map(a, root, mutations))
            {
                continue;
            }
            for (i, param) in helper.params[1..].iter().enumerate() {
                let (arg, later) = values[i..].split_first_mut().unwrap();
                if !needs_value_hoist(arg)
                    || matches!(&arg.kind, ExprKind::Call { callee, .. } if callee == "slice.from_str")
                {
                    continue;
                }
                if param.ownership != Ownership::Copy {
                    let source = match &arg.kind {
                        ExprKind::Var(name) => Some(name),
                        ExprKind::Call { callee, args, .. }
                            if self.lowering.is_slice_view(callee) =>
                        {
                            match args.as_slice() {
                                [Expr {
                                    kind: ExprKind::Var(name),
                                    ..
                                }] => Some(name),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some(name) = source {
                        if later
                            .iter()
                            .any(|a| expr_mutates_var_with_map(a, name, mutations))
                        {
                            break;
                        }
                        continue;
                    }
                    if later.is_empty() {
                        break;
                    }
                }
                let span = arg.span;
                let name = self.fresh(format!("{callee}_arg_{i}"));
                let value = std::mem::replace(
                    arg,
                    Expr {
                        kind: ExprKind::Var(name.clone()),
                        span,
                    },
                );
                bindings.push((
                    index,
                    Stmt {
                        kind: StmtKind::Let {
                            name,
                            ownership: Ownership::Copy,
                            ty: param.ty.clone(),
                            refinement: None,
                            value,
                        },
                        span,
                    },
                ));
            }
        }
        if !bindings.is_empty() {
            let mut pending = bindings.into_iter().peekable();
            let original = std::mem::take(stmts);
            stmts.reserve(original.len() + pending.len());
            for (i, stmt) in original.into_iter().enumerate() {
                while let Some((_, binding)) = pending.next_if(|(index, _)| *index == i) {
                    stmts.push(binding);
                }
                stmts.push(stmt);
            }
        }
    }

    pub(super) fn expand(
        &self,
        resolver: &SurfaceResolver,
        expr: &mut Expr,
        site: &CallSite,
    ) -> Result<(), String> {
        let ExprKind::Call {
            callee,
            args,
            type_args,
        } = &mut expr.kind
        else {
            return Ok(());
        };
        if callee != self.lowering.target() || site.env.contains_key(callee) {
            return Ok(());
        }
        let types = args
            .iter()
            .map(|a| resolver.infer_expr_ty(a, site.env))
            .collect();
        let mut helpers = self.helpers.borrow_mut();
        let mut helper = self
            .lowering
            .lower(StaticCall {
                span: expr.span,
                crate_name: site.crate_name,
                args,
                types,
                type_args,
                ordinal: helpers.len(),
            })
            .map_err(|(span, message)| {
                self.error.set(Some(span));
                message
            })?;
        helper.name = self.fresh(helper.name);
        callee.clone_from(&helper.name);
        helpers.insert(helper.name.clone(), helper);
        Ok(())
    }
}

pub fn resolve_with_static_calls(
    program: &mut Program,
    lowering: Box<dyn StaticCallLowering>,
) -> Result<(), (Option<Span>, String)> {
    let sites = scan(program, None).map_err(|e| (None, e))?;
    super::stored::promote(program, &sites.storage).map_err(|e| (None, e))?;
    let mut resolver = SurfaceResolver::new(program);
    let mut names = collect_ident_names_items(program);
    for f in &program.functions {
        collect_ident_names_fn(f, &mut names);
    }
    for d in &program.drops {
        collect_ident_names_drop(d, &mut names);
    }
    let inout = resolver
        .fn_sigs
        .iter()
        .map(|(name, sig)| {
            (
                name.clone(),
                sig.param_modes
                    .iter()
                    .map(|m| *m == Ownership::Inout)
                    .collect(),
            )
        })
        .collect();
    resolver.static_calls = Some(StaticCalls {
        names: RefCell::new(names),
        inout,
        lowering,
        helpers: RefCell::default(),
        error: Cell::default(),
    });
    let result = resolver.resolve_program(program);
    let calls = resolver.static_calls.unwrap();
    result.map_err(|e| (calls.error.get(), e))?;
    program
        .functions
        .extend(calls.helpers.into_inner().into_values());
    sites.declare(program);
    crate::defaults::prepare(program).map_err(|e| (None, e))?;
    if !sites.has_try {
        desugar(program, &[]).map_err(|e| (None, e))?;
    }
    Ok(())
}
