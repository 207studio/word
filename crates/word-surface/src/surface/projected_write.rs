use std::cell::Cell;
use word_ast::ast::*;

use super::{collect_ident_names_expr, known_ty, stored, take_expr, CallSite, SurfaceResolver};

fn references(expr: &Expr, name: &str) -> bool {
    let mut names = std::collections::HashSet::new();
    collect_ident_names_expr(expr, &mut names);
    names.contains(name)
}

fn split_wrapping_update(base: &Expr, fields: &[String], value: &mut Expr) -> Option<Expr> {
    let ExprKind::Index(owner, index) = &base.kind else {
        return None;
    };
    let ExprKind::Var(owner) = &owner.kind else {
        return None;
    };
    let ExprKind::Call {
        callee,
        args,
        type_args,
    } = &mut value.kind
    else {
        return None;
    };
    if !type_args.is_empty()
        || !matches!(
            callee.as_str(),
            "wrapping_add" | "wrapping_sub" | "wrapping_mul"
        )
    {
        return None;
    }
    let [left, rhs] = args.as_mut_slice() else {
        return None;
    };
    let mut lhs = left;
    for field in fields.iter().rev() {
        match &mut lhs.kind {
            ExprKind::FieldAccess(inner, name) if name == field => lhs = inner,
            _ => return None,
        }
    }
    let ExprKind::Index(root, at) = &lhs.kind else {
        return None;
    };
    let same_index = match (&at.kind, &index.kind) {
        (ExprKind::Var(a), ExprKind::Var(b)) => a == b,
        _ => at
            .pattern_integer()
            .is_some_and(|i| Some(i) == index.pattern_integer()),
    };
    if !same_index
        || at.span != index.span
        || !matches!(&root.kind, ExprKind::Var(name) if name == owner)
        || references(rhs, owner)
    {
        return None;
    }
    lhs.kind = ExprKind::Var("$arg0".into());
    let operand = take_expr(rhs);
    rhs.kind = ExprKind::Var("$arg1".into());
    Some(std::mem::replace(value, operand))
}

fn snapshot(expr: &mut Expr, name: &str, ty: Type) -> Stmt {
    let span = expr.span;
    let value = take_expr(expr);
    expr.kind = ExprKind::Var(name.into());
    Stmt {
        span,
        kind: StmtKind::Let {
            name: name.into(),
            ownership: Ownership::Copy,
            ty,
            refinement: None,
            value,
        },
    }
}

fn snapshot_read(base: &mut Expr, value: &mut Expr, field: &Type) -> Vec<Stmt> {
    let mut prefix = Vec::new();
    let ExprKind::Call { args, .. } = &mut base.kind else {
        return prefix;
    };
    let [owner, index] = args.as_mut_slice() else {
        return prefix;
    };
    if matches!(&owner.kind, ExprKind::Var(name) if references(value, name)) {
        if index.pattern_integer().is_none() {
            prefix.push(snapshot(index, "$write_index", Type::I64));
        }
        prefix.push(snapshot(value, "$write_value", field.clone()));
    }
    prefix
}

impl SurfaceResolver {
    pub(super) fn emit_setters(&self, program: &mut Program) {
        let mut exported = None;
        for mut setter in self.setters.take() {
            if setter.crate_name != "std-alloc" && setter.effects.iter().any(|e| e == "raw_mem") {
                let drops = exported.get_or_insert_with(|| {
                    let mut shapes = Program {
                        structs: program.structs.clone(),
                        enums: program.enums.clone(),
                        drops: program.drops.clone(),
                        ..Program::default()
                    };
                    for drop in &mut shapes.drops {
                        if drop.crate_name == "std-alloc" {
                            drop.effects.retain(|effect| effect != "raw_mem");
                        }
                    }
                    DropInfo::new(&shapes)
                });
                setter.effects = drops.effects(&setter.params[1].ty).into_iter().collect();
            }
            program.functions.push(setter);
        }
    }

    pub(super) fn projected_write(&self, stmt: &mut Stmt, site: &CallSite) -> Result<bool, String> {
        let span = stmt.span;
        let (mut base, fields, value) = match &mut stmt.kind {
            StmtKind::IndexAssign {
                array,
                index,
                fields,
                value,
            } if !fields.is_empty() => {
                let owner = known_ty(site.env, array);
                if self
                    .vec_accessor(owner, "at_mut", site.crate_name, span)?
                    .is_none()
                {
                    return Ok(false);
                }
                let receiver = Expr {
                    kind: ExprKind::Var(std::mem::take(array)),
                    span,
                };
                let base = Expr {
                    kind: ExprKind::Index(Box::new(receiver), Box::new(take_expr(index))),
                    span,
                };
                (base, std::mem::take(fields), value)
            }
            StmtKind::PlaceAssign { target, value } => {
                let mut base = &*target;
                let mut fields = Vec::new();
                while let ExprKind::FieldAccess(inner, field) = &base.kind {
                    fields.push(field.clone());
                    base = inner;
                }
                if fields.is_empty() {
                    return Ok(false);
                }
                match &base.kind {
                    ExprKind::MethodCall { .. } => {}
                    ExprKind::Index(receiver, _) => {
                        let owner = self.infer_expr_ty(receiver, site.env);
                        if self
                            .vec_accessor(owner.as_ref(), "at_mut", site.crate_name, span)?
                            .is_none()
                        {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
                fields.reverse();
                (base.clone(), fields, value)
            }
            _ => return Ok(false),
        };
        let update = split_wrapping_update(&base, &fields, value);
        let projected = update.is_none() && matches!(base.kind, ExprKind::Index(..));
        self.resolve_receiver(&mut base, Ownership::Inout, site)?;
        let inout = matches!(&base.kind, ExprKind::Call {callee,..} if self.fn_sigs.get(callee).is_some_and(|sig| sig.ret_mode == Ownership::Inout));
        if !inout {
            return Err(stored::error(
                base.span,
                "E_TYPE_MISMATCH: field assignment requires an inout projection",
            ));
        }
        let element = self.infer_expr_ty(&base, site.env).ok_or_else(|| {
            stored::error(
                base.span,
                "E_TYPE_MISMATCH: cannot infer projected element type",
            )
        })?;
        let field = self
            .lookup_field_chain_ty(Some(&element), &fields)
            .ok_or_else(|| stored::error(span, "E_TYPE_MISMATCH: unknown projected field"))?;
        self.resolve_expr(
            value,
            Some(&field),
            site.fn_ret_ty,
            site.env,
            site.bounds,
            site.crate_name,
        )?;
        let mut prefix = if projected && (field.is_numeric() || field == Type::Bool) {
            snapshot_read(&mut base, value, &field)
        } else {
            Vec::new()
        };
        let mut setters = self.setters.borrow_mut();
        let name = format!(
            "$write_{}_{}_{}_{}",
            span.file_id,
            span.line,
            span.col,
            setters.len()
        );
        let signature = CallableBound {
            kind: CallableKind::Fn,
            allowed_effects: self.drops.effects(&field).into_iter().collect(),
            inputs: [(Ownership::Inout, element.clone()), (Ownership::Own, field)]
                .into_iter()
                .map(|(ownership, ty)| CallableParam {
                    ownership,
                    ty,
                    refinement: None,
                })
                .collect(),
            result: CallableResult {
                ty: Type::Unit,
                refinement: None,
            },
            span,
        };
        let mut setter = stored::function(name.clone(), site.crate_name, span, signature);
        setter.type_params = site
            .bounds
            .keys()
            .filter(|p| {
                let names = std::collections::HashSet::from([p.as_str()]);
                super::ty_mentions_any_tp(&element, &names)
            })
            .cloned()
            .collect();
        setter.type_params.sort();
        setter.body.push(Stmt {
            span,
            kind: StmtKind::FieldAssign {
                target: setter.params[0].name.clone(),
                fields,
                value: update.unwrap_or_else(|| Expr {
                    kind: ExprKind::Var(setter.params[1].name.clone()),
                    span: value.span,
                }),
            },
        });
        setters.push(setter);
        let write = StmtKind::Expr(Expr {
            span,
            kind: ExprKind::Call {
                callee: name,
                args: vec![base, take_expr(value)],
                type_args: Vec::new(),
            },
        });
        stmt.kind = if prefix.is_empty() {
            write
        } else {
            prefix.push(Stmt { span, kind: write });
            StmtKind::If {
                cond: Expr {
                    kind: ExprKind::Bool(true),
                    span,
                },
                then_body: prefix,
                else_body: Vec::new(),
            }
        };
        Ok(true)
    }
}

#[derive(Clone, Default)]
pub(super) struct IndexLoan {
    pub(super) owner: String,
    read: Cell<Option<Span>>,
    used: Cell<bool>,
}

impl super::LocalTypes {
    pub(super) fn use_alias(&self, name: &str) -> Result<(), String> {
        if let Some(loan) = self.indexed_loans.get(name) {
            loan.used.set(true);
            if let Some(span) = loan.read.get() {
                return Err(loan.conflict(name, span));
            }
        }
        Ok(())
    }

    pub(super) fn read_index(&self, base: &Expr) -> Result<(), String> {
        let ExprKind::Var(root) = &base.kind else {
            return Ok(());
        };
        for (alias, loan) in &self.indexed_loans {
            if loan.owner == *root {
                if loan.used.get() {
                    return Err(loan.conflict(alias, base.span));
                }
                if loan.read.get().is_none() {
                    loan.read.set(Some(base.span));
                }
            }
        }
        Ok(())
    }

    pub(super) fn begin_statement(&self) {
        for loan in self.indexed_loans.values() {
            loan.used.set(false);
        }
    }
}

impl IndexLoan {
    fn conflict(&self, alias: &str, span: Span) -> String {
        stored::error(
            span,
            &format!(
                "E_ALIAS_CONFLICT: cannot index `{}` while mutably borrowed by `{alias}`",
                self.owner
            ),
        )
    }
}

impl SurfaceResolver {
    pub(super) fn bind_index_loan(&self, env: &mut super::LocalTypes, name: &str, value: &Expr) {
        let ExprKind::Call { callee, args, .. } = &value.kind else {
            return;
        };
        let [base, _] = args.as_slice() else { return };
        let ExprKind::Var(owner) = &base.kind else {
            return;
        };
        let Some(ty) = known_ty(env, owner) else {
            return;
        };
        if self.collection_type(ty, CollectionKind::Vector).is_some()
            && self.fn_sigs.contains_key(callee)
            && self.valid_element_view(ty, callee, Ownership::Inout)
        {
            env.indexed_loans.insert(
                name.into(),
                IndexLoan {
                    owner: owner.clone(),
                    ..IndexLoan::default()
                },
            );
        }
    }
}
