use word_ast::ast::*;

enum Step<'a> {
    Enter(&'a Type),
    Leave(&'a Type, usize),
}

pub(crate) fn type_children(ty: &Type) -> &[Type] {
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => std::slice::from_ref(&**e),
        Type::Generic { args, .. } => args,
        _ => &[],
    }
}

pub(crate) fn fold_type<T>(root: &Type, mut build: impl FnMut(&Type, Vec<T>) -> T) -> T {
    let mut steps = vec![Step::Enter(root)];
    let mut built = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Enter(ty) => {
                let children = type_children(ty);
                steps.push(Step::Leave(ty, children.len()));
                steps.extend(children.iter().rev().map(Step::Enter));
            }
            Step::Leave(ty, count) => {
                let children = built.split_off(built.len() - count);
                built.push(build(ty, children));
            }
        }
    }
    built.remove(0)
}

pub(crate) fn with_children(ty: &Type, children: Vec<Type>) -> Type {
    if let Type::Generic { name, .. } = ty {
        return Type::Generic {
            name: name.clone(),
            args: children,
        };
    }
    match (ty, children.into_iter().next()) {
        (Type::Array(_, len), Some(e)) => Type::Array(Box::new(e), *len),
        (Type::NamedArray(_, len), Some(e)) => Type::NamedArray(Box::new(e), len.clone()),
        (Type::Slice(_), Some(e)) => Type::Slice(Box::new(e)),
        _ => ty.clone(),
    }
}

pub(crate) fn copy_type(ty: &Type) -> Type {
    fold_type(ty, with_children)
}

pub(crate) fn display_type(ty: &Type) -> String {
    fold_type(ty, |ty, shown| {
        with_children(ty, shown.into_iter().map(Type::TypeParam).collect()).display()
    })
}

pub(crate) fn copy_types(types: &[Type]) -> Vec<Type> {
    types.iter().map(copy_type).collect()
}

fn boxed(e: &Expr) -> Box<Expr> {
    Box::new(copy_expr(e))
}

fn copy_all(es: &[Expr]) -> Vec<Expr> {
    es.iter().map(copy_expr).collect()
}

fn copy_arms(arms: &[MatchArm]) -> Vec<MatchArm> {
    arms.iter()
        .map(|a| MatchArm {
            origin: a.origin,
            inout: a.inout,
            pattern: a.pattern.as_ref().map(copy_expr),
            binding: a.binding.clone(),
            body: copy_block(&a.body),
        })
        .collect()
}

pub(crate) fn copy_expr(e: &Expr) -> Expr {
    let mut spine = Vec::new();
    let mut cur = e;
    while let ExprKind::BinOp(op, l, r) = &cur.kind {
        spine.push((*op, r, cur.span));
        cur = l;
    }
    let mut out = Expr {
        kind: copy_operand(&cur.kind),
        span: cur.span,
    };
    while let Some((op, r, span)) = spine.pop() {
        out = Expr {
            kind: ExprKind::BinOp(op, Box::new(out), boxed(r)),
            span,
        };
    }
    out
}

fn copy_operand(kind: &ExprKind) -> ExprKind {
    match kind {
        ExprKind::Quantifier {
            forall,
            binder,
            lower,
            upper,
            inclusive,
            body,
        } => ExprKind::Quantifier {
            forall: *forall,
            binder: binder.clone(),
            lower: boxed(lower),
            upper: boxed(upper),
            inclusive: *inclusive,
            body: boxed(body),
        },
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(*op, boxed(l), boxed(r)),
        ExprKind::UnOp(op, x) => ExprKind::UnOp(*op, boxed(x)),
        ExprKind::Cast(x, ty) => ExprKind::Cast(boxed(x), copy_type(ty)),
        ExprKind::Try(x) => ExprKind::Try(boxed(x)),
        ExprKind::FieldAccess(x, field) => ExprKind::FieldAccess(boxed(x), field.clone()),
        ExprKind::Index(l, r) => ExprKind::Index(boxed(l), boxed(r)),
        ExprKind::ArrayRepeat(x, n) => ExprKind::ArrayRepeat(boxed(x), *n),
        ExprKind::ArrayRepeatConst(x, n) => ExprKind::ArrayRepeatConst(boxed(x), n.clone()),
        _ => copy_wide(kind),
    }
}

fn copy_wide(kind: &ExprKind) -> ExprKind {
    match kind {
        ExprKind::Closure(c) => ExprKind::Closure(Box::new(ClosureExpr {
            lexical_path: c.lexical_path.clone(),
            move_kw: c.move_kw,
            params: c.params.clone(),
            result_hint: c.result_hint.clone(),
            body: match &c.body {
                ClosureBody::Expr(e) => ClosureBody::Expr(copy_expr(e)),
                ClosureBody::Block(body) => ClosureBody::Block(copy_block(body)),
            },
            origin: c.origin,
        })),
        ExprKind::ArrayLit(es) => ExprKind::ArrayLit(copy_all(es)),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: copy_all(args),
            type_args: copy_types(type_args),
        },
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => ExprKind::MethodCall {
            receiver: boxed(receiver),
            method: method.clone(),
            args: copy_all(args),
            type_args: copy_types(type_args),
        },
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => ExprKind::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(f, v)| (f.clone(), copy_expr(v)))
                .collect(),
            type_args: copy_types(type_args),
        },
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => ExprKind::EnumVariant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            payload: payload.as_deref().map(boxed),
            type_args: copy_types(type_args),
        },
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => ExprKind::IfExpr {
            cond: boxed(cond),
            then_body: copy_block(then_body),
            else_body: copy_block(else_body),
        },
        ExprKind::MatchExpr { scrutinee, arms } => ExprKind::MatchExpr {
            scrutinee: boxed(scrutinee),
            arms: copy_arms(arms),
        },
        leaf => leaf.clone(),
    }
}

pub(crate) fn copy_block(stmts: &[Stmt]) -> Vec<Stmt> {
    stmts
        .iter()
        .map(|s| Stmt {
            kind: copy_stmt(&s.kind),
            span: s.span,
        })
        .collect()
}

fn copy_stmt(kind: &StmtKind) -> StmtKind {
    match kind {
        StmtKind::GhostLet {
            name,
            ty,
            value,
            update,
        } => StmtKind::GhostLet {
            update: *update,
            name: name.clone(),
            ty: copy_type(ty),
            value: copy_expr(value),
        },
        StmtKind::Let {
            name,
            ownership,
            ty,
            refinement,
            value,
        } => StmtKind::Let {
            name: name.clone(),
            ownership: *ownership,
            ty: copy_type(ty),
            refinement: refinement.as_ref().map(copy_expr),
            value: copy_expr(value),
        },
        StmtKind::LetMatch {
            name,
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        } => StmtKind::LetMatch {
            name: name.clone(),
            ownership: *ownership,
            ty: copy_type(ty),
            refinement: refinement.as_ref().map(copy_expr),
            scrutinee: copy_expr(scrutinee),
            arms: copy_arms(arms),
        },
        StmtKind::Assign { name, value } => StmtKind::Assign {
            name: name.clone(),
            value: copy_expr(value),
        },
        StmtKind::PlaceAssign { target, value } => StmtKind::PlaceAssign {
            target: copy_expr(target),
            value: copy_expr(value),
        },
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } => StmtKind::FieldAssign {
            target: target.clone(),
            fields: fields.clone(),
            value: copy_expr(value),
        },
        StmtKind::IndexAssign {
            array,
            fields,
            index,
            value,
        } => StmtKind::IndexAssign {
            array: array.clone(),
            fields: fields.clone(),
            index: copy_expr(index),
            value: copy_expr(value),
        },
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => StmtKind::If {
            cond: copy_expr(cond),
            then_body: copy_block(then_body),
            else_body: copy_block(else_body),
        },
        StmtKind::Match { scrutinee, arms } => StmtKind::Match {
            scrutinee: copy_expr(scrutinee),
            arms: copy_arms(arms),
        },
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => StmtKind::While {
            test_prefix: copy_block(test_prefix),
            cond: copy_expr(cond),
            invariants: copy_all(invariants),
            decreases: decreases.as_ref().map(copy_expr),
            body: copy_block(body),
        },
        StmtKind::Return(e) => StmtKind::Return(copy_expr(e)),
        StmtKind::Expr(e) => StmtKind::Expr(copy_expr(e)),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => kind.clone(),
    }
}
