use crate::hir::{HirClosureBody, HirExpr, HirExprKind, HirMatchArm, HirStmt, HirStmtKind};

#[derive(Clone, Copy)]
pub(crate) enum Node<'a> {
    Expr(&'a HirExpr),
    Stmt(&'a HirStmt),
}

pub(crate) fn walk<'a>(roots: impl IntoIterator<Item = Node<'a>>, mut visit: impl FnMut(Node<'a>)) {
    walk_pruned(roots, |node| {
        visit(node);
        true
    });
}

pub(crate) fn walk_pruned<'a>(
    roots: impl IntoIterator<Item = Node<'a>>,
    mut visit: impl FnMut(Node<'a>) -> bool,
) {
    let mut pending: Vec<Node<'a>> = roots.into_iter().collect();
    pending.reverse();
    while let Some(node) = pending.pop() {
        if !visit(node) {
            continue;
        }
        let start = pending.len();
        match node {
            Node::Expr(e) => expr_children(e, &mut pending),
            Node::Stmt(s) => stmt_children(s, &mut pending),
        }
        pending[start..].reverse();
    }
}

fn block<'a>(stmts: &'a [HirStmt], out: &mut Vec<Node<'a>>) {
    out.extend(stmts.iter().map(Node::Stmt));
}

fn arms<'a>(list: &'a [HirMatchArm], out: &mut Vec<Node<'a>>) {
    for arm in list {
        out.extend(arm.pattern.iter().map(Node::Expr));
        block(&arm.body, out);
    }
}

fn expr_children<'a>(e: &'a HirExpr, out: &mut Vec<Node<'a>>) {
    match &e.kind {
        HirExprKind::Quantifier {
            lower, upper, body, ..
        } => out.extend([Node::Expr(lower), Node::Expr(upper), Node::Expr(body)]),
        HirExprKind::Int(_)
        | HirExprKind::SpecInt(_)
        | HirExprKind::RefSubject(_)
        | HirExprKind::Float(_)
        | HirExprKind::Bool(_)
        | HirExprKind::Str(_)
        | HirExprKind::Unit
        | HirExprKind::Var { .. }
        | HirExprKind::NewResource { .. }
        | HirExprKind::Opaque => {}
        HirExprKind::Closure { body, .. } => match body {
            HirClosureBody::Expr(e) => out.push(Node::Expr(e)),
            HirClosureBody::Block(stmts) => block(stmts, out),
        },
        HirExprKind::UnOp(_, x)
        | HirExprKind::Cast(x, _)
        | HirExprKind::FieldAccess(x, _)
        | HirExprKind::ArrayRepeat(x, _)
        | HirExprKind::ArrayRepeatConst { value: x, .. }
        | HirExprKind::Try(x) => out.push(Node::Expr(x)),
        HirExprKind::BinOp(_, l, r) => out.extend([Node::Expr(l), Node::Expr(r)]),
        HirExprKind::ElemLoad { container, index } => {
            out.extend([Node::Expr(container), Node::Expr(index)]);
        }
        HirExprKind::Call { args, .. } | HirExprKind::ArrayLit(args) => {
            out.extend(args.iter().map(Node::Expr));
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            out.push(Node::Expr(receiver));
            out.extend(args.iter().map(Node::Expr));
        }
        HirExprKind::StructLit { fields, .. } => {
            out.extend(fields.iter().map(|(_, v)| Node::Expr(v)));
        }
        HirExprKind::EnumVariant { payload, .. } => {
            out.extend(payload.iter().map(|p| Node::Expr(p)));
        }
        HirExprKind::If {
            cond,
            then_body,
            else_body,
        } => {
            out.push(Node::Expr(cond));
            block(then_body, out);
            block(else_body, out);
        }
        HirExprKind::Match {
            scrutinee,
            arms: list,
        } => {
            out.push(Node::Expr(scrutinee));
            arms(list, out);
        }
    }
}

fn stmt_children<'a>(s: &'a HirStmt, out: &mut Vec<Node<'a>>) {
    match &s.kind {
        HirStmtKind::GhostLet { value, .. } => out.push(Node::Expr(value)),
        HirStmtKind::Let {
            refinement, value, ..
        } => {
            out.extend(refinement.iter().map(Node::Expr));
            out.push(Node::Expr(value));
        }
        HirStmtKind::LetMatch {
            refinement,
            scrutinee,
            arms: list,
            ..
        } => {
            out.extend(refinement.iter().map(Node::Expr));
            out.push(Node::Expr(scrutinee));
            arms(list, out);
        }
        HirStmtKind::Assign { value, .. } | HirStmtKind::FieldAssign { value, .. } => {
            out.push(Node::Expr(value));
        }
        HirStmtKind::PlaceAssign {
            target: index,
            value,
        }
        | HirStmtKind::ElemStore { index, value, .. } => {
            out.extend([Node::Expr(index), Node::Expr(value)]);
        }
        HirStmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            out.push(Node::Expr(cond));
            block(then_body, out);
            block(else_body, out);
        }
        HirStmtKind::Match {
            scrutinee,
            arms: list,
        } => {
            out.push(Node::Expr(scrutinee));
            arms(list, out);
        }
        HirStmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            block(test_prefix, out);
            out.push(Node::Expr(cond));
            out.extend(invariants.iter().map(Node::Expr));
            out.extend(decreases.iter().map(Node::Expr));
            block(body, out);
        }
        HirStmtKind::Return(e) | HirStmtKind::Expr(e) => out.push(Node::Expr(e)),
        HirStmtKind::Break
        | HirStmtKind::Continue
        | HirStmtKind::Transition { .. }
        | HirStmtKind::Consume { .. } => {}
    }
}

fn proof_expressions<'a>(mut pending: Vec<Node<'a>>, mut visit: impl FnMut(&'a HirExpr)) {
    while let Some(node) = pending.pop() {
        match node {
            Node::Expr(e) => {
                visit(e);
                if !matches!(e.kind, HirExprKind::Closure { .. }) {
                    expr_children(e, &mut pending);
                }
            }
            Node::Stmt(s) => stmt_children(s, &mut pending),
        }
    }
}

impl crate::HirFn {
    pub fn visit_proof_expressions(&self, visit: impl FnMut(&HirExpr)) {
        let roots = self
            .params
            .iter()
            .filter_map(|p| p.refinement.as_ref())
            .chain(&self.requires)
            .chain(&self.ensures)
            .chain(&self.decreases)
            .chain(&self.ret_refinement)
            .map(Node::Expr)
            .chain(self.body.iter().map(Node::Stmt))
            .collect();
        proof_expressions(roots, visit);
    }
}

impl crate::HirDrop {
    pub fn visit_proof_expressions(&self, visit: impl FnMut(&HirExpr)) {
        proof_expressions(self.body.iter().map(Node::Stmt).collect(), visit);
    }
}
