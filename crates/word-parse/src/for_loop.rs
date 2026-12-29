use word_ast::ast::*;
use word_ast::ExpansionRole::{self, *};

use crate::copy::{copy_block, copy_expr};

pub(crate) const MAX_LOWERED_DEPTH: usize = 80;

pub(crate) struct ForLoop {
    pub(crate) var: String,
    pub(crate) var_span: Span,
    pub(crate) invariants: Vec<Expr>,
    pub(crate) body: Vec<Stmt>,
    pub(crate) id: usize,
    pub(crate) enclosing: usize,
    pub(crate) span: Span,
}

enum Node<'a> {
    Block(&'a [Stmt]),
    Expr(&'a Expr),
}

enum NodeMut<'a> {
    Block(&'a mut Vec<Stmt>),
    Tail(&'a mut [Stmt]),
    Arm(&'a mut MatchArm),
    Expr(&'a mut Expr),
    Refinement(&'a mut Expr, RefinementKind),
}

#[derive(Default)]
struct Breaks {
    any: bool,
    in_value: bool,
    continues: bool,
}

fn expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn var(name: &str, span: Span) -> Expr {
    expr(ExprKind::Var(name.to_string()), span)
}

fn int(n: i64, span: Span) -> Expr {
    expr(ExprKind::Int(n), span)
}

fn bin(op: BinOp, l: Expr, r: Expr, span: Span) -> Expr {
    expr(ExprKind::BinOp(op, Box::new(l), Box::new(r)), span)
}

fn not(e: Expr, span: Span) -> Expr {
    expr(ExprKind::UnOp(UnOp::Not, Box::new(e)), span)
}

fn bind(name: &str, ty: Type, value: Expr, span: Span) -> Stmt {
    Stmt {
        kind: StmtKind::Let {
            name: name.to_string(),
            ownership: Ownership::Copy,
            ty,
            refinement: None,
            value,
        },
        span,
    }
}

fn assign(name: &str, value: Expr, span: Span) -> Stmt {
    Stmt {
        kind: StmtKind::Assign {
            name: name.to_string(),
            value,
        },
        span,
    }
}

fn when(cond: Expr, then_body: Vec<Stmt>, span: Span) -> Stmt {
    Stmt {
        kind: StmtKind::If {
            cond,
            then_body,
            else_body: Vec::new(),
        },
        span,
    }
}

fn push_operands<'a>(e: &'a Expr, out: &mut Vec<Node<'a>>) {
    match &e.kind {
        ExprKind::Closure(_) => {}
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => out.extend([Node::Expr(lower), Node::Expr(upper), Node::Expr(body)]),
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            out.extend([Node::Expr(l), Node::Expr(r)])
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => out.push(Node::Expr(x)),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            out.extend(args.iter().map(Node::Expr))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            out.push(Node::Expr(receiver));
            out.extend(args.iter().map(Node::Expr));
        }
        ExprKind::StructLit { fields, .. } => out.extend(fields.iter().map(|(_, v)| Node::Expr(v))),
        ExprKind::EnumVariant { payload, .. } => out.extend(payload.iter().map(|p| Node::Expr(p))),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            out.extend([
                Node::Expr(cond),
                Node::Block(then_body),
                Node::Block(else_body),
            ]);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            out.push(Node::Expr(scrutinee));
            out.extend(arms.iter().map(|a| Node::Block(&a.body)));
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
    }
}

fn find_breaks(body: &[Stmt]) -> Breaks {
    let mut found = Breaks::default();
    let mut stack = vec![(Node::Block(body), false)];
    let mut operands = Vec::new();
    while let Some((node, in_value)) = stack.pop() {
        let stmts = match node {
            Node::Block(stmts) => stmts,
            Node::Expr(e) => {
                push_operands(e, &mut operands);
                stack.extend(operands.drain(..).map(|n| (n, true)));
                continue;
            }
        };
        for s in stmts {
            match &s.kind {
                StmtKind::Break => {
                    found.any = true;
                    found.in_value |= in_value;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => stack.extend([
                    (Node::Expr(cond), true),
                    (Node::Block(then_body), in_value),
                    (Node::Block(else_body), in_value),
                ]),
                StmtKind::Match { scrutinee, arms } => {
                    stack.push((Node::Expr(scrutinee), true));
                    stack.extend(arms.iter().map(|a| (Node::Block(&a.body), in_value)));
                }
                StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    stack.push((Node::Expr(scrutinee), true));
                    stack.extend(arms.iter().map(|a| (Node::Block(&a.body), true)));
                }
                StmtKind::GhostLet { value, .. }
                | StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => stack.push((Node::Expr(value), true)),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    stack.extend([(Node::Expr(index), true), (Node::Expr(value), true)]);
                }
                StmtKind::Continue => found.continues = true,
                StmtKind::While { .. } | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {
                }
            }
        }
    }
    found
}

fn height(body: &[Stmt]) -> usize {
    let mut deepest = 0;
    let mut stack = vec![(body, 1)];
    while let Some((stmts, level)) = stack.pop() {
        deepest = deepest.max(level);
        for s in stmts {
            match &s.kind {
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    stack.extend([
                        (then_body.as_slice(), level + 1),
                        (else_body.as_slice(), level + 1),
                    ]);
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => stack.extend([
                    (test_prefix.as_slice(), level + 1),
                    (body.as_slice(), level + 1),
                ]),
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    stack.extend(arms.iter().map(|a| (a.body.as_slice(), level + 1)));
                }
                _ => {}
            }
        }
    }
    deepest
}

fn push_operands_mut<'a>(e: &'a mut Expr, out: &mut Vec<NodeMut<'a>>, substituting: Option<&str>) {
    match &mut e.kind {
        ExprKind::Closure(closure) => match &mut closure.body {
            ClosureBody::Expr(body) => out.push(NodeMut::Expr(body)),
            ClosureBody::Block(body) => out.push(NodeMut::Block(body)),
        },
        ExprKind::Quantifier {
            lower,
            upper,
            body,
            binder,
            ..
        } => {
            out.extend([NodeMut::Expr(lower), NodeMut::Expr(upper)]);
            if substituting != Some(binder) {
                out.push(NodeMut::Expr(body));
            }
        }
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
            out.extend([NodeMut::Expr(l), NodeMut::Expr(r)])
        }
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::Try(x)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => out.push(NodeMut::Expr(x)),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            out.extend(args.iter_mut().map(NodeMut::Expr))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            out.push(NodeMut::Expr(receiver));
            out.extend(args.iter_mut().map(NodeMut::Expr));
        }
        ExprKind::StructLit { fields, .. } => {
            out.extend(fields.iter_mut().map(|(_, v)| NodeMut::Expr(v)))
        }
        ExprKind::EnumVariant { payload, .. } => {
            out.extend(payload.iter_mut().map(|p| NodeMut::Expr(p)))
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            out.extend([
                NodeMut::Expr(cond),
                NodeMut::Block(then_body),
                NodeMut::Block(else_body),
            ]);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            out.push(NodeMut::Expr(scrutinee));
            out.extend(arms.iter_mut().map(NodeMut::Arm));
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
    }
}

fn retarget(place: &mut String, name: &str, to: &Expr) {
    if let ExprKind::Var(new) = &to.kind {
        if place == name
            || place
                .strip_prefix(name)
                .is_some_and(|path| path.starts_with('.'))
        {
            place.replace_range(..name.len(), new);
        }
    }
}

pub(crate) fn rename_payload(
    body: &mut [Stmt],
    guard: Option<&mut Expr>,
    name: &str,
    new: &str,
    span: Span,
) {
    let to = var(new, span);
    substitute(NodeMut::Tail(body), name, &to);
    if let Some(guard) = guard {
        substitute(NodeMut::Expr(guard), name, &to);
    }
}

fn substitute(root: NodeMut, name: &str, to: &Expr) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        let stmts = match node {
            NodeMut::Expr(e) => {
                if e.range_spec()
                    .is_some_and(|r| r.subject == Subject::AliasParam)
                {
                    continue;
                }
                if matches!(&e.kind, ExprKind::Closure(c) if c.params.iter().any(|p| p.name == name))
                {
                    continue;
                }
                if let ExprKind::Call { callee, .. } = &mut e.kind {
                    retarget(callee, name, to);
                }
                if matches!(&e.kind, ExprKind::Var(v) if v == name) {
                    e.kind = to.kind.clone();
                } else {
                    push_operands_mut(e, &mut stack, Some(name));
                }
                continue;
            }
            NodeMut::Refinement(e, wanted) => {
                if e.range_spec().is_some() {
                    if wanted == RefinementKind::Range {
                        stack.push(NodeMut::Expr(e));
                    }
                } else if !matches!(e.kind, ExprKind::BinOp(BinOp::And, _, _)) {
                    if wanted == RefinementKind::Predicate {
                        stack.push(NodeMut::Expr(e));
                    }
                } else if let ExprKind::BinOp(_, l, r) = &mut e.kind {
                    stack.extend([
                        NodeMut::Refinement(l, wanted),
                        NodeMut::Refinement(r, wanted),
                    ]);
                }
                continue;
            }
            NodeMut::Arm(arm) => {
                if arm.pattern.as_ref().is_some_and(|pat| {
                    pat.pattern_bindings()
                        .iter()
                        .any(|(bound, _)| *bound == name)
                }) {
                    continue;
                }
                stack.extend(arm.pattern.iter_mut().map(NodeMut::Expr));
                if arm.binding.as_deref() == Some(name) {
                    continue;
                }
                arm.body.as_mut_slice()
            }
            NodeMut::Block(stmts) => stmts.as_mut_slice(),
            NodeMut::Tail(stmts) => stmts,
        };
        for s in stmts {
            let rebinds = binds(s, name);
            let refinement_node = |r| {
                if rebinds || name == "v" {
                    NodeMut::Refinement(r, RefinementKind::Range)
                } else {
                    NodeMut::Expr(r)
                }
            };
            match &mut s.kind {
                StmtKind::GhostLet {
                    name: place,
                    value,
                    update,
                    ..
                } => {
                    if *update {
                        retarget(place, name, to);
                    }
                    stack.push(NodeMut::Expr(value));
                }
                StmtKind::Let {
                    value, refinement, ..
                } => {
                    stack.push(NodeMut::Expr(value));
                    stack.extend(refinement.iter_mut().map(refinement_node));
                }
                StmtKind::LetMatch {
                    scrutinee,
                    arms,
                    refinement,
                    ..
                } => {
                    stack.push(NodeMut::Expr(scrutinee));
                    stack.extend(arms.iter_mut().map(NodeMut::Arm));
                    stack.extend(refinement.iter_mut().map(refinement_node));
                }
                StmtKind::Match { scrutinee, arms } => {
                    stack.push(NodeMut::Expr(scrutinee));
                    stack.extend(arms.iter_mut().map(NodeMut::Arm));
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.extend([
                        NodeMut::Expr(cond),
                        NodeMut::Block(then_body),
                        NodeMut::Block(else_body),
                    ]);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    stack.extend(
                        std::iter::once(cond)
                            .chain(invariants)
                            .chain(decreases)
                            .map(NodeMut::Expr),
                    );
                    stack.extend([NodeMut::Block(test_prefix), NodeMut::Block(body)]);
                }
                StmtKind::Assign { name: place, value }
                | StmtKind::FieldAssign {
                    target: place,
                    value,
                    ..
                } => {
                    retarget(place, name, to);
                    stack.push(NodeMut::Expr(value));
                }
                StmtKind::PlaceAssign { target, value } => {
                    stack.extend([NodeMut::Expr(target), NodeMut::Expr(value)]);
                }
                StmtKind::IndexAssign {
                    array,
                    fields: _,
                    index,
                    value,
                } => {
                    retarget(array, name, to);
                    stack.extend([NodeMut::Expr(index), NodeMut::Expr(value)]);
                }
                StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                    retarget(var, name, to)
                }
                StmtKind::Return(value) | StmtKind::Expr(value) => stack.push(NodeMut::Expr(value)),
                StmtKind::Break | StmtKind::Continue => {}
            }
            if rebinds {
                break;
            }
        }
    }
}

fn binds(s: &Stmt, name: &str) -> bool {
    matches!(&s.kind, StmtKind::GhostLet { name: bound, update: false, .. } | StmtKind::Let { name: bound, .. } | StmtKind::LetMatch { name: bound, .. } if bound == name)
}

fn separate_shadows(body: &mut [Stmt], name: &str, span: Span) {
    let inner = format!("{name}~0");
    let inner_ref = var(&inner, span);
    let mut rest = body;
    while let Some(at) = rest.iter().position(|s| binds(s, name)) {
        let (head, tail) = rest.split_at_mut(at + 1);
        if let StmtKind::GhostLet { name: bound, .. } = &mut head[at].kind {
            bound.clone_from(&inner);
        } else if let StmtKind::Let {
            name: bound,
            refinement,
            ..
        }
        | StmtKind::LetMatch {
            name: bound,
            refinement,
            ..
        } = &mut head[at].kind
        {
            bound.clone_from(&inner);
            if let (Some(r), true) = (refinement, name != "v") {
                substitute(
                    NodeMut::Refinement(r, RefinementKind::Predicate),
                    name,
                    &inner_ref,
                );
            }
        }
        substitute(NodeMut::Tail(tail), name, &inner_ref);
        rest = tail;
    }
}

fn assigns(body: &[Stmt], name: &str) -> bool {
    let mut stack = vec![Node::Block(body)];
    while let Some(node) = stack.pop() {
        let stmts = match node {
            Node::Block(stmts) => stmts,
            Node::Expr(e) => {
                push_operands(e, &mut stack);
                continue;
            }
        };
        for s in stmts {
            match &s.kind {
                StmtKind::Assign { name: place, value } => {
                    if place == name {
                        return true;
                    }
                    stack.push(Node::Expr(value));
                }
                StmtKind::GhostLet { value, .. }
                | StmtKind::Let { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => stack.push(Node::Expr(value)),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    stack.extend([Node::Expr(index), Node::Expr(value)])
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.extend([
                        Node::Expr(cond),
                        Node::Block(then_body),
                        Node::Block(else_body),
                    ]);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => stack.extend([
                    Node::Block(test_prefix),
                    Node::Expr(cond),
                    Node::Block(body),
                ]),
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    stack.push(Node::Expr(scrutinee));
                    stack.extend(arms.iter().map(|a| Node::Block(&a.body)));
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
            if binds(s, name) {
                break;
            }
        }
    }
    false
}

fn mentions(e: &Expr, name: &str) -> bool {
    let mut stack = vec![Node::Expr(e)];
    while let Some(node) = stack.pop() {
        match node {
            Node::Expr(e) if matches!(&e.kind, ExprKind::Var(v) if v == name) => return true,
            Node::Expr(e) => push_operands(e, &mut stack),
            Node::Block(_) => return true,
        }
    }
    false
}

fn is_linear(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Var(_) => {}
            ExprKind::UnOp(_, x) => stack.push(x),
            ExprKind::BinOp(
                BinOp::And
                | BinOp::Or
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Add
                | BinOp::Sub,
                l,
                r,
            ) => stack.extend([&**l, &**r]),
            ExprKind::BinOp(BinOp::Mul, l, r) if matches!(l.kind, ExprKind::Int(_)) => {
                stack.push(r)
            }
            ExprKind::BinOp(BinOp::Mul, l, r) if matches!(r.kind, ExprKind::Int(_)) => {
                stack.push(l)
            }
            _ => return false,
        }
    }
    true
}

fn conjuncts(e: Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match cur.kind {
            ExprKind::BinOp(BinOp::And, l, r) => stack.extend([*r, *l]),
            _ => out.push(cur),
        }
    }
    out
}

fn advance_before_continue(body: &mut Vec<Stmt>, step: &[Stmt]) {
    let mut stack = vec![NodeMut::Block(body)];
    while let Some(node) = stack.pop() {
        let block = match node {
            NodeMut::Block(block) => block,
            NodeMut::Arm(arm) => &mut arm.body,
            NodeMut::Expr(e) => {
                if !matches!(e.kind, ExprKind::Closure(_)) {
                    push_operands_mut(e, &mut stack, None);
                }
                continue;
            }
            NodeMut::Tail(_) | NodeMut::Refinement(..) => unreachable!(),
        };
        if block.iter().any(|s| matches!(s.kind, StmtKind::Continue)) {
            for s in std::mem::take(block) {
                if matches!(s.kind, StmtKind::Continue) {
                    block.extend(copy_block(step));
                }
                block.push(s);
            }
        }
        for s in block {
            match &mut s.kind {
                StmtKind::GhostLet { value, .. }
                | StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => stack.push(NodeMut::Expr(value)),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    stack.extend([NodeMut::Expr(index), NodeMut::Expr(value)])
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => stack.extend([
                    NodeMut::Expr(cond),
                    NodeMut::Block(then_body),
                    NodeMut::Block(else_body),
                ]),
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    stack.push(NodeMut::Expr(scrutinee));
                    stack.extend(arms.iter_mut().map(NodeMut::Arm));
                }
                StmtKind::While { .. }
                | StmtKind::Continue
                | StmtKind::Break
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
    }
}

fn guard_breaks(
    stmts: Vec<Stmt>,
    broke: &str,
    budget: usize,
    rewrites: &mut impl FnMut(Span, ExpansionRole),
) -> Option<Vec<Stmt>> {
    let mut segments = vec![Vec::new()];
    let mut stmts = stmts.into_iter().peekable();
    while let Some(mut s) = stmts.next() {
        let mut splits = false;
        match &mut s.kind {
            StmtKind::Break => {
                rewrites(s.span, ForBreakAssign);
                segments.last_mut()?.push(assign(
                    broke,
                    expr(ExprKind::Bool(true), s.span),
                    s.span,
                ));
                break;
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                for branch in [then_body, else_body] {
                    if find_breaks(branch).any {
                        *branch = guard_breaks(std::mem::take(branch), broke, budget, rewrites)?;
                        splits = true;
                    }
                }
            }
            StmtKind::Match { arms, .. } => {
                for arm in arms {
                    if find_breaks(&arm.body).any {
                        arm.body =
                            guard_breaks(std::mem::take(&mut arm.body), broke, budget, rewrites)?;
                        splits = true;
                    }
                }
            }
            _ => {}
        }
        segments.last_mut()?.push(s);
        if splits && stmts.peek().is_some() {
            if segments.len() > budget {
                return None;
            }
            segments.push(Vec::new());
        }
    }
    let mut tail = segments.pop()?;
    while let Some(mut segment) = segments.pop() {
        let span = tail[0].span;
        rewrites(span, ForBreakGuard);
        segment.push(when(not(var(broke, span), span), tail, span));
        tail = segment;
    }
    Some(tail)
}

fn one_shot(
    body: Vec<Stmt>,
    user_invariants: &[Expr],
    saved: Option<&str>,
    hi: &Expr,
    broke: &str,
    f: &ForLoop,
) -> Vec<Stmt> {
    let span = f.span;
    let at = saved.unwrap_or(&f.var);
    let peel = format!("__for_peel_{}", f.id);
    let peel_is = |op, n| bin(op, var(&peel, span), int(n, span), span);
    let mut invariants = vec![peel_is(BinOp::Ge, 0), peel_is(BinOp::Le, 1)];
    let next = bin(BinOp::Add, var(at, span), int(1, span), span);
    for mut c in user_invariants.iter().map(copy_expr).flat_map(conjuncts) {
        if saved.is_some() {
            substitute(NodeMut::Expr(&mut c), &f.var, &var(at, span));
        }
        if !mentions(&c, at) {
            invariants.push(c);
            continue;
        }
        let c_span = c.span;
        if is_linear(&c) {
            let mut after = copy_expr(&c);
            substitute(NodeMut::Expr(&mut after), at, &next);
            let last = bin(BinOp::Ge, var(at, c_span), hi.clone(), c_span);
            let left = bin(BinOp::Or, var(broke, c_span), last, c_span);
            invariants.push(bin(BinOp::Or, left, after, c_span));
        }
        invariants.push(bin(BinOp::Or, peel_is(BinOp::Eq, 0), c, c_span));
    }
    let mut once = vec![assign(&peel, int(0, span), span)];
    once.extend(saved.map(|saved| assign(&f.var, var(saved, span), span)));
    once.extend(body);
    once.push(assign(broke, expr(ExprKind::Bool(false), span), span));
    vec![
        assign(broke, expr(ExprKind::Bool(true), span), span),
        bind(&peel, Type::I64, int(1, span), span),
        Stmt {
            kind: StmtKind::While {
                test_prefix: Vec::new(),
                cond: peel_is(BinOp::Gt, 0),
                invariants,
                decreases: Some(var(&peel, span)),
                body: once,
            },
            span,
        },
    ]
}

pub(crate) fn lower_items(
    mut f: ForLoop,
    source: Expr,
    second: Option<(String, Span)>,
    tracking: Option<&mut crate::origins::Tracking>,
) -> Vec<Stmt> {
    let span = f.span;
    let items = format!("__for_items_{}", f.id);
    let cursor = format!("__for_index_{}", f.id);
    let mut scope = Vec::new();
    let source = if matches!(
        source.kind,
        ExprKind::Var(_) | ExprKind::FieldAccess(_, _) | ExprKind::Index(_, _)
    ) {
        source
    } else {
        let temp = format!("__for_source_{}", f.id);
        scope.push(bind(&temp, Type::Infer, source, span));
        var(&temp, span)
    };
    let collection = expr(
        ExprKind::MethodCall {
            receiver: Box::new(source),
            method: "__for_items".into(),
            args: Vec::new(),
            type_args: Vec::new(),
        },
        span,
    );
    scope.push(Stmt {
        kind: StmtKind::Let {
            name: items.clone(),
            ty: Type::Infer,
            ownership: Ownership::View,
            refinement: None,
            value: collection,
        },
        span,
    });
    let length = expr(
        ExprKind::MethodCall {
            receiver: Box::new(var(&items, span)),
            method: "len".into(),
            args: Vec::new(),
            type_args: Vec::new(),
        },
        span,
    );
    let item = |name: &str, at, method: &str| {
        let value = expr(
            ExprKind::MethodCall {
                receiver: Box::new(var(&items, span)),
                method: method.into(),
                args: vec![var(&cursor, span)],
                type_args: Vec::new(),
            },
            at,
        );
        bind(name, Type::Infer, value, at)
    };
    if let Some((name, at)) = second {
        if name != "_" {
            f.body.insert(0, item(&name, at, "__for_val"));
        }
        if f.var != "_" {
            f.body.insert(0, item(&f.var, f.var_span, "__for_key"));
        }
    } else {
        f.body.insert(0, item(&f.var, f.var_span, "__for_item"));
    }
    f.var = cursor;
    f.enclosing += 1;
    scope.extend(lower(f, int(0, span), length, false, tracking));
    vec![when(expr(ExprKind::Bool(true), span), scope, span)]
}

pub(crate) fn lower(
    mut f: ForLoop,
    lower: Expr,
    upper: Expr,
    inclusive: bool,
    mut tracking: Option<&mut crate::origins::Tracking>,
) -> Vec<Stmt> {
    let tracked = tracking.is_some();
    let mut generated = |role| {
        if let Some(t) = &mut tracking {
            t.generate(role);
        }
    };
    let span = f.span;
    let [lo, hi, broke] = ["lo", "hi", "broke"].map(|part| format!("__for_{}_{}", part, f.id));
    let breaks = find_breaks(&f.body);
    let at = if breaks.continues {
        format!("__for_cursor_{}", f.id)
    } else {
        f.var.clone()
    };
    let [lo_ref, hi_ref, at_ref] = [&lo, &hi, &at].map(|name| var(name, span));
    let compare = |op, l: &Expr, r: &Expr| bin(op, l.clone(), r.clone(), span);

    let mut rewrites = Vec::new();
    let mut user_invariants = std::mem::take(&mut f.invariants);
    let mut invariants = vec![
        compare(BinOp::Ge, &at_ref, &lo_ref),
        compare(BinOp::Le, &at_ref, &hi_ref),
    ];
    generated(ForBinding);
    let mut prelude = vec![bind(&at, Type::I64, lo_ref.clone(), f.var_span)];
    let mut body = std::mem::take(&mut f.body);
    if breaks.continues {
        for inv in &mut user_invariants {
            substitute(NodeMut::Expr(inv), &f.var, &at_ref);
        }
        body.insert(0, bind(&f.var, Type::I64, at_ref.clone(), f.var_span));
    } else {
        separate_shadows(&mut body, &at, f.var_span);
    }
    let saved =
        assigns(&body, &at).then(|| format!("__for_at_{}_{}", f.id, at.trim_start_matches('_')));

    let mut test = None;
    let (enter, cond) = if inclusive {
        let mut exit = compare(BinOp::Ge, &at_ref, &hi_ref);
        if breaks.any && !breaks.continues {
            generated(ForBreakFlag);
            prelude.insert(
                0,
                bind(&broke, Type::Bool, expr(ExprKind::Bool(false), span), span),
            );
            invariants.push(not(var(&broke, span), span));
            exit = bin(BinOp::Or, var(&broke, span), exit, span);
            let budget = MAX_LOWERED_DEPTH.saturating_sub(f.enclosing);
            let guarded = if breaks.in_value {
                None
            } else {
                guard_breaks(copy_block(&body), &broke, budget, &mut |span, role| {
                    if tracked {
                        rewrites.push((span, role));
                    }
                })
                .filter(|b| height(b) <= budget)
            };
            body = guarded.unwrap_or_else(|| {
                rewrites.clear();
                generated(ForPeelFlag);
                generated(ForPeelBinding);
                generated(ForPeelLoop);
                generated(ForPeelReset);
                if saved.is_some() {
                    generated(ForPeelRestore);
                }
                generated(ForPeelFinish);
                one_shot(
                    body,
                    &user_invariants,
                    saved.as_deref(),
                    &hi_ref,
                    &broke,
                    &f,
                )
            });
        }
        generated(ForExitGuard);
        generated(ForExitBreak);
        test = Some(when(
            exit,
            vec![Stmt {
                kind: StmtKind::Break,
                span,
            }],
            span,
        ));
        (BinOp::Le, expr(ExprKind::Bool(true), span))
    } else {
        (BinOp::Lt, compare(BinOp::Lt, &at_ref, &hi_ref))
    };
    if let Some(saved) = &saved {
        generated(ForSave);
        generated(ForRestore);
        body.insert(0, bind(saved, Type::I64, at_ref.clone(), f.var_span));
        body.push(assign(&at, var(saved, span), span));
    }
    let mut step: Vec<_> = test.into_iter().collect();
    generated(ForIncrement);
    step.push(assign(
        &at,
        bin(BinOp::Add, at_ref.clone(), int(1, span), span),
        span,
    ));
    if breaks.continues {
        advance_before_continue(&mut body, &step);
    }
    body.extend(step);
    invariants.append(&mut user_invariants);
    let enter = compare(enter, &lo_ref, &hi_ref);
    generated(ExpansionRole::ForLoop);
    prelude.push(Stmt {
        kind: StmtKind::While {
            test_prefix: Vec::new(),
            cond,
            invariants,
            decreases: Some(bin(BinOp::Sub, hi_ref, at_ref, span)),
            body,
        },
        span,
    });

    generated(ForLowerBound);
    generated(ForUpperBound);
    generated(ForGuard);
    if let Some(t) = tracking {
        for (span, role) in rewrites {
            t.rewrite(span, role);
        }
    }
    vec![
        bind(&lo, Type::I64, lower, span),
        bind(&hi, Type::I64, upper, span),
        when(enter, prelude, span),
    ]
}
