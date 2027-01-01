use super::replay::Problem;
use crate::scan::Scan;
use word_ast::{BinOp, Expr, ExprKind, Stmt, StmtKind, UnOp};
use word_parse::{lexer::TokenKind, Parser};

pub(super) fn brace(scan: &Scan, body: &[Stmt]) -> Option<usize> {
    let first = body.first()?.span;
    let pos = scan
        .tokens
        .partition_point(|t| (t.span.line, t.span.col) < (first.line, first.col))
        .checked_sub(1)?;
    (scan.tokens[pos].kind == TokenKind::LBrace).then_some(pos)
}

fn counter_bound(cond: &Expr) -> Option<(&str, &str)> {
    let (i, n) = match &cond.kind {
        ExprKind::BinOp(BinOp::Lt, i, n) => (i, n),
        ExprKind::UnOp(UnOp::Not, inner) => match &inner.kind {
            ExprKind::BinOp(BinOp::Ge, i, n) => (i, n),
            _ => return None,
        },
        _ => return None,
    };
    match (&i.kind, &n.kind) {
        (ExprKind::Var(i), ExprKind::Var(n)) if i != n => Some((i, n)),
        _ => None,
    }
}

fn increment(stmt: &Stmt) -> Option<(&str, &ExprKind)> {
    let StmtKind::Assign { name, value } = &stmt.kind else {
        return None;
    };
    let ExprKind::BinOp(BinOp::Add, lhs, rhs) = &value.kind else {
        return None;
    };
    matches!(&lhs.kind, ExprKind::Var(v) if v == name).then_some((name, &rhs.kind))
}

fn accumulator(scan: &Scan, stmt: &Stmt) -> Option<(usize, String)> {
    let StmtKind::While {
        cond,
        invariants,
        decreases,
        body,
        test_prefix,
    } = &stmt.kind
    else {
        return None;
    };
    if !invariants.is_empty() || !test_prefix.is_empty() {
        return None;
    }
    let (i, n) = counter_bound(cond)?;
    let [sum, step] = body.as_slice() else {
        return None;
    };
    let (s, ExprKind::Var(term)) = increment(sum)? else {
        return None;
    };
    let (counter, ExprKind::Int(1)) = increment(step)? else {
        return None;
    };
    if term != i || counter != i || s == i || s == n {
        return None;
    }
    let mut clause = format!("inv 0 <= {i} && {i} <= {n} && 0 <= {s} && {s} <= {i} * {n}");
    if decreases.is_none() {
        clause.push_str(&format!(" dec {n} - {i}"));
    }
    Some((brace(scan, body)?, clause))
}

pub(super) fn clauses(
    scan: &Scan,
    problems: &[Problem],
    matches: impl Fn(&str) -> bool,
) -> Vec<(usize, String)> {
    let Ok(program) = Parser::new(scan.tokens.clone()).parse_program_syntax() else {
        return Vec::new();
    };
    let mut proposals = Vec::new();
    for f in program.functions.iter().filter(|f| !f.is_proof()) {
        let has = |codes: &[&str]| {
            problems.iter().any(|p| {
                p.function == f.name && codes.contains(&p.code.as_str()) && matches(&p.file)
            })
        };
        if f.decreases.is_none() && has(&["E_RECURSION_NON_TOTAL"]) {
            if let Some(pos) = brace(scan, &f.body) {
                for param in f.params.iter().filter(|p| p.ty.is_integer()) {
                    proposals.push((pos, format!("dec {}", param.name)));
                }
            }
        }
        if has(&[
            "E_LOOP_NON_TOTAL",
            "E_INT_OVERFLOW",
            "E_POSTCOND_FAIL",
            "E_BOUNDS_UNPROVEN",
        ]) {
            proposals.extend(f.body.iter().filter_map(|stmt| accumulator(scan, stmt)));
        }
    }
    proposals
}
