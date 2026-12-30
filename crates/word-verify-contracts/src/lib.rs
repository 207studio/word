mod contract_ty;
pub mod iface;
mod model;
pub mod old;
pub mod privacy;
#[cfg(test)]
mod tests;

use iface::subst_type as subst_inv_ty;
use std::collections::HashMap;
use std::sync::Arc;
use word_ast::ast::*;
use word_hir::{DefId, DefKind, HirProgram};

pub fn requirements(clauses: &[Expr]) -> impl Iterator<Item = &Expr> {
    let mut stack = Vec::new();
    let mut ordered = Vec::new();
    let mut equations = Vec::new();
    let mut products = Vec::new();
    let mut guarded = Vec::new();
    let mut pending = Vec::new();
    for clause in clauses {
        stack.push(clause);
        let mut sequential = false;
        while let Some(expr) = stack.pop() {
            if let ExprKind::BinOp(BinOp::And, left, right) = &expr.kind {
                stack.push(right);
                stack.push(left);
                continue;
            }
            if sequential {
                guarded.push(expr);
                continue;
            }
            let mut product = false;
            pending.push(expr);
            while let Some(part) = pending.pop() {
                match part.kind {
                    ExprKind::BinOp(BinOp::Mul, ..) => product = true,
                    ExprKind::Index(..)
                    | ExprKind::Call { .. }
                    | ExprKind::Quantifier { .. }
                    | ExprKind::BinOp(
                        BinOp::Div
                        | BinOp::Mod
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor,
                        ..,
                    ) => {
                        sequential = true;
                        pending.clear();
                        break;
                    }
                    _ => {}
                }
                contract_child_exprs(part, &mut pending);
            }
            if sequential {
                guarded.push(expr);
            } else if !product {
                ordered.push(expr);
            } else if matches!(expr.kind, ExprKind::BinOp(BinOp::Eq, ..)) {
                equations.push(expr);
            } else {
                products.push(expr);
            }
        }
    }
    ordered
        .into_iter()
        .chain(equations)
        .chain(products)
        .chain(guarded)
}

pub fn quantified_upper_bound(clauses: &[Expr], base: &Expr, bound: &str) -> Option<i64> {
    let path = field_path(base)?;
    requirements(clauses)
        .filter_map(|clause| {
            let ExprKind::Quantifier {
                forall: true,
                binder,
                lower,
                upper,
                inclusive: false,
                body,
            } = &clause.kind
            else {
                return None;
            };
            let same_bound = match &upper.kind {
                ExprKind::Var(v) => v == bound,
                ExprKind::Int(n) => bound.parse::<i64>() == Ok(*n),
                _ => false,
            };
            if lower.pattern_integer() != Some(0) || !same_bound {
                return None;
            }
            requirements(std::slice::from_ref(body.as_ref()))
                .filter_map(|term| {
                    let (read, limit) = match &term.kind {
                        ExprKind::BinOp(BinOp::Le, a, b) | ExprKind::BinOp(BinOp::Ge, b, a) => {
                            (a, b)
                        }
                        _ => return None,
                    };
                    let ExprKind::Index(xs, i) = &read.kind else {
                        return None;
                    };
                    if field_path(xs)? != path
                        || !matches!(&i.kind, ExprKind::Var(v) if v == binder)
                    {
                        return None;
                    }
                    i64::try_from(limit.pattern_integer()?).ok()
                })
                .min()
        })
        .min()
}

pub fn free_predicates(expr: &Expr) -> Vec<&Expr> {
    if !expr.has_range() {
        return vec![expr];
    }
    if let ExprKind::BinOp(BinOp::And, left, right) = &expr.kind {
        if expr.range_spec().is_none() {
            let mut parts = free_predicates(left);
            parts.extend(free_predicates(right));
            return parts;
        }
    }
    Vec::new()
}

pub type Bindings = HashMap<String, Type>;
pub type ItemIssue = (&'static str, String, String, Span, String);

pub struct ContractIssue {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
    pub contract: Option<String>,
    pub hint: String,
}

#[derive(Clone)]
pub enum Signature<'a> {
    Declared(&'a FnDecl),
    Generated(Arc<FnDecl>),
}

impl std::ops::Deref for Signature<'_> {
    type Target = FnDecl;

    fn deref(&self) -> &FnDecl {
        match self {
            Self::Declared(f) => f,
            Self::Generated(f) => f,
        }
    }
}

pub struct ContractIndex<'p> {
    program: &'p Program,
    structs: HashMap<DefId, &'p StructDecl>,
    enums: HashMap<DefId, &'p EnumDecl>,
    sigs: HashMap<DefId, Signature<'p>>,
    ifaces: HashMap<DefId, &'p IfaceDecl>,
}

pub fn prepare<'p>(
    hir: &HirProgram,
    program: &'p Program,
) -> Result<ContractIndex<'p>, word_hir::HirError> {
    hir.validate_structure(program)?;
    Ok(ContractIndex {
        program,
        structs: hir
            .structs
            .iter()
            .zip(&program.structs)
            .map(|(h, d)| (h.def, d))
            .collect(),
        enums: hir
            .enums
            .iter()
            .take(hir.program_enum_count)
            .zip(&program.enums)
            .map(|(h, d)| (h.def, d))
            .collect(),
        sigs: hir
            .fns
            .iter()
            .zip(&program.functions)
            .map(|(h, d)| (h.def_id, Signature::Declared(d)))
            .collect(),
        ifaces: hir
            .ifaces
            .iter()
            .zip(&program.ifaces)
            .map(|(h, d)| (h.def, d))
            .collect(),
    })
}

impl<'p> ContractIndex<'p> {
    pub fn with_externs(
        mut self,
        hir: &HirProgram,
        externs: impl IntoIterator<Item = Arc<FnDecl>>,
    ) -> Self {
        self.sigs.extend(
            hir.externs
                .iter()
                .zip(externs)
                .map(|(h, f)| (h.def, Signature::Generated(f))),
        );
        self
    }

    pub fn signature(&self, id: DefId) -> Option<Signature<'p>> {
        self.sigs.get(&id).cloned()
    }

    pub fn bind<'s>(&'s self, hir: &'s HirProgram) -> Contracts<'s, 'p> {
        Contracts { index: self, hir }
    }
}

#[derive(Clone, Copy)]
pub struct Contracts<'s, 'p> {
    index: &'s ContractIndex<'p>,
    hir: &'s HirProgram,
}

impl<'p> Contracts<'_, 'p> {
    fn struct_decl(&self, owner: &str, name: &str) -> Option<&'p StructDecl> {
        let id = self.hir.defs.lookup(DefKind::Struct, owner, name)?;
        self.index.structs.get(&id).copied()
    }

    fn enum_decl(&self, owner: &str, name: &str) -> Option<&'p EnumDecl> {
        let id = self.hir.defs.lookup(DefKind::Enum, owner, name)?;
        self.index.enums.get(&id).copied()
    }

    fn sig_named(&self, owner: &str, name: &str) -> Option<Signature<'p>> {
        self.index.signature(self.hir.defs.lookup_fn(owner, name)?)
    }

    pub fn function(&self, owner: &str, name: &str) -> Option<&'p FnDecl> {
        match self.sig_named(owner, name)? {
            Signature::Declared(f) => Some(f),
            Signature::Generated(_) => None,
        }
    }
}

pub fn field_path(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::FieldAccess(base, field) => {
            let mut p = field_path(base)?;
            p.push('.');
            p.push_str(field);
            Some(p)
        }
        _ => None,
    }
}

fn build_field_access_expr(
    target: &str,
    index: Option<&Expr>,
    fields: &[String],
    span: Span,
) -> Expr {
    let mut e = Expr {
        kind: ExprKind::Var(target.to_string()),
        span,
    };
    if let Some(index) = index {
        e = Expr {
            kind: ExprKind::Index(Box::new(e), Box::new(index.clone())),
            span,
        };
    }
    for fld in fields {
        e = Expr {
            kind: ExprKind::FieldAccess(Box::new(e), fld.clone()),
            span,
        };
    }
    e
}

fn unify_inv_ty(pat: &Type, actual: &Type, map: &mut HashMap<String, Type>) {
    match (pat, actual) {
        (Type::TypeParam(tp), _) => {
            map.entry(tp.clone()).or_insert_with(|| actual.clone());
        }
        (Type::Slice(a), Type::Slice(b))
        | (Type::Array(a, _), Type::Array(b, _))
        | (Type::NamedArray(a, _), Type::NamedArray(b, _)) => unify_inv_ty(a, b, map),
        (
            Type::Generic {
                name: pa,
                args: pargs,
            },
            Type::Generic {
                name: aa,
                args: aargs,
            },
        ) if pa == aa && pargs.len() == aargs.len() => {
            for (p, a) in pargs.iter().zip(aargs.iter()) {
                unify_inv_ty(p, a, map);
            }
        }
        _ => {}
    }
}

pub fn contract_stmt_exprs<'b>(stmts: &'b [Stmt], out: &mut Vec<&'b Expr>) {
    for s in stmts {
        match &s.kind {
            StmtKind::GhostLet { value, .. } => out.push(value),
            StmtKind::Let {
                value, refinement, ..
            } => {
                out.push(value);
                if let Some(r) = refinement {
                    out.push(r);
                }
            }
            StmtKind::LetMatch {
                scrutinee,
                arms,
                refinement,
                ..
            } => {
                out.push(scrutinee);
                if let Some(r) = refinement {
                    out.push(r);
                }
                for a in arms {
                    if let Some(p) = &a.pattern {
                        out.push(p);
                    }
                    contract_stmt_exprs(&a.body, out);
                }
            }
            StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => out.push(value),
            StmtKind::PlaceAssign { target, value }
            | StmtKind::IndexAssign {
                index: target,
                value,
                ..
            } => out.extend([target, value]),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                out.push(cond);
                contract_stmt_exprs(then_body, out);
                contract_stmt_exprs(else_body, out);
            }
            StmtKind::Match { scrutinee, arms } => {
                out.push(scrutinee);
                for a in arms {
                    if let Some(p) = &a.pattern {
                        out.push(p);
                    }
                    contract_stmt_exprs(&a.body, out);
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                for inv in invariants {
                    out.push(inv);
                }
                if let Some(dec) = decreases {
                    out.push(dec);
                }
                contract_stmt_exprs(test_prefix, out);
                out.push(cond);
                contract_stmt_exprs(body, out);
            }
            StmtKind::Return(e) | StmtKind::Expr(e) => out.push(e),
            StmtKind::Continue
            | StmtKind::Break
            | StmtKind::Transition { .. }
            | StmtKind::Consume { .. } => {}
        }
    }
}

fn contract_child_exprs<'b>(expr: &'b Expr, out: &mut Vec<&'b Expr>) {
    match &expr.kind {
        ExprKind::Closure(closure) => match &closure.body {
            ClosureBody::Expr(body) => out.push(body),
            ClosureBody::Block(body) => contract_stmt_exprs(body, out),
        },
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            out.push(cond);
            contract_stmt_exprs(then_body, out);
            contract_stmt_exprs(else_body, out);
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            out.push(scrutinee);
            for a in arms {
                if let Some(p) = &a.pattern {
                    out.push(p);
                }
                contract_stmt_exprs(&a.body, out);
            }
        }
        ExprKind::Try(inner) => out.push(inner),
        ExprKind::MethodCall { receiver, args, .. } => {
            out.push(receiver);
            out.extend(args.iter());
        }
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => out.extend([lower.as_ref(), upper.as_ref(), body.as_ref()]),
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => out.extend([l.as_ref(), r.as_ref()]),
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => out.push(x),
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => out.extend(args),
        ExprKind::StructLit { fields, .. } => out.extend(fields.iter().map(|(_, e)| e)),
        ExprKind::EnumVariant { payload, .. } => out.extend(payload.as_deref()),
        ExprKind::Int(_)
        | ExprKind::RefSubject(_)
        | ExprKind::SpecInt(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
    }
}

fn calls_in(mut stack: Vec<&Expr>) -> impl Iterator<Item = &str> {
    std::iter::from_fn(move || {
        while let Some(e) = stack.pop() {
            contract_child_exprs(e, &mut stack);
            if let ExprKind::Call { callee, .. } = &e.kind {
                return Some(callee.as_str());
            }
        }
        None
    })
}

pub fn recursive_postcondition(f: &FnDecl) -> bool {
    calls_in(f.ensures.iter().collect()).any(|name| {
        name == f.name
            || name
                .strip_prefix(&f.crate_name)
                .and_then(|n| n.strip_prefix("::"))
                == Some(&f.name)
    })
}

pub fn specification_callees(program: &Program) -> std::collections::BTreeSet<String> {
    let mut roots = Vec::new();
    for f in &program.functions {
        roots.extend(&f.requires);
        roots.extend(&f.ensures);
        roots.extend(&f.ret_refinement);
        roots.extend(&f.decreases);
        roots.extend(f.params.iter().filter_map(|p| p.refinement.as_ref()));
        if f.is_proof() {
            contract_stmt_exprs(&f.body, &mut roots);
        } else {
            let mut stmts: Vec<_> = f.body.iter().collect();
            while let Some(stmt) = stmts.pop() {
                match &stmt.kind {
                    StmtKind::Let { refinement, .. } => roots.extend(refinement),
                    StmtKind::LetMatch {
                        refinement, arms, ..
                    } => {
                        roots.extend(refinement);
                        stmts.extend(arms.iter().flat_map(|a| &a.body));
                    }
                    StmtKind::Match { arms, .. } => stmts.extend(arms.iter().flat_map(|a| &a.body)),
                    StmtKind::While {
                        test_prefix,
                        invariants,
                        decreases,
                        body,
                        ..
                    } => {
                        roots.extend(invariants);
                        roots.extend(decreases);
                        stmts.extend(test_prefix);
                        stmts.extend(body);
                    }
                    StmtKind::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        stmts.extend(then_body);
                        stmts.extend(else_body);
                    }
                    StmtKind::GhostLet { value, .. } => roots.push(value),
                    StmtKind::Expr(e) if matches!(&e.kind,ExprKind::Call{callee,..} if callee=="assert") => {
                        roots.push(e)
                    }
                    _ => {}
                }
            }
        }
    }
    for f in &program.extern_fns {
        roots.extend(&f.requires);
        roots.extend(&f.ensures);
        roots.extend(f.params.iter().filter_map(|p| p.refinement.as_ref()));
    }
    for s in &program.structs {
        roots.extend(&s.invariants);
        roots.extend(s.field_ranges.iter().flatten());
        roots.extend(s.models.iter().map(|m| &m.expr));
    }
    for m in program.ifaces.iter().flat_map(|i| &i.methods) {
        roots.extend(&m.requires);
        roots.extend(&m.ensures);
        roots.extend(&m.ret_refinement);
        roots.extend(&m.decreases);
        roots.extend(m.params.iter().filter_map(|p| p.refinement.as_ref()));
    }
    calls_in(roots)
        .map(|name| name.rsplit("::").next().unwrap_or(name).to_owned())
        .collect()
}
