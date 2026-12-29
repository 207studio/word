use word_ast::ast::Span;

use crate::hir::{
    HirCallTarget, HirExpr, HirExprKind, HirLocal, HirParam, HirProgram, HirStmt, HirStmtKind,
};
use crate::ty::HirTy;
use crate::typeck::is_unknown;
use crate::visit::{walk, Node};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HirCompleteness {
    pub fns: usize,
    pub stmts: usize,
    pub exprs: usize,
    pub locals: usize,
    pub calls: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HirIssueKind {
    OpaqueExpr,
    UnknownType,
    UnresolvedCall,
    BuildError,
}

#[derive(Debug, Clone)]
pub struct HirIssue {
    pub kind: HirIssueKind,
    pub owner_crate: String,
    pub function: String,
    pub span: Span,
    pub detail: String,
}

#[derive(Default)]
struct Scan {
    seen: HirCompleteness,
    issues: Vec<HirIssue>,
}

#[derive(Clone, Copy)]
struct Item<'a> {
    crate_name: &'a str,
    name: &'a str,
}

impl Scan {
    fn issue(&mut self, item: Item<'_>, kind: HirIssueKind, span: Span, detail: String) {
        self.issues.push(HirIssue {
            kind,
            owner_crate: item.crate_name.to_string(),
            function: item.name.to_string(),
            span,
            detail,
        });
    }

    fn ty(&mut self, item: Item<'_>, ty: &HirTy, span: Span, what: &str) {
        if is_unknown(ty) {
            let detail = format!("unknown type of {}: {:?}", what, ty);
            self.issue(item, HirIssueKind::UnknownType, span, detail);
        }
    }

    fn params(&mut self, item: Item<'_>, params: &[HirParam]) {
        for p in params {
            self.ty(item, &p.ty, p.span, &format!("parameter `{}`", p.name));
        }
    }

    fn locals(&mut self, item: Item<'_>, locals: &[HirLocal]) {
        self.seen.locals += locals.len();
        for l in locals {
            self.ty(item, &l.ty, l.span, &format!("local `{}`", l.name));
        }
    }

    fn tree<'a>(&mut self, item: Item<'_>, roots: impl IntoIterator<Item = Node<'a>>) {
        walk(roots, |node| match node {
            Node::Expr(e) => self.expr(item, e),
            Node::Stmt(s) => self.stmt(item, s),
        });
    }

    fn expr(&mut self, item: Item<'_>, e: &HirExpr) {
        self.seen.exprs += 1;
        self.ty(item, &e.ty, e.span, "expression");
        match &e.kind {
            HirExprKind::Try(_) => self.issue(
                item,
                HirIssueKind::BuildError,
                e.span,
                "unexpanded `?` in executable HIR".into(),
            ),
            HirExprKind::Opaque => {
                let detail = "opaque expression".to_string();
                self.issue(item, HirIssueKind::OpaqueExpr, e.span, detail);
            }
            HirExprKind::Cast(_, ty) => self.ty(item, ty, e.span, "cast target"),
            HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                self.call(item, target, e.span);
            }
            _ => {}
        }
    }

    fn call(&mut self, item: Item<'_>, target: &HirCallTarget, span: Span) {
        self.seen.calls += 1;
        let types = match target {
            HirCallTarget::Static(_) => return,
            HirCallTarget::Unresolved(name, types) => {
                let detail = format!("unresolved call `{}`", name);
                self.issue(item, HirIssueKind::UnresolvedCall, span, detail);
                types
            }
            HirCallTarget::Direct(_, types) | HirCallTarget::Intrinsic(_, _, types) => types,
            HirCallTarget::Iface { type_args, .. } => type_args,
        };
        for ty in types {
            self.ty(item, ty, span, "type argument");
        }
    }

    fn stmt(&mut self, item: Item<'_>, s: &HirStmt) {
        self.seen.stmts += 1;
        match &s.kind {
            HirStmtKind::GhostLet { ty, name, .. }
            | HirStmtKind::Let { ty, name, .. }
            | HirStmtKind::LetMatch { ty, name, .. } => {
                self.ty(item, ty, s.span, &format!("binding `{}`", name));
            }
            HirStmtKind::FieldAssign { field_ty, .. } => {
                self.ty(item, field_ty, s.span, "assigned field");
            }
            HirStmtKind::ElemStore { elem_ty, .. } => {
                self.ty(item, elem_ty, s.span, "stored element");
            }
            _ => {}
        }
        if let HirStmtKind::LetMatch { arms, .. } | HirStmtKind::Match { arms, .. } = &s.kind {
            for (name, _, ty) in arms.iter().filter_map(|a| a.binding.as_ref()) {
                self.ty(item, ty, s.span, &format!("arm binding `{}`", name));
            }
        }
    }

    fn declarations(&mut self, hir: &HirProgram) {
        let none = Span::new(0, 0);
        for s in &hir.structs {
            let item = Item {
                crate_name: &s.crate_name,
                name: &s.name,
            };
            for (name, ty) in &s.fields {
                self.ty(item, ty, none, &format!("field `{}`", name));
            }
            for m in &s.models {
                self.ty(item, &m.ty, m.span, &format!("model `{}`", m.name));
            }
            self.locals(item, &s.locals);
            let exprs = s
                .defaults
                .iter()
                .flatten()
                .chain(s.field_ranges.iter().flatten())
                .chain(s.models.iter().filter_map(|m| m.expr.as_ref()))
                .chain(&s.invariants);
            self.tree(item, exprs.map(Node::Expr));
        }
        for e in &hir.enums {
            let item = Item {
                crate_name: &e.crate_name,
                name: &e.name,
            };
            for v in &e.variants {
                if let Some(ty) = &v.payload {
                    self.ty(item, ty, none, &format!("payload of `{}`", v.name));
                }
            }
        }
        for f in &hir.externs {
            let item = Item {
                crate_name: &f.crate_name,
                name: &f.name,
            };
            self.params(item, &f.params);
            self.ty(item, &f.ret_ty, none, "return");
            self.locals(item, &f.locals);
            let specs = f
                .params
                .iter()
                .filter_map(|p| p.refinement.as_ref())
                .chain(&f.requires)
                .chain(&f.ensures);
            self.tree(item, specs.map(Node::Expr));
        }
        for i in &hir.ifaces {
            for m in &i.methods {
                let item = Item {
                    crate_name: &i.crate_name,
                    name: &m.name,
                };
                self.params(item, &m.params);
                self.ty(item, &m.ret_ty, m.span, "return");
                self.locals(item, &m.locals);
                let exprs = m
                    .params
                    .iter()
                    .filter_map(|p| p.refinement.as_ref())
                    .chain(&m.requires)
                    .chain(&m.ensures)
                    .chain(&m.decreases)
                    .chain(&m.ret_refinement);
                self.tree(item, exprs.map(Node::Expr));
            }
        }
    }

    fn bodies(&mut self, hir: &HirProgram) {
        for f in &hir.fns {
            let item = Item {
                crate_name: &f.crate_name,
                name: &f.name,
            };
            self.seen.fns += 1;
            self.params(item, &f.params);
            self.ty(item, &f.ret_ty, f.span, "return");
            self.locals(item, &f.locals);
            let contracts = f
                .params
                .iter()
                .filter_map(|p| p.refinement.as_ref())
                .chain(&f.requires)
                .chain(&f.ensures)
                .chain(&f.decreases)
                .chain(&f.ret_refinement)
                .map(Node::Expr);
            self.tree(item, contracts.chain(f.body.iter().map(Node::Stmt)));
        }
        for d in &hir.drops {
            let item = Item {
                crate_name: &d.crate_name,
                name: &d.type_name,
            };
            self.locals(item, &d.locals);
            self.tree(item, d.body.iter().map(Node::Stmt));
        }
    }
}

impl HirProgram {
    fn scan(&self) -> Scan {
        let mut scan = Scan::default();
        scan.declarations(self);
        scan.bodies(self);
        for e in &self.errors {
            let item = Item {
                crate_name: &e.owner_crate,
                name: &e.function,
            };
            let detail = format!("{}: {}", e.code, e.message);
            scan.issue(item, HirIssueKind::BuildError, e.span, detail);
        }
        scan
    }

    fn count(&self, kind: HirIssueKind) -> usize {
        self.scan().issues.iter().filter(|i| i.kind == kind).count()
    }

    pub fn count_opaque_nodes(&self) -> usize {
        self.count(HirIssueKind::OpaqueExpr)
    }

    pub fn count_unknown_types(&self) -> usize {
        self.count(HirIssueKind::UnknownType)
    }

    pub fn count_unresolved_calls(&self) -> usize {
        self.count(HirIssueKind::UnresolvedCall)
    }

    pub fn validate_complete(&self) -> Result<HirCompleteness, Vec<HirIssue>> {
        let scan = self.scan();
        if scan.issues.is_empty() {
            Ok(scan.seen)
        } else {
            Err(scan.issues)
        }
    }
}
