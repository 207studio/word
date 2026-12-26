use std::collections::{BTreeMap, HashMap};

use word_ast::{BinOp, ExpansionRole, Expr, ExprKind, NodeKey, Span};

use crate::hir::{RefinementOrigin, Subject};
use crate::{DefId, HirExpr, HirExprKind, HirTy, HirVarRef};

pub(crate) fn conjuncts(mut expr: &Expr) -> impl Iterator<Item = (&Expr, Span)> {
    let mut rest = Vec::new();
    while let ExprKind::BinOp(BinOp::And, left, right) = &expr.kind {
        if expr.range_spec().is_some() || (expr.span != right.span && !expr.has_range()) {
            break;
        }
        rest.push((right.as_ref(), expr.span));
        expr = left;
    }
    std::iter::once((expr, expr.span)).chain(rest.into_iter().rev())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct BoundIdentity {
    root: Option<HirVarRef>,
    ty: HirTy,
}

impl From<&HirExpr> for BoundIdentity {
    fn from(expr: &HirExpr) -> Self {
        let mut base = expr;
        while let HirExprKind::FieldAccess(parent, _) = &base.kind {
            base = parent;
        }
        let root = match base.kind {
            HirExprKind::Var { res, .. } => Some(res),
            _ => None,
        };
        Self {
            root,
            ty: expr.ty.clone(),
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct RefinementIndex {
    keys: HashMap<(DefId, Subject), NodeKey>,
    bounds: HashMap<(DefId, Subject, NodeKey), [BoundIdentity; 2]>,
    origins: BTreeMap<NodeKey, Vec<RefinementOrigin>>,
}

impl RefinementIndex {
    pub fn key(&self, owner: DefId, subject: Subject) -> Option<&NodeKey> {
        self.keys.get(&(owner, subject))
    }

    pub fn get(&self, key: &NodeKey) -> Option<&[RefinementOrigin]> {
        self.origins.get(key).map(Vec::as_slice)
    }

    pub(crate) fn bind(
        &mut self,
        owner: DefId,
        subject: Subject,
        site: NodeKey,
        bounds: [&HirExpr; 2],
    ) {
        self.bounds
            .insert((owner, subject, site), bounds.map(BoundIdentity::from));
    }

    pub(crate) fn matches(
        &self,
        owner: DefId,
        subject: Subject,
        pred: &Expr,
        typed: Option<&HirExpr>,
    ) -> bool {
        let Some(origins) = self.key(owner, subject).and_then(|key| self.get(key)) else {
            return false;
        };
        let mut paired = Vec::new();
        if let Some(mut node) = typed {
            for _ in 1..origins.len() {
                let HirExprKind::BinOp(BinOp::And, left, right) = &node.kind else {
                    return false;
                };
                paired.push(right.as_ref());
                node = left;
            }
            paired.push(node);
        }
        let mut terms = conjuncts(pred);
        for origin in origins {
            let term = paired.pop();
            let Some((expr, _)) = terms.next() else {
                return false;
            };
            if let Some(spec) = expr.range_spec() {
                if *origin != RefinementOrigin::range(subject, &spec.origin) {
                    return false;
                }
                let Some(term) = term else { continue };
                let HirExprKind::BinOp(BinOp::And, lo, hi) = &term.kind else {
                    return false;
                };
                let (HirExprKind::BinOp(_, lower, _), HirExprKind::BinOp(_, _, upper)) =
                    (&lo.kind, &hi.kind)
                else {
                    return false;
                };
                if self.bounds.get(&(owner, subject, spec.origin))
                    != Some(&[lower.as_ref().into(), upper.as_ref().into()])
                {
                    return false;
                }
            } else if *origin != RefinementOrigin::predicate(subject) {
                return false;
            }
        }
        terms.next().is_none()
    }

    pub(crate) fn record(&mut self, owner: DefId, subject: Subject, span: Span, pred: &Expr) {
        let mut origins = Vec::new();
        let mut source = None;
        for (expr, _) in conjuncts(pred) {
            if let Some(range) = expr.range_spec() {
                if range.subject != word_ast::Subject::AliasParam || subject == Subject::AliasParam
                {
                    source = Some(range.origin.clone());
                }
                origins.push(RefinementOrigin::range(subject, &range.origin));
            } else {
                origins.push(RefinementOrigin::predicate(subject));
            }
        }
        let key = source
            .filter(|key| !self.origins.contains_key(key))
            .unwrap_or_else(|| {
                let (kind, index) = match subject {
                    Subject::Param(id) => (0, id.0),
                    Subject::Binding(id) => (1, id.0),
                    Subject::Return(_) => (2, 0),
                    Subject::AliasParam => (3, 0),
                };
                NodeKey {
                    source_item: (span.file_id, u32::MAX),
                    lexical_child_path: vec![u32::MAX, owner.0, kind, index],
                    expansion_role: ExpansionRole::Written,
                }
            });
        self.keys.insert((owner, subject), key.clone());
        self.origins.insert(key, origins);
    }
}
