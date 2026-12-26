use std::collections::{BTreeMap, BTreeSet};
use word_ast::ast::{Expr, ExprKind, Stmt, StmtKind};

const MAX_PEERS: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Link {
    Backing,
    View,
}

#[derive(Debug, Default)]
pub(crate) struct SliceAliases {
    links: BTreeMap<String, BTreeSet<(String, Link)>>,
    count: usize,
}

pub(crate) fn place_path(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::FieldAccess(b, f) => Some(format!("{}.{}", place_path(b)?, f)),
        _ => None,
    }
}

pub(crate) fn storage_paths(e: &Expr, returned: &dyn Fn(&str) -> Vec<usize>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => match place_path(cur) {
                Some(p) => out.push(p),
                None => {
                    if let ExprKind::FieldAccess(b, _) = &cur.kind {
                        stack.push(b);
                    }
                }
            },
            ExprKind::Index(b, _) | ExprKind::Cast(b, _) | ExprKind::Try(b) => stack.push(b),
            ExprKind::Call { callee, args, .. } => match callee.as_str() {
                "slice.from_array" | "slice.sub" | "slice.subslice" | "slice.get" => {
                    stack.extend(args.first());
                }
                "slice.from_buf" | "slice.load_i64" | "slice.ptr" => {}
                _ => stack.extend(returned(callee).into_iter().filter_map(|i| args.get(i))),
            },
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => {
                stack.extend(tail(then_body));
                stack.extend(tail(else_body));
            }
            ExprKind::MatchExpr { arms, .. } => {
                stack.extend(arms.iter().filter_map(|a| tail(&a.body)))
            }
            _ => {}
        }
    }
    out
}

fn tail(body: &[Stmt]) -> Option<&Expr> {
    match body.last() {
        Some(Stmt {
            kind: StmtKind::Expr(e),
            ..
        }) => Some(e),
        _ => None,
    }
}

impl SliceAliases {
    pub fn len(&self) -> usize {
        self.count
    }

    fn link(&mut self, a: &str, b: &str, kind: Link) {
        if a == b {
            return;
        }
        if self
            .links
            .entry(a.to_string())
            .or_default()
            .insert((b.to_string(), kind))
        {
            self.links
                .entry(b.to_string())
                .or_default()
                .insert((a.to_string(), kind));
            self.count += 1;
        }
    }

    pub fn bind(
        &mut self,
        target: &str,
        value: &Expr,
        shares_places: bool,
        returned: &dyn Fn(&str) -> Vec<usize>,
    ) {
        match &value.kind {
            ExprKind::StructLit { fields, .. } => {
                for (f, v) in fields {
                    self.bind(&format!("{}.{}", target, f), v, true, returned);
                }
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.bind(target, x, true, returned);
                }
            }
            ExprKind::IfExpr {
                then_body,
                else_body,
                ..
            } => {
                for v in [then_body, else_body].into_iter().filter_map(|b| tail(b)) {
                    self.bind(target, v, shares_places, returned);
                }
            }
            ExprKind::MatchExpr { arms, .. } => {
                for v in arms.iter().filter_map(|a| tail(&a.body)) {
                    self.bind(target, v, shares_places, returned);
                }
            }
            ExprKind::Call { callee, args, .. } if callee == "slice.from_array" => {
                for p in args
                    .first()
                    .map(|a| storage_paths(a, returned))
                    .unwrap_or_default()
                {
                    self.link(target, &p, Link::Backing);
                }
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) if !shares_places => {}
            _ => {
                for p in storage_paths(value, returned) {
                    self.link(target, &p, Link::View);
                }
            }
        }
    }

    pub fn backing_peers(&self, name: &str) -> Vec<String> {
        let root = |p: &str| p.split('.').next().unwrap_or(p).to_string();
        let mut out = Vec::new();
        for (from, tos) in &self.links {
            if from == name || root(from) == name {
                out.extend(
                    tos.iter()
                        .filter(|(_, k)| *k == Link::Backing)
                        .map(|(to, _)| root(to)),
                );
            }
        }
        out
    }

    pub fn closure(&self, path: &str) -> Option<BTreeSet<String>> {
        let mut seen = BTreeSet::from([path.to_string()]);
        let mut work = vec![path.to_string()];
        while let Some(cur) = work.pop() {
            let mut end = cur.len();
            loop {
                let (head, rest) = cur.split_at(end);
                for (to, _) in self.links.get(head).into_iter().flatten() {
                    let next = format!("{}{}", to, rest);
                    if seen.insert(next.clone()) {
                        if seen.len() > MAX_PEERS {
                            return None;
                        }
                        work.push(next);
                    }
                }
                match head.rfind('.') {
                    Some(i) => end = i,
                    None => break,
                }
            }
        }
        Some(seen)
    }
}
