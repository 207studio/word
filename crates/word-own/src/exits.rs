use std::collections::{BTreeMap, HashMap};
use word_ast::{
    unpack_arity, ExpansionRole, ExprKind, FnDecl, MatchArm, NodeKey, Ownership, Span, Stmt,
    StmtKind,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExitKind {
    Return,
    Break,
    Continue,
    Test,
    Arm,
    Scope,
    Fallthrough,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DropAction {
    pub binding: NodeKey,
    pub name: String,
    pub type_key: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitPlan {
    pub edge: NodeKey,
    pub kind: ExitKind,
    pub span: Span,
    pub transfer: Vec<NodeKey>,
    pub live_flags: Vec<NodeKey>,
    pub cleanup_lifo: Vec<DropAction>,
    pub writebacks: Vec<String>,
}

pub type BodyPlan = BTreeMap<(NodeKey, ExitKind), ExitPlan>;
pub type ExitPlans = BTreeMap<String, BodyPlan>;

pub struct ExitIndex {
    root: NodeKey,
    statements: HashMap<usize, NodeKey>,
    arms: HashMap<usize, NodeKey>,
    projections: HashMap<usize, bool>,
    incomplete: Vec<Span>,
}

impl ExitIndex {
    pub fn new(f: &FnDecl) -> Self {
        Self::for_body(f.span, &f.body)
    }

    pub fn for_body(span: Span, body: &[Stmt]) -> Self {
        let root = NodeKey {
            source_item: (span.file_id, span.line as u32),
            lexical_child_path: vec![span.col as u32],
            expansion_role: ExpansionRole::Written,
        };
        let mut index = Self {
            root: root.clone(),
            statements: HashMap::new(),
            arms: HashMap::new(),
            projections: HashMap::new(),
            incomplete: Vec::new(),
        };
        index.block(body, &Self::child(&root, 1));
        index
    }

    pub fn root(&self) -> NodeKey {
        self.root.clone()
    }

    pub fn param(&self, i: usize) -> NodeKey {
        Self::child(&Self::child(&self.root, 0), i)
    }

    pub fn stmt(&self, stmt: &Stmt) -> NodeKey {
        self.statements[&std::ptr::from_ref(stmt).addr()].clone()
    }

    pub fn arm(&self, arm: &MatchArm) -> NodeKey {
        self.arms[&std::ptr::from_ref(arm).addr()].clone()
    }

    fn child(parent: &NodeKey, i: usize) -> NodeKey {
        let mut child = parent.clone();
        child.lexical_child_path.push(i as u32);
        child
    }

    pub(super) fn projection(&self, stmt: &Stmt) -> Option<bool> {
        self.projections
            .get(&std::ptr::from_ref(stmt).addr())
            .copied()
    }

    pub(super) fn incomplete(&self) -> &[Span] {
        &self.incomplete
    }

    fn unpack(&mut self, temp: &str, tail: &[Stmt], span: Span) {
        let Some(arity) = unpack_arity(temp) else {
            return;
        };
        let matches_projection = |(i, stmt): (usize, &Stmt)| {
            let StmtKind::Let {
                value,
                ownership: Ownership::Copy,
                refinement: None,
                ..
            } = &stmt.kind
            else {
                return false;
            };
            let ExprKind::FieldAccess(base, field) = &value.kind else {
                return false;
            };
            *field == i.to_string() && matches!(&base.kind, ExprKind::Var(n) if n == temp)
        };
        let Some(prefix) = tail
            .get(..arity)
            .filter(|prefix| prefix.iter().enumerate().all(matches_projection))
        else {
            self.incomplete.push(span);
            return;
        };
        for (i, stmt) in prefix.iter().enumerate() {
            self.projections
                .insert(std::ptr::from_ref(stmt).addr(), i + 1 == arity);
        }
    }

    fn block(&mut self, stmts: &[Stmt], parent: &NodeKey) {
        for (i, stmt) in stmts.iter().enumerate() {
            let key = Self::child(parent, i);
            self.statements
                .insert(std::ptr::from_ref(stmt).addr(), key.clone());
            match &stmt.kind {
                StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } => {
                    self.unpack(name, &stmts[i + 1..], stmt.span)
                }
                _ => {}
            }
            match &stmt.kind {
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.block(then_body, &Self::child(&key, 0));
                    self.block(else_body, &Self::child(&key, 1));
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => {
                    self.block(test_prefix, &Self::child(&key, 0));
                    self.block(body, &Self::child(&key, 1));
                }
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    for (i, arm) in arms.iter().enumerate() {
                        let key = Self::child(&key, i);
                        self.arms
                            .insert(std::ptr::from_ref(arm).addr(), key.clone());
                        if let Some(name) = &arm.binding {
                            self.unpack(name, &arm.body, stmt.span);
                        }
                        self.block(&arm.body, &key);
                    }
                }
                _ => {}
            }
        }
    }
}

impl super::Pass<'_, '_> {
    pub(super) fn exit(&mut self, edge: NodeKey, kind: ExitKind, depth: usize, span: Span) {
        let mut live_flags = Vec::new();
        let mut cleanup_lifo = Vec::new();
        for v in self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
        {
            let Some(binding) = &v.binding else {
                if v.live {
                    if let Some(key) = self.drop_key(v.ty.as_ref()) {
                        self.report
                            .drop_sites
                            .extend(self.tuple_components(v.ty.as_ref(), span));
                        self.report
                            .drop_sites
                            .push(super::DropSite::Immediate(key, span));
                    }
                }
                continue;
            };
            live_flags.push(binding.clone());
            if !v.live {
                continue;
            }
            if let Some(type_key) = self.drop_key(v.ty.as_ref()) {
                self.report
                    .drop_sites
                    .extend(self.tuple_components(v.ty.as_ref(), span));
                cleanup_lifo.push(DropAction {
                    binding: binding.clone(),
                    name: v.name.clone(),
                    type_key,
                });
            }
        }
        let writebacks = if matches!(kind, ExitKind::Return | ExitKind::Fallthrough) {
            self.scopes[0]
                .iter()
                .filter(|v| v.inout)
                .map(|v| v.name.clone())
                .collect()
        } else {
            Vec::new()
        };
        let plan = ExitPlan {
            edge: edge.clone(),
            kind,
            span,
            transfer: self.transfer.take().unwrap_or_default(),
            live_flags,
            cleanup_lifo,
            writebacks,
        };
        let key = (edge, kind);
        if !plan.cleanup_lifo.is_empty() {
            self.report
                .drop_sites
                .push(super::DropSite::Exit(key.clone()));
        }
        self.report.exits.insert(key, plan);
    }
}
