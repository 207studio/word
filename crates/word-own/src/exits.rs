use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::{
    unpack_arity, ExpansionRole, ExprKind, FnDecl, NodeKey, Ownership, Span, Stmt, StmtKind,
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

#[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HirPath(Vec<u32>);

impl HirPath {
    pub fn child(&self, ordinal: usize) -> Self {
        let mut path = self.clone();
        path.0
            .push(u32::try_from(ordinal).expect("lexical child index"));
        path
    }

    pub fn ordinals(&self) -> &[u32] {
        &self.0
    }
}

pub struct ExitIndex {
    root: NodeKey,
    pub(super) bases: std::collections::BTreeSet<Vec<String>>,
    takes: HashSet<String>,
    projections: HashMap<HirPath, bool>,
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
            root,
            bases: super::liveness::projected_bases(body),
            takes: HashSet::new(),
            projections: HashMap::new(),
            incomplete: Vec::new(),
        };
        index.block(body, &HirPath::default());
        index
    }

    pub fn root(&self) -> NodeKey {
        self.root.clone()
    }

    pub fn taken(&self, name: &str) -> bool {
        self.takes.contains(name)
    }

    pub fn param(&self, i: usize) -> NodeKey {
        Self::child(&Self::child(&self.root, 0), i)
    }

    pub fn at(&self, path: &HirPath) -> NodeKey {
        let mut key = Self::child(&self.root, 1);
        key.lexical_child_path.extend_from_slice(path.ordinals());
        key
    }

    fn child(parent: &NodeKey, i: usize) -> NodeKey {
        let mut child = parent.clone();
        child.lexical_child_path.push(i as u32);
        child
    }

    pub(super) fn projection(&self, path: &HirPath) -> Option<bool> {
        self.projections.get(path).copied()
    }

    pub(super) fn incomplete(&self) -> &[Span] {
        &self.incomplete
    }

    fn unpack(
        &mut self,
        temp: &str,
        ownership: Ownership,
        tail: &[Stmt],
        span: Span,
        parent: &HirPath,
        offset: usize,
    ) {
        let Some(arity) = unpack_arity(temp) else {
            return;
        };
        let matches_projection = |(i, stmt): (usize, &Stmt)| {
            let StmtKind::Let {
                value,
                ownership: projection,
                refinement: None,
                ..
            } = &stmt.kind
            else {
                return false;
            };
            let ExprKind::FieldAccess(base, field) = &value.kind else {
                return false;
            };
            let expected = if matches!(ownership, Ownership::View | Ownership::Inout) {
                ownership
            } else {
                Ownership::Copy
            };
            *projection == expected
                && *field == i.to_string()
                && matches!(&base.kind, ExprKind::Var(n) if n == temp)
        };
        let Some(prefix) = tail
            .get(..arity)
            .filter(|prefix| prefix.iter().enumerate().all(matches_projection))
        else {
            self.incomplete.push(span);
            return;
        };
        for i in 0..prefix.len() {
            self.projections
                .insert(parent.child(offset + i), i + 1 == arity);
        }
    }

    fn block(&mut self, stmts: &[Stmt], parent: &HirPath) {
        for (i, stmt) in stmts.iter().enumerate() {
            let key = parent.child(i);
            if let StmtKind::Let {
                ownership: Ownership::Own,
                value,
                ..
            } = &stmt.kind
            {
                if let ExprKind::Var(source) = &value.kind {
                    self.takes.insert(source.clone());
                }
            }
            match &stmt.kind {
                StmtKind::Let {
                    name, ownership, ..
                }
                | StmtKind::LetMatch {
                    name, ownership, ..
                } => self.unpack(name, *ownership, &stmts[i + 1..], stmt.span, parent, i + 1),
                _ => {}
            }
            match &stmt.kind {
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.block(then_body, &key.child(0));
                    self.block(else_body, &key.child(1));
                }
                StmtKind::While {
                    test_prefix, body, ..
                } => {
                    self.block(test_prefix, &key.child(0));
                    self.block(body, &key.child(1));
                }
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    for (i, arm) in arms.iter().enumerate() {
                        let key = key.child(i);
                        if let Some(name) = &arm.binding {
                            self.unpack(
                                name,
                                if arm.inout {
                                    Ownership::Inout
                                } else {
                                    Ownership::Copy
                                },
                                &arm.body,
                                stmt.span,
                                &key,
                                0,
                            );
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
        let mut remaining = Vec::new();
        for v in self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
        {
            let Some(binding) = &v.binding else {
                if v.live && !v.borrow {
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
            let ty = v.ty.as_ref().expect("droppable binding type");
            let parts = self
                .index
                .drop_parts(binding, &v.name, ty, &self.table.info, |n| {
                    self.table.struct_decl(&self.crate_name, n)
                });
            for part in parts {
                live_flags.push(part.binding.clone());
                if v.live && !v.fields.is_vacant(&part.fields) {
                    if let Some(type_key) = self.drop_key(Some(&part.ty)) {
                        cleanup_lifo.push(DropAction {
                            name: part.name(&v.name),
                            binding: part.binding,
                            type_key,
                        });
                    }
                }
            }
            if v.live {
                remaining.push((v.ty.clone(), v.fields.clone()));
            }
        }
        let writebacks = if matches!(kind, ExitKind::Return | ExitKind::Fallthrough) {
            let uninitialized: Vec<_> = self.scopes[0]
                .iter()
                .filter(|v| v.inout && v.moved)
                .map(|v| v.name.clone())
                .collect();
            for name in uninitialized {
                self.diag(
                    "E_STACK_ESCAPE",
                    &span,
                    format!("cannot return with moved `inout` parameter `{name}`"),
                    "assign a replacement on every returning path",
                );
            }
            self.scopes[0]
                .iter()
                .filter(|v| v.inout && !v.moved)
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
        for (ty, fields) in remaining {
            self.record_remaining(ty.as_ref(), &fields, &[], &span);
        }
        self.report.exits.insert(key, plan);
    }
}
