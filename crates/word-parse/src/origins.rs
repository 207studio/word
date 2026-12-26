use std::collections::HashMap;
use word_ast::Span;
use word_ast::{ByteRange, ExpansionRole, NodeKey, Origin, OriginTable};

struct Frame {
    start: usize,
    children: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct Operand {
    start: usize,
    first_record: usize,
    first_child: u32,
}

#[derive(Default)]
pub(crate) struct Tracking {
    pub(crate) ranges: Vec<ByteRange>,
    pub(crate) source: Option<std::sync::Arc<str>>,
    pub(crate) failure_span: Option<Span>,
    pub(crate) closing: Option<char>,
    item: u32,
    pending: Vec<(NodeKey, Origin)>,
    fixed: Vec<(NodeKey, Origin)>,
    statements: HashMap<Span, usize>,
    stack: Vec<Frame>,
    generated: Vec<ExpansionRole>,
    pub(crate) table: OriginTable,
}

impl Tracking {
    pub(crate) fn new(ranges: Vec<ByteRange>) -> Self {
        Self {
            ranges,
            ..Self::default()
        }
    }

    pub(crate) fn split(&mut self, pos: usize) {
        let mut rest = self.ranges[pos];
        rest.start += 1;
        self.ranges[pos].end = rest.start;
        self.ranges.insert(pos + 1, rest);
    }

    pub(crate) fn item(&mut self, pos: usize) {
        if !self.stack.is_empty() {
            self.finish(pos);
        }
        self.enter(pos);
    }

    pub(crate) fn root(&self) -> Option<u32> {
        self.stack.is_empty().then_some(self.item)
    }

    pub(crate) fn complete(&mut self, start: u32, success: bool) {
        if success {
            for (key, origin) in self.pending.drain(..).chain(self.fixed.drain(..)) {
                self.table.record(key, origin);
            }
        } else {
            self.item = start;
            self.stack.clear();
            self.generated.clear();
            self.pending.clear();
            self.fixed.clear();
        }
        self.statements.clear();
    }

    pub(crate) fn finish_statement(&mut self, end: usize, span: Span) {
        self.statements.insert(span, self.pending.len());
        self.finish(end);
    }

    pub(crate) fn rewrite(&mut self, span: Span, role: ExpansionRole) {
        let parent = self.pending[self.statements[&span]].0.clone();
        let key = NodeKey {
            expansion_role: role.clone(),
            ..parent.clone()
        };
        self.pending.push((key, Origin::Generated(parent, role)));
    }

    pub(crate) fn enter(&mut self, start: usize) {
        if let Some(parent) = self.stack.last_mut() {
            parent.children += 1;
        }
        self.stack.push(Frame { start, children: 0 });
    }

    pub(crate) fn range_site(
        &mut self,
        start: usize,
        separator: usize,
        end: usize,
        fixed: Option<NodeKey>,
    ) -> NodeKey {
        let first = self.pending.len();
        self.enter(start);
        self.enter(start + 1);
        self.finish(separator);
        self.enter(separator + 1);
        self.finish(end - 1);
        self.finish(end);
        let written = &self.pending.last().unwrap().0;
        let Some(key) = fixed else {
            return written.clone();
        };
        let depth = written.lexical_child_path.len();
        for (node, origin) in &self.pending[first..] {
            let mut copy = key.clone();
            copy.lexical_child_path
                .extend_from_slice(&node.lexical_child_path[depth..]);
            self.fixed.push((copy, origin.clone()));
        }
        key
    }

    pub(crate) fn operand(&self, start: usize) -> Option<Operand> {
        Some(Operand {
            start,
            first_record: self.pending.len(),
            first_child: self.stack.last()?.children,
        })
    }

    pub(crate) fn group(&mut self, operand: Operand, end: usize) {
        let depth = self.stack.len() - 1;
        let nest = |key: &mut NodeKey| {
            let path = &mut key.lexical_child_path;
            path[depth] -= operand.first_child;
            path.insert(depth, operand.first_child);
        };
        for (key, origin) in &mut self.pending[operand.first_record..] {
            nest(key);
            if let Origin::Generated(parent, _) = origin {
                nest(parent);
            }
        }
        self.stack[depth].children = operand.first_child;
        self.enter(operand.start);
        self.finish(end);
    }

    pub(crate) fn finish(&mut self, end: usize) {
        let Some(frame) = self.stack.pop() else {
            return;
        };
        let mut range = self.ranges[frame.start];
        range.end = self.ranges[end - 1].end;
        let key = NodeKey {
            source_item: (range.file_id, self.item),
            lexical_child_path: self.stack.iter().map(|f| f.children - 1).collect(),
            expansion_role: ExpansionRole::Written,
        };
        self.pending.push((key.clone(), Origin::Source(range)));
        for role in self.generated.drain(..) {
            let generated = NodeKey {
                expansion_role: role.clone(),
                ..key.clone()
            };
            self.pending
                .push((generated, Origin::Generated(key.clone(), role)));
        }
        if self.stack.is_empty() {
            self.item += 1;
            self.statements.clear();
        }
    }

    pub(crate) fn generate(&mut self, role: ExpansionRole) {
        self.generated.push(role);
    }
}
