use crate::{Inst, IrFunc, IrModule};

pub fn loop_depths(func: &IrFunc) -> Vec<usize> {
    Traversal::blocks(func).loop_depths()
}

pub fn recursive_functions(module: &IrModule) -> Vec<bool> {
    let calls: Vec<Vec<_>> = module
        .functions
        .iter()
        .map(|func| {
            func.blocks
                .iter()
                .flat_map(|block| &block.insts)
                .filter_map(|inst| match inst {
                    Inst::Call { callee, .. } => Some(callee.0 as usize),
                    _ => None,
                })
                .collect()
        })
        .collect();
    Traversal::new(&calls, 0..calls.len()).cyclic_nodes()
}

#[derive(Debug, Clone)]
pub struct ControlFlow {
    pub rpo: Vec<usize>,
    pub preds: Vec<Vec<usize>>,
    pub idom: Vec<Option<usize>>,
    pub children: Vec<Vec<usize>>,
}

pub(crate) struct Traversal {
    pub rpo: Vec<usize>,
    pub preds: Vec<Vec<usize>>,
    rank: Vec<usize>,
}

impl Traversal {
    pub fn blocks(func: &IrFunc) -> Self {
        Self::from_entry(&Self::successors(func))
    }

    fn successors(func: &IrFunc) -> Vec<Vec<usize>> {
        func.blocks
            .iter()
            .map(|block| {
                block
                    .term
                    .successors()
                    .into_iter()
                    .map(|id| id.0 as usize)
                    .filter(|&target| target < func.blocks.len())
                    .collect()
            })
            .collect()
    }

    pub fn for_allocation(func: &IrFunc) -> (Self, Vec<usize>) {
        let mut successors = Self::successors(func);
        let traversal = Self::from_entry(&successors);
        let (depths, headers) = traversal.loop_nesting();
        let mut reordered = false;
        for (block, targets) in successors.iter_mut().enumerate() {
            if let [first, second] = targets.as_slice() {
                let priority = |target: usize| (depths[target], headers[target] == headers[block]);
                if priority(*first) > priority(*second) {
                    targets.swap(0, 1);
                    reordered = true;
                }
            }
        }
        if reordered {
            (Self::from_entry(&successors), depths)
        } else {
            (traversal, depths)
        }
    }

    fn from_entry(successors: &[Vec<usize>]) -> Self {
        Self::new(successors, 0..successors.len().min(1))
    }

    fn new(successors: &[Vec<usize>], roots: std::ops::Range<usize>) -> Self {
        let n = successors.len();
        let rpo = reverse_postorder(successors, roots);
        let mut rank = vec![usize::MAX; n];
        for (i, &block) in rpo.iter().enumerate() {
            rank[block] = i;
        }
        let mut preds = vec![Vec::new(); n];
        for (block, targets) in successors.iter().enumerate() {
            if rank[block] == usize::MAX {
                continue;
            }
            for &target in targets {
                if preds[target].last() != Some(&block) {
                    preds[target].push(block);
                }
            }
        }

        Self { rpo, preds, rank }
    }

    pub fn reachable(&self, block: usize) -> bool {
        self.rank[block] != usize::MAX
    }

    pub fn loop_depths(&self) -> Vec<usize> {
        self.loop_nesting().0
    }

    fn loop_nesting(&self) -> (Vec<usize>, Vec<Option<usize>>) {
        let mut depth = vec![0; self.preds.len()];
        let mut visited = vec![None; self.preds.len()];
        let mut pending = Vec::new();
        for &header in &self.rpo {
            for &pred in &self.preds[header] {
                if self.rank[pred] >= self.rank[header] {
                    pending.push(pred);
                }
            }
            if !pending.is_empty() {
                pending.push(header);
            }
            while let Some(block) = pending.pop() {
                if visited[block] == Some(header) || self.rank[block] < self.rank[header] {
                    continue;
                }
                visited[block] = Some(header);
                depth[block] += 1;
                if block != header {
                    pending.extend(&self.preds[block]);
                }
            }
        }
        (depth, visited)
    }

    pub fn cyclic_nodes(&self) -> Vec<bool> {
        let mut seen = vec![false; self.preds.len()];
        let mut cyclic = vec![false; self.preds.len()];
        let mut work = Vec::new();
        for &root in &self.rpo {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            work.push(root);
            while let Some(node) = work.pop() {
                for &pred in &self.preds[node] {
                    if pred == root {
                        cyclic[root] = true;
                    } else if !seen[pred] {
                        cyclic[root] = true;
                        cyclic[pred] = true;
                        seen[pred] = true;
                        work.push(pred);
                    }
                }
            }
        }
        cyclic
    }
}

impl ControlFlow {
    pub fn new(func: &IrFunc) -> Self {
        Self::dominators(Traversal::blocks(func))
    }

    pub(crate) fn from_successors(successors: &[Vec<usize>]) -> Self {
        Self::dominators(Traversal::from_entry(successors))
    }

    fn dominators(Traversal { rpo, preds, rank }: Traversal) -> Self {
        let n = preds.len();
        let mut idom = vec![None; n];
        if let Some(entry) = idom.first_mut() {
            *entry = Some(0);
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &block in rpo.iter().skip(1) {
                let parent = preds[block]
                    .iter()
                    .copied()
                    .filter(|&p| idom[p].is_some())
                    .reduce(|a, b| intersect(a, b, &idom, &rank));
                if parent != idom[block] {
                    idom[block] = parent;
                    changed = true;
                }
            }
        }

        let mut children = vec![Vec::new(); n];
        for (block, parent) in idom.iter().enumerate().skip(1) {
            if let Some(p) = parent {
                children[*p].push(block);
            }
        }
        if let Some(entry) = idom.first_mut() {
            *entry = None;
        }
        Self {
            rpo,
            preds,
            idom,
            children,
        }
    }

    pub fn dominates(&self, a: usize, mut b: usize) -> bool {
        while let Some(parent) = self.idom.get(b) {
            let Some(p) = *parent else {
                return a == 0 && b == 0;
            };
            if a == b {
                return true;
            }
            b = p;
        }
        false
    }
}

fn reverse_postorder(edges: &[Vec<usize>], roots: std::ops::Range<usize>) -> Vec<usize> {
    let mut visited = vec![false; edges.len()];
    let mut postorder = Vec::with_capacity(edges.len());
    let mut stack = Vec::new();
    for root in roots {
        if std::mem::replace(&mut visited[root], true) {
            continue;
        }
        stack.push((root, edges[root].iter()));
        while let Some((node, successors)) = stack.last_mut() {
            if let Some(&next) = successors.next() {
                if !std::mem::replace(&mut visited[next], true) {
                    stack.push((next, edges[next].iter()));
                }
            } else {
                postorder.push(*node);
                stack.pop();
            }
        }
    }

    postorder.reverse();
    postorder
}

fn intersect(mut f1: usize, mut f2: usize, doms: &[Option<usize>], rank: &[usize]) -> usize {
    while f1 != f2 {
        while rank[f1] > rank[f2] {
            f1 = doms[f1].expect("processed predecessor must have idom");
        }
        while rank[f2] > rank[f1] {
            f2 = doms[f2].expect("processed predecessor must have idom");
        }
    }
    f1
}

#[cfg(test)]
mod tests {
    use super::Traversal;

    #[test]
    fn cyclic_components_match_transitive_closure_for_every_three_node_graph() {
        for mask in 0..512 {
            let mut paths = [mask & 7, (mask >> 3) & 7, (mask >> 6) & 7];
            let edges = paths.map(|row| (0..3).filter(|i| row & (1 << i) != 0).collect());
            for via in 0..3 {
                let suffix = paths[via];
                for row in &mut paths {
                    if *row & (1 << via) != 0 {
                        *row |= suffix;
                    }
                }
            }
            let expected = [0, 1, 2].map(|node| paths[node] & (1 << node) != 0);
            assert_eq!(
                Traversal::new(&edges, 0..3).cyclic_nodes(),
                expected,
                "{edges:?}"
            );
        }
    }
}
