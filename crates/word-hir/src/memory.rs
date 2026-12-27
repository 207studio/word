use std::collections::{BTreeMap, BTreeSet};

use crate::provenance::{join_atoms, Atom, Atoms};

const WORD_BYTES: u64 = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MemorySource {
    Param(usize),
    Memory(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MemoryFlow {
    pub derefs: BTreeSet<usize>,
    pub frees: BTreeSet<usize>,
    pub explicit_frees: BTreeSet<usize>,
    pub returns: BTreeSet<usize>,
    pub result: BTreeSet<MemorySource>,
    pub stores: BTreeMap<usize, BTreeSet<MemorySource>>,
    pub indirect_writes: BTreeSet<usize>,
    pub loads: BTreeMap<(usize, String), BTreeSet<usize>>,
}

impl MemorySource {
    pub(crate) fn of(set: &Atoms) -> impl Iterator<Item = MemorySource> + '_ {
        set.iter().filter_map(|a| match a {
            Atom::Param { param, .. } => Some(MemorySource::Param(*param)),
            Atom::Memory(param) => Some(MemorySource::Memory(*param)),
            Atom::Site { .. } | Atom::Saturated => None,
        })
    }
}

impl MemoryFlow {
    pub(crate) fn store(&mut self, dst: usize, set: &Atoms) {
        let own = [MemorySource::Param(dst), MemorySource::Memory(dst)];
        for src in MemorySource::of(set).filter(|s| !own.contains(s)) {
            self.stores.entry(dst).or_default().insert(src);
        }
    }

    pub(crate) fn join(&mut self, other: MemoryFlow) {
        self.derefs.extend(other.derefs);
        self.frees.extend(other.frees);
        self.explicit_frees.extend(other.explicit_frees);
        self.returns.extend(other.returns);
        self.result.extend(other.result);
        self.indirect_writes.extend(other.indirect_writes);
        for (k, v) in other.stores {
            self.stores.entry(k).or_default().extend(v);
        }
        for (k, v) in other.loads {
            self.loads.entry(k).or_default().extend(v);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MemRule {
    Pure,
    Alloc,
    Realloc,
    Free,
    Address,
    Place,
    Load { word: bool },
    Store { value: usize, word: bool },
    Exchange { value: usize },
    Synchronize,
    Move { dst: usize, src: usize },
    Opaque,
}

const MEM_RULES: &[(&str, MemRule)] = &[
    ("mem.size_of", MemRule::Pure),
    ("mem.alloc", MemRule::Alloc),
    ("mem.try_alloc", MemRule::Alloc),
    ("mem.realloc", MemRule::Realloc),
    ("mem.free", MemRule::Free),
    ("mem.slice", MemRule::Address),
    ("mem.place", MemRule::Place),
    ("mem.take", MemRule::Load { word: false }),
    ("mem.copy", MemRule::Load { word: false }),
    ("mem.load_u8", MemRule::Load { word: false }),
    ("mem.load_i64", MemRule::Load { word: true }),
    ("mem.load_u64", MemRule::Load { word: true }),
    (
        "mem.put",
        MemRule::Store {
            value: 2,
            word: false,
        },
    ),
    (
        "mem.store_u8",
        MemRule::Store {
            value: 2,
            word: false,
        },
    ),
    (
        "mem.store_i64",
        MemRule::Store {
            value: 2,
            word: true,
        },
    ),
    (
        "mem.store_u64",
        MemRule::Store {
            value: 2,
            word: true,
        },
    ),
    ("mem.move_bytes", MemRule::Move { dst: 0, src: 2 }),
    ("atomic.load", MemRule::Load { word: true }),
    (
        "atomic.store",
        MemRule::Store {
            value: 2,
            word: true,
        },
    ),
    ("atomic.fetch_add", MemRule::Exchange { value: 2 }),
    ("atomic.cas", MemRule::Exchange { value: 3 }),
    ("sync.wait", MemRule::Synchronize),
    ("sync.wake_one", MemRule::Synchronize),
];

pub(crate) fn mem_rule(callee: &str) -> Option<MemRule> {
    if !callee.starts_with("mem.") && !callee.starts_with("atomic.") && !callee.starts_with("sync.")
    {
        return None;
    }
    let known = MEM_RULES.iter().find(|(name, _)| *name == callee);
    Some(known.map_or(MemRule::Opaque, |(_, rule)| *rule))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Cell {
    Param(usize),
    Site(crate::provenance::AllocationSiteId),
    Unnamed,
}

fn cell(atom: &Atom) -> Option<Cell> {
    match atom {
        Atom::Param { param, .. } | Atom::Memory(param) => Some(Cell::Param(*param)),
        Atom::Site { id, .. } => Some(Cell::Site(*id)),
        Atom::Saturated => None,
    }
}

#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct Buffers {
    cells: BTreeMap<(Cell, Option<i64>), Atoms>,
}

impl Buffers {
    pub fn cells_of(set: &Atoms) -> BTreeSet<Cell> {
        set.iter().filter_map(cell).collect()
    }

    pub fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    pub fn join(&mut self, other: &Buffers) {
        for (k, v) in &other.cells {
            self.put(*k, v);
        }
    }

    fn put(&mut self, key: (Cell, Option<i64>), set: &Atoms) {
        join_atoms(self.cells.entry(key).or_default(), set.iter().cloned());
    }

    pub fn clear(&mut self, atom: &Atom, offset: i64) {
        if let Some(c) = cell(atom) {
            self.cells.remove(&(c, Some(offset)));
        }
    }

    pub fn store(&mut self, atom: &Atom, offset: Option<i64>, set: &Atoms) -> bool {
        let Some(c) = cell(atom) else {
            return false;
        };
        self.put((c, offset), set);
        true
    }

    pub fn store_unnamed(&mut self, set: &Atoms) {
        self.put((Cell::Unnamed, None), set);
    }

    pub fn store_everywhere(&mut self, set: &Atoms) {
        self.store_unnamed(set);
        for held in self.cells.values_mut() {
            join_atoms(held, set.iter().cloned());
        }
    }

    pub fn load(&self, atom: &Atom, offset: Option<i64>, out: &mut Atoms) -> bool {
        let Some(c) = cell(atom) else {
            return false;
        };
        for ((_, at), held) in self.cells.range((c, None)..=(c, Some(i64::MAX))) {
            let apart = matches!((at, offset), (Some(a), Some(b)) if a.abs_diff(b) >= WORD_BYTES);
            if !apart {
                join_atoms(out, held.iter().cloned());
            }
        }
        if let Cell::Param(param) = c {
            out.insert(Atom::Memory(param));
        }
        true
    }

    pub fn load_unnamed(&self, out: &mut Atoms) {
        if let Some(held) = self.cells.get(&(Cell::Unnamed, None)) {
            join_atoms(out, held.iter().cloned());
        }
    }

    pub fn load_everything(&self, out: &mut Atoms) {
        for held in self.cells.values() {
            join_atoms(out, held.iter().cloned());
        }
    }

    pub fn reach(&self, from: Atoms) -> Atoms {
        let mut seen: BTreeSet<Cell> = BTreeSet::new();
        let mut work: Vec<Cell> = from.iter().filter_map(cell).collect();
        let mut out = from;
        while let Some(c) = work.pop() {
            if !seen.insert(c) {
                continue;
            }
            for (_, held) in self.cells.range((c, None)..=(c, Some(i64::MAX))) {
                work.extend(held.iter().filter_map(cell));
                join_atoms(&mut out, held.iter().cloned());
            }
            if let Cell::Param(param) = c {
                out.insert(Atom::Memory(param));
            }
        }
        out
    }

    pub fn for_each(&mut self, f: impl FnMut(&mut Atoms)) {
        self.cells.values_mut().for_each(f);
    }
}
