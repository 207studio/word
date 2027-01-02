use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::ast::*;

pub(crate) type Origin = (usize, bool);
pub(crate) type Origins = BTreeSet<Origin>;
pub(crate) type Mask = u64;
pub(crate) type Slot = BTreeMap<Origin, Mask>;
pub(crate) type Paths = BTreeMap<String, Slot>;
pub(crate) type Freed = BTreeMap<Origin, BTreeMap<String, Mask>>;

pub(crate) const ZERO: Origin = (0, false);
pub(crate) const KILLED: Mask = 1;
pub(crate) const ANY_INDEX: &str = "[*]";
pub(crate) const FRESH_LIMIT: usize = 8;
const DEREF_LIMIT: usize = 3;
pub(crate) const DESCENDANTS: &str = "**";
const PATH_LIMIT: usize = 32;
pub(crate) const KEY_LIMIT: usize = 512;
pub(crate) const KILL_LIMIT: usize = 64;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Source {
    Zero,
    Site(Span, u32, u32),
    Entry(usize),
    Field(Origin, String),
}

pub(crate) struct Ids {
    sources: Vec<Source>,
    index: HashMap<Source, usize>,
    fields: HashMap<Origin, Vec<usize>>,
}

pub(crate) fn segments(path: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut start, mut depth) = (0, 0usize);
    for (i, c) in path.char_indices() {
        if depth == 0 && i > start && matches!(c, '.' | '[' | '?' | '*') {
            out.push(&path[start..i]);
            start = i;
        }
        match c {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    if start < path.len() {
        out.push(&path[start..]);
    }
    out
}

pub(crate) fn split_deref(path: &str) -> Option<(&str, &str)> {
    if !path.contains('*') {
        return None;
    }
    let mut offset = 0;
    for part in segments(path) {
        if part == "*" {
            return Some((&path[..offset], &path[offset + 1..]));
        }
        offset += part.len();
    }
    None
}

fn index_parts(seg: &str) -> Option<(&str, &str)> {
    seg.strip_prefix('[')?.strip_suffix(']')?.rsplit_once('|')
}

pub(crate) fn may_match(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    if let (Some(left), Some(right)) = (a.strip_prefix('?'), b.strip_prefix('?')) {
        return left.split(',').any(|x| right.split(',').any(|y| x == y));
    }
    if !a.starts_with('[') || !b.starts_with('[') {
        return false;
    }
    match (index_parts(a), index_parts(b)) {
        (Some((x, _)), Some((y, _))) => x != y,
        _ => true,
    }
}

fn same_start(a: &str, b: &str) -> bool {
    if a.contains(',') || b.contains(',') {
        return true;
    }
    a.strip_suffix(DESCENDANTS)
        .unwrap_or(a)
        .bytes()
        .zip(b.bytes())
        .take_while(|(x, y)| *x != b'[' && *y != b'[')
        .all(|(x, y)| x == y)
}

fn covers(killed: &[&str], path: &[&str]) -> bool {
    if let Some(prefix) = killed.strip_suffix(&["*", "*"]) {
        return path
            .get(prefix.len()..)
            .is_some_and(|rest| rest.contains(&"*"))
            && prefix.iter().zip(path).all(|(a, b)| may_match(a, b));
    }
    killed.len() <= path.len()
        && killed.iter().zip(path).all(|(a, b)| may_match(a, b))
        && !path[killed.len()..].contains(&"*")
}

pub(crate) fn is_exact(path: &str) -> bool {
    !path.contains(ANY_INDEX) && !path.ends_with(DESCENDANTS)
}

fn effect_path(path: String) -> String {
    let mut depth = 0;
    let mut end = 0;
    for part in segments(path.strip_suffix(DESCENDANTS).unwrap_or(&path)) {
        if part == "*" {
            depth += 1;
            if depth == DEREF_LIMIT {
                return format!("{}{DESCENDANTS}", &path[..end]);
            }
        }
        end += part.len();
    }
    path
}

fn coarsen_depth<'a>(paths: impl Iterator<Item = &'a (usize, String)>) -> Option<usize> {
    paths
        .map(|(_, path)| segments(path.strip_suffix(DESCENDANTS).unwrap_or(path)).len())
        .max()?
        .checked_sub(1)
}

fn coarsen_path(path: &str, max_parts: usize) -> String {
    let base = path.strip_suffix(DESCENDANTS).unwrap_or(path);
    let parts = segments(base);
    if parts.len() <= max_parts {
        return path.to_owned();
    }
    let mut out = parts[..max_parts].concat();
    if base != path || parts[max_parts..].contains(&"*") {
        while out.ends_with('*') {
            out.pop();
        }
        out.push_str(DESCENDANTS);
    }
    out
}

impl Ids {
    pub(crate) fn new() -> Self {
        Ids {
            sources: vec![Source::Zero],
            index: HashMap::from([(Source::Zero, 0)]),
            fields: HashMap::new(),
        }
    }

    pub(crate) fn id(&mut self, source: Source) -> Origin {
        let next = self.sources.len();
        let at = *self.index.entry(source.clone()).or_insert(next);
        if at == next {
            if let Source::Field(root, _) = &source {
                self.fields.entry(*root).or_default().push(at);
            }
            self.sources.push(source);
        }
        (at, false)
    }

    pub(crate) fn known(&self, source: &Source) -> Option<usize> {
        self.index.get(source).copied()
    }

    pub(crate) fn coverage_work(&self, origin: Origin) -> usize {
        1 + self.fields.get(&self.split(origin).0).map_or(0, Vec::len)
    }

    pub(crate) fn split(&self, o: Origin) -> (Origin, &str) {
        match &self.sources[o.0] {
            Source::Field(root, path) => (*root, path),
            _ => (o, ""),
        }
    }

    pub(crate) fn entry(&self, o: Origin) -> Option<(usize, &str)> {
        let (root, path) = self.split(o);
        match self.sources[root.0] {
            Source::Entry(i) => Some((i, path)),
            _ => None,
        }
    }

    pub(crate) fn is_site(&self, o: Origin) -> bool {
        matches!(self.sources[self.split(o).0 .0], Source::Site(..))
    }

    pub(crate) fn definite_holder(&self, o: Origin) -> bool {
        let (root, path) = self.split(o);
        if root.1 || !is_exact(path) {
            return false;
        }
        let parts = segments(path);
        parts.len() < PATH_LIMIT && parts.iter().filter(|s| **s == "*").count() < DEREF_LIMIT
    }

    pub(crate) fn field(&mut self, o: Origin, rest: &str) -> Origin {
        if rest.is_empty() || o == ZERO {
            return o;
        }
        let (root, path) = self.split(o);
        if path.ends_with(DESCENDANTS) {
            return o;
        }
        let full = format!("{path}{rest}");
        let parts = segments(&full);
        if parts.len() > PATH_LIMIT || parts.iter().filter(|s| **s == "*").count() > DEREF_LIMIT {
            return o;
        }
        self.id(Source::Field(root, full))
    }

    pub(crate) fn descendants(&mut self, o: Origin) -> Origin {
        let (root, path) = self.split(o);
        if o == ZERO || path.ends_with(DESCENDANTS) {
            return o;
        }
        self.id(Source::Field(root, format!("{path}{DESCENDANTS}")))
    }

    pub(crate) fn aged(&mut self, o: Origin, sites: &BTreeSet<usize>) -> Origin {
        let (root, path) = self.split(o);
        if root.1 || !sites.contains(&root.0) {
            return o;
        }
        if path.is_empty() {
            return (root.0, true);
        }
        let path = path.to_string();
        self.id(Source::Field((root.0, true), path))
    }

    pub(crate) fn killed(&self, o: Origin, freed: &Freed) -> Mask {
        let (root, path) = self.split(o);
        let Some(paths) = freed.get(&root) else {
            return 0;
        };
        let at = segments(path);
        paths
            .iter()
            .filter(|(k, _)| same_start(k, path) && covers(&segments(k), &at))
            .fold(0, |m, (_, bits)| m | bits)
    }

    pub(crate) fn covered_by(&self, killed: Origin) -> Origins {
        let (root, path) = self.split(killed);
        let at = segments(path);
        let below = self
            .fields
            .get(&root)
            .into_iter()
            .flatten()
            .filter_map(|&i| match &self.sources[i] {
                Source::Field(r, p)
                    if *r == root && same_start(path, p) && covers(&at, &segments(p)) =>
                {
                    Some((i, false))
                }
                _ => None,
            });
        std::iter::once(killed).chain(below).collect()
    }

    pub(crate) fn below(&self, holder: Origin, killed: Origin) -> Option<String> {
        let ((root, at), (r, path)) = (self.split(holder), self.split(killed));
        if root != r {
            return None;
        }
        Self::suffix(at, path)
    }

    fn suffix(at: &str, path: &str) -> Option<String> {
        if path.len() <= at.len() || !path.starts_with(at) {
            return None;
        }
        let (at, path) = (segments(at), segments(path));
        let rest = path
            .get(at.len()..)
            .filter(|rest| path.starts_with(&at) && !rest.is_empty())?;
        (!rest.contains(&"*")).then(|| rest.concat())
    }

    fn derive(&mut self, slot: &Slot, rest: &str, freed: &Freed, sweep: Mask) -> Slot {
        let below = segments(rest).contains(&"*");
        let mut out = Slot::new();
        for (o, mask) in slot {
            let id = self.field(*o, rest);
            let inherited = if below && id != *o { 0 } else { *mask };
            *out.entry(id).or_default() |= inherited | self.killed(id, freed) & !sweep;
        }
        out
    }

    pub(crate) fn project(
        &mut self,
        paths: &Paths,
        rel: &str,
        freed: &Freed,
        sweep: Mask,
    ) -> Paths {
        if rel.is_empty() {
            return paths.clone();
        }
        let want = segments(rel);
        if rel.contains(',') {
            for (depth, group) in want.iter().enumerate() {
                if group.starts_with('?')
                    && group.contains(',')
                    && paths.keys().any(|k| {
                        let have = segments(k);
                        have.get(depth)
                            .is_some_and(|v| v != group && may_match(v, group))
                    })
                {
                    let mut joined = Paths::new();
                    let prefix = want[..depth].concat();
                    let tail = want[depth + 1..].concat();
                    for name in group[1..].split(',') {
                        let path = format!("{prefix}?{name}{tail}");
                        embed(&mut joined, "", &self.project(paths, &path, freed, sweep));
                    }
                    return joined;
                }
            }
        }
        let own = paths.contains_key(rel);
        let mut exact = Paths::new();
        let mut near = Paths::new();
        let mut parent: Option<(usize, bool, &str)> = None;
        for k in paths.keys() {
            let have = segments(k);
            let n = have.len().min(want.len());
            if !have[..n]
                .iter()
                .zip(&want[..n])
                .all(|(a, b)| may_match(a, b))
            {
                continue;
            }
            let same = have[..n] == want[..n];
            if have.len() >= want.len() {
                let rest: String = have[n..].concat();
                if !same && own && is_exact(rel) && !have[..n].contains(&ANY_INDEX) {
                    continue;
                }
                join_slot(
                    if same { &mut exact } else { &mut near }
                        .entry(rest)
                        .or_default(),
                    &paths[k],
                );
            } else if parent.is_none_or(|(len, s, _)| (n, same) > (len, s)) {
                parent = Some((n, same, k));
            }
        }
        if let (false, Some((n, _, k))) = (own, parent) {
            let derived = self.derive(&paths[k], &want[n..].concat(), freed, sweep);
            for (rest, slot) in &mut near {
                if !rest.is_empty() && !exact.contains_key(rest) {
                    join_slot(slot, &self.derive(&derived, rest, freed, sweep));
                }
            }
            exact.insert(String::new(), derived);
        }
        for (k, slot) in near {
            if !own || !is_exact(rel) {
                join_slot(exact.entry(k).or_default(), &slot);
            } else if let Some(matched) = exact.get_mut(&k) {
                for (origin, mask) in matched {
                    if let Some(bits) = slot.get(origin) {
                        *mask |= bits & KILLED;
                    }
                }
            }
        }
        exact
    }

    pub(crate) fn join(&mut self, a: &Paths, af: &Freed, b: &Paths, bf: &Freed) -> Paths {
        let mut out = Paths::new();
        let mut keys: BTreeSet<_> = a.keys().chain(b.keys()).cloned().collect();
        if af != bf {
            for (side, other_freed) in [(a, bf), (b, af)] {
                for (place, slot) in side {
                    for origin in slot.keys() {
                        let (root, prefix) = self.split(*origin);
                        if let Some(paths) = other_freed.get(&root) {
                            for released in paths.keys() {
                                if let Some(rest) = Self::suffix(prefix, released) {
                                    keys.insert(format!("{place}{rest}"));
                                }
                            }
                        }
                    }
                }
            }
        }
        for k in keys {
            let mut slot = Slot::new();
            for (side, freed) in [(a, af), (b, bf)] {
                match side.get(&k) {
                    Some(s) => join_slot(&mut slot, s),
                    None => {
                        if let Some(s) = self.project(side, &k, freed, 0).get("") {
                            join_slot(&mut slot, s);
                        }
                    }
                }
            }
            out.insert(k, slot);
        }
        out
    }
}

pub(crate) fn join_slot(dst: &mut Slot, src: &Slot) {
    for (o, m) in src {
        *dst.entry(*o).or_default() |= m;
    }
}

pub(crate) fn join_freed(dst: &mut Freed, src: &Freed) {
    for (root, paths) in src {
        let at = dst.entry(*root).or_default();
        for (k, m) in paths {
            *at.entry(k.clone()).or_default() |= m;
        }
    }
}

pub(crate) fn flatten(paths: &Paths) -> Slot {
    let mut out = Slot::new();
    paths.values().for_each(|s| join_slot(&mut out, s));
    out.remove(&ZERO);
    out
}

pub(crate) fn single(o: Origin) -> Paths {
    Paths::from([(String::new(), Slot::from([(o, 0)]))])
}

pub(crate) fn is_zero(paths: &Paths) -> bool {
    paths
        .get("")
        .is_some_and(|s| s.len() == 1 && s.contains_key(&ZERO))
}

pub(crate) fn embed(dst: &mut Paths, rel: &str, src: &Paths) {
    for (k, slot) in src {
        if !slot.is_empty() {
            join_slot(dst.entry(format!("{rel}{k}")).or_default(), slot);
        }
    }
}

pub(crate) fn repeat(src: &Paths, len: Option<usize>) -> Paths {
    let mut out = Paths::new();
    let width = src.values().map(Slot::len).sum::<usize>();
    if width == 0 || flatten(src).is_empty() {
        return out;
    }
    if let Some(n) = len.filter(|n| n.saturating_mul(width) <= KEY_LIMIT) {
        for i in 0..n {
            embed(&mut out, &format!("[|{i}]"), src);
        }
    } else {
        embed(&mut out, ANY_INDEX, src);
    }
    out
}

pub(crate) fn slice_paths(paths: &Paths, rel: &str) -> Paths {
    if rel.is_empty() {
        return paths.clone();
    }
    let want = segments(rel);
    let mut out = Paths::new();
    for (k, slot) in paths {
        let have = segments(k);
        let n = have.len().min(want.len());
        if !have[..n]
            .iter()
            .zip(&want[..n])
            .all(|(a, b)| may_match(a, b))
        {
            continue;
        }
        if have.len() >= want.len() {
            let rest: String = have[n..].concat();
            join_slot(out.entry(rest).or_default(), slot);
        } else {
            join_slot(out.entry(String::new()).or_default(), slot);
        }
    }
    out
}

pub(crate) fn widen(dst: &mut Paths, extra: &Slot) {
    if extra.is_empty() {
        return;
    }
    for slot in dst.values_mut() {
        join_slot(slot, extra);
    }
    join_slot(dst.entry(String::new()).or_default(), extra);
}

pub(crate) fn write(dst: &mut Paths, rel: &str, src: &Paths, strong: bool) {
    let at = segments(rel);
    if strong && is_exact(rel) {
        dst.retain(|k, _| !segments(k).starts_with(&at));
    }
    let aliased: BTreeSet<String> = dst
        .keys()
        .filter_map(|k| {
            let have = segments(k);
            (have.len() >= at.len()
                && have[..at.len()]
                    .iter()
                    .zip(&at)
                    .all(|(a, b)| may_match(a, b)))
            .then(|| have[..at.len()].concat())
        })
        .collect();
    for k in aliased {
        embed(dst, &k, src);
    }
    if strong && is_exact(rel) {
        dst.insert(rel.to_string(), Slot::new());
    }
    embed(dst, rel, src);
    if dst.len() > KEY_LIMIT {
        let mut merged = Slot::new();
        for (key, slot) in std::mem::take(dst) {
            join_slot(&mut merged, &slot);
            let path = crate::generalize_indices(&segments(&key));
            if path != ANY_INDEX {
                join_slot(dst.entry(path).or_default(), &slot);
            }
        }
        dst.insert(ANY_INDEX.into(), merged);
    }
}

fn mentions(text: &str, name: &str) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|t| t == name)
}

pub(crate) fn names_in(e: &Expr, out: &mut BTreeSet<String>) -> bool {
    match &e.kind {
        ExprKind::Int(_) => true,
        ExprKind::Var(n) => {
            out.insert(n.clone());
            true
        }
        ExprKind::FieldAccess(b, _) | ExprKind::Cast(b, _) | ExprKind::UnOp(_, b) => {
            names_in(b, out)
        }
        ExprKind::BinOp(_, l, r) => names_in(l, out) && names_in(r, out),
        ExprKind::Call { callee, .. } => callee == "mem.size_of",
        _ => false,
    }
}

pub(crate) fn index_key(e: &Expr) -> String {
    if !names_in(e, &mut BTreeSet::new()) {
        return ANY_INDEX.to_string();
    }
    let (mut base, mut offset) = (e, 0i64);
    loop {
        match &base.kind {
            ExprKind::Int(n) => return format!("[|{}]", offset.wrapping_add(*n)),
            ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) => match (&l.kind, &r.kind) {
                (_, ExprKind::Int(n)) => {
                    offset = if *op == BinOp::Add {
                        offset.wrapping_add(*n)
                    } else {
                        offset.wrapping_sub(*n)
                    };
                    base = l;
                }
                (ExprKind::Int(n), _) if *op == BinOp::Add => {
                    offset = offset.wrapping_add(*n);
                    base = r;
                }
                _ => break,
            },
            _ => break,
        }
    }
    format!(
        "[{}|{}]",
        base.to_source().replace(['[', ']', '|'], "_"),
        offset
    )
}

pub(crate) fn reindexed(path: &str, name: &str, step: Option<i64>) -> Option<String> {
    if !path.contains('[') || !mentions(path, name) {
        return None;
    }
    let mut changed = false;
    let out: String = segments(path)
        .into_iter()
        .map(|seg| match index_parts(seg) {
            Some((base, offset)) if mentions(base, name) => {
                changed = true;
                match (step, offset.parse::<i64>()) {
                    (Some(by), Ok(at)) if base == name => {
                        format!("[{base}|{}]", at.wrapping_sub(by))
                    }
                    _ => ANY_INDEX.to_string(),
                }
            }
            _ => seg.to_string(),
        })
        .collect();
    changed.then_some(out)
}

pub(crate) fn portable(path: &str) -> String {
    segments(path)
        .into_iter()
        .map(|seg| match index_parts(seg) {
            Some((base, _)) if !base.is_empty() => ANY_INDEX,
            _ => seg,
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Outside {
    Zero,
    Entry(usize, String),
    Fresh(u32),
}

pub(crate) type OutSlot = BTreeMap<Outside, bool>;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Placement {
    pub(crate) kills: BTreeMap<(usize, String), BTreeSet<(usize, String)>>,
    pub(crate) kill_indices: BTreeMap<(usize, String), usize>,
    pub(crate) multi_kills: BTreeSet<(usize, String)>,
    pub(crate) counted: BTreeSet<crate::counts::Location>,
    pub(crate) retains: BTreeSet<crate::counts::Location>,
    pub(crate) balanced: BTreeSet<crate::counts::Location>,
    pub(crate) overwrites: BTreeSet<(usize, String, Option<i64>)>,
    pub(crate) uses: BTreeSet<(usize, String)>,
    pub(crate) exits: BTreeMap<(usize, String), OutSlot>,
    pub(crate) rets: BTreeMap<String, OutSlot>,
    pub(crate) cells: BTreeMap<(usize, String, String), OutSlot>,
    pub(crate) fresh_cells: BTreeMap<(u32, String), OutSlot>,
}

pub type Placements = BTreeMap<String, Placement>;

pub enum CountedOwner {
    Preserved,
    Replaced,
}

impl Placement {
    pub fn only_accesses(&self) -> bool {
        let mut rest = self.clone();
        rest.uses.clear();
        rest.overwrites.clear();
        rest == Self::default()
    }

    pub fn adds_entry_cells_to(&self, original: &Self) -> bool {
        if self.cells.is_empty()
            || self.cells.iter().any(|((i, _, _), slot)| {
                slot.is_empty()
                    || slot.iter().any(|(origin, dead)| {
                        *dead || !matches!(origin, Outside::Entry(j, _) if i == j)
                    })
            })
        {
            return false;
        }
        let mut rest = self.clone();
        rest.cells.clear();
        rest == *original
    }

    pub fn only_reads(&self, permitted: impl Fn(usize) -> bool) -> bool {
        self.uses.iter().all(|(i, _)| permitted(*i))
            && *self
                == Self {
                    uses: self.uses.clone(),
                    ..Self::default()
                }
    }

    pub fn counted_owner(&self, index: usize) -> Option<CountedOwner> {
        if self.counted.iter().any(|key| key.0 == index)
            || !self.balanced.iter().any(|key| key.0 == index)
        {
            return None;
        }
        let mut status = CountedOwner::Preserved;
        for key in self.kills.keys().filter(|key| key.0 == index) {
            let after = self.exits.get(key)?;
            if key.1.is_empty()
                || !is_exact(&key.1)
                || after.values().any(|dead| *dead)
                || !after.keys().any(|o| matches!(o, Outside::Fresh(_)))
            {
                return None;
            }
            status = CountedOwner::Replaced;
        }
        Some(status)
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        fn number(out: &mut Vec<u8>, value: usize) {
            out.extend_from_slice(&(value as u64).to_le_bytes());
        }

        fn text(out: &mut Vec<u8>, value: &str) {
            number(out, value.len());
            out.extend_from_slice(value.as_bytes());
        }

        fn place(out: &mut Vec<u8>, index: usize, path: &str) {
            number(out, index);
            text(out, path);
        }

        fn places(out: &mut Vec<u8>, set: &BTreeSet<(usize, String)>) {
            number(out, set.len());
            for (index, path) in set {
                place(out, *index, path);
            }
        }

        fn slot(out: &mut Vec<u8>, slot: &OutSlot) {
            number(out, slot.len());
            for (source, dead) in slot {
                match source {
                    Outside::Zero => out.push(0),
                    Outside::Entry(index, path) => {
                        out.push(1);
                        place(out, *index, path);
                    }
                    Outside::Fresh(id) => {
                        out.push(2);
                        out.extend_from_slice(&id.to_le_bytes());
                    }
                }
                out.push(u8::from(*dead));
            }
        }

        let Self {
            kills,
            kill_indices,
            multi_kills,
            counted,
            retains,
            balanced,
            overwrites,
            uses,
            exits,
            rets,
            cells,
            fresh_cells,
        } = self;
        let mut out = Vec::new();
        number(&mut out, kills.len());
        for ((index, path), guards) in kills {
            place(&mut out, *index, path);
            places(&mut out, guards);
        }
        number(&mut out, kill_indices.len());
        for ((index, path), arg) in kill_indices {
            place(&mut out, *index, path);
            number(&mut out, *arg);
        }
        places(&mut out, multi_kills);
        places(&mut out, uses);
        for cells in [counted, retains, balanced] {
            number(&mut out, cells.len());
            for (index, path, offset) in cells {
                place(&mut out, *index, path);
                out.extend_from_slice(&offset.to_le_bytes());
            }
        }
        number(&mut out, overwrites.len());
        for (index, path, offset) in overwrites {
            place(&mut out, *index, path);
            out.push(u8::from(offset.is_some()));
            if let Some(offset) = offset {
                out.extend_from_slice(&offset.to_le_bytes());
            }
        }
        number(&mut out, exits.len());
        for ((index, path), value) in exits {
            place(&mut out, *index, path);
            slot(&mut out, value);
        }
        number(&mut out, rets.len());
        for (path, value) in rets {
            text(&mut out, path);
            slot(&mut out, value);
        }
        number(&mut out, cells.len());
        for ((index, path, field), value) in cells {
            place(&mut out, *index, path);
            text(&mut out, field);
            slot(&mut out, value);
        }
        number(&mut out, fresh_cells.len());
        for ((id, field), value) in fresh_cells {
            out.extend_from_slice(&id.to_le_bytes());
            text(&mut out, field);
            slot(&mut out, value);
        }
        out
    }

    pub(crate) fn fresh_ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.rets
            .values()
            .chain(self.exits.values())
            .chain(self.cells.values())
            .chain(self.fresh_cells.values())
            .flat_map(BTreeMap::keys)
            .filter_map(|o| match o {
                Outside::Fresh(id) => Some(*id),
                _ => None,
            })
            .chain(self.fresh_cells.keys().map(|(id, _)| *id))
    }

    fn canonicalize_fresh(&mut self, mut fresh: usize) {
        type Signature = Vec<(u8, usize, bool)>;

        fn record<'a>(
            occurrences: &mut [Signature],
            kind: u8,
            slots: impl Iterator<Item = &'a OutSlot>,
        ) {
            for (index, slot) in slots.enumerate() {
                for (origin, dead) in slot {
                    if let Outside::Fresh(id) = origin {
                        occurrences[*id as usize].push((kind, index, *dead));
                    }
                }
            }
        }

        if fresh == 0 {
            return;
        }
        loop {
            let mut occurrences = vec![Signature::new(); fresh];
            record(&mut occurrences, 0, self.rets.values());
            record(&mut occurrences, 1, self.exits.values());
            record(&mut occurrences, 2, self.cells.values());
            record(&mut occurrences, 3, self.fresh_cells.values());

            let mut classes: BTreeMap<Signature, (usize, u32)> = BTreeMap::new();
            let mut remap = vec![None; fresh];
            let mut next = 0;
            for (id, positions) in occurrences.into_iter().enumerate() {
                if positions.is_empty() {
                    continue;
                }
                let (count, first) = classes.entry(positions).or_insert((0, next));
                if *count < 2 {
                    remap[id] = Some(next);
                    *count += 1;
                    next += 1;
                } else {
                    remap[id] = Some(*first);
                }
            }
            if next as usize == fresh {
                break;
            }

            let merge = |into: &mut OutSlot, from: OutSlot| {
                for (origin, dead) in from {
                    let origin = match origin {
                        Outside::Fresh(id) => Outside::Fresh(
                            remap[id as usize].expect("fresh origin has a signature"),
                        ),
                        other => other,
                    };
                    *into.entry(origin).or_default() |= dead;
                }
            };
            for slot in self
                .rets
                .values_mut()
                .chain(self.exits.values_mut())
                .chain(self.cells.values_mut())
            {
                let from = std::mem::take(slot);
                merge(slot, from);
            }
            for ((id, field), value) in std::mem::take(&mut self.fresh_cells) {
                if let Some(mapped) = remap[id as usize] {
                    merge(self.fresh_cells.entry((mapped, field)).or_default(), value);
                }
            }
            fresh = next as usize;
        }
    }

    fn map_kills(&mut self, map: impl Fn(String) -> String) {
        for ((i, path), guards) in std::mem::take(&mut self.kills) {
            self.kills
                .entry((i, map(path)))
                .and_modify(|prev| prev.retain(|x| guards.contains(x)))
                .or_insert(guards);
        }
        self.multi_kills = std::mem::take(&mut self.multi_kills)
            .into_iter()
            .map(|(i, path)| (i, map(path)))
            .collect();
    }

    pub(crate) fn coarsen(&mut self, fresh: usize) {
        self.canonicalize_fresh(fresh);
        self.uses = std::mem::take(&mut self.uses)
            .into_iter()
            .map(|(i, path)| (i, effect_path(path)))
            .collect();
        self.map_kills(effect_path);
        while self.kills.len() > KILL_LIMIT {
            let Some(depth) = coarsen_depth(self.kills.keys()) else {
                break;
            };
            self.map_kills(|path| coarsen_path(&path, depth));
        }
        self.multi_kills
            .retain(|k| !is_exact(&k.1) && self.kills.contains_key(k));
        while self.uses.len() > KILL_LIMIT {
            let Some(depth) = coarsen_depth(self.uses.iter()) else {
                break;
            };
            self.uses = std::mem::take(&mut self.uses)
                .into_iter()
                .map(|(i, path)| (i, coarsen_path(&path, depth)))
                .collect();
        }
    }
}
