use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::summary::compose_field_path;

const MAX_PATH_DEPTH: usize = 16;
const MAX_ATOMS: usize = 256;
const MAX_KEYS: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct AllocationSiteId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Atom {
    Param {
        param: usize,
        path: Rc<str>,
        exact: bool,
        current: bool,
    },
    Memory(usize),
    Site {
        id: AllocationSiteId,
        exact: bool,
    },
    Saturated,
}

pub(crate) type Atoms = BTreeSet<Atom>;
pub(crate) type Paths = BTreeMap<String, Atoms>;

impl Atom {
    pub fn param(param: usize) -> Self {
        Atom::Param {
            param,
            path: "".into(),
            exact: true,
            current: true,
        }
    }

    fn everything(param: usize) -> Self {
        Atom::Param {
            param,
            path: "".into(),
            exact: false,
            current: true,
        }
    }

    fn blurred(&self) -> Self {
        match self {
            Atom::Param {
                param,
                path,
                current,
                ..
            } => Atom::Param {
                param: *param,
                path: path.clone(),
                exact: false,
                current: *current,
            },
            Atom::Site { id, .. } => Atom::Site {
                id: *id,
                exact: false,
            },
            other => other.clone(),
        }
    }

    fn field(&self, rel: &str) -> Self {
        match self {
            Atom::Param {
                param,
                path,
                exact: true,
                current,
            } if !rel.is_empty() => {
                let full = compose_field_path(path, &[], rel);
                let kept = truncated(&full);
                Atom::Param {
                    param: *param,
                    path: kept.into(),
                    exact: kept.len() == full.len(),
                    current: *current,
                }
            }
            Atom::Site { id, .. } if !rel.is_empty() => Atom::Site {
                id: *id,
                exact: false,
            },
            other => other.clone(),
        }
    }
}

fn truncated(path: &str) -> &str {
    match path.match_indices('.').nth(MAX_PATH_DEPTH) {
        Some((i, _)) => &path[..i],
        None => path,
    }
}

pub(crate) fn prefixed(base: &str, rel: &str) -> String {
    truncated(&compose_field_path(base, &[], rel)).to_string()
}

pub(crate) fn under<'a>(key: &'a str, base: &str) -> Option<&'a str> {
    if base.is_empty() {
        return Some(key);
    }
    let rest = key.strip_prefix(base)?;
    if rest.is_empty() {
        Some(rest)
    } else {
        rest.strip_prefix('.')
    }
}

pub(crate) fn overlaps(a: &str, b: &str) -> bool {
    under(a, b).is_some() || under(b, a).is_some()
}

pub(crate) fn blur(set: &Atoms) -> Atoms {
    let mut out = Atoms::new();
    join_atoms(&mut out, set.iter().map(Atom::blurred));
    out
}

pub(crate) fn join_atoms(dst: &mut Atoms, src: impl IntoIterator<Item = Atom>) {
    dst.extend(src);
    if dst.len() < 2 {
        return;
    }
    let params = |set: &Atoms| -> BTreeSet<usize> {
        set.iter()
            .filter_map(|a| match a {
                Atom::Param { param, .. } => Some(*param),
                _ => None,
            })
            .collect()
    };
    let fields = dst
        .iter()
        .filter(|a| matches!(a, Atom::Param { .. }))
        .count();
    let whole: BTreeSet<usize> = if fields > MAX_ATOMS {
        params(dst)
    } else {
        dst.iter()
            .filter_map(|a| match a {
                Atom::Param {
                    param,
                    path,
                    exact: false,
                    ..
                } if path.is_empty() => Some(*param),
                _ => None,
            })
            .collect()
    };
    if !whole.is_empty() {
        dst.retain(|a| !matches!(a, Atom::Param { param, .. } if whole.contains(param)));
        dst.extend(whole.into_iter().map(Atom::everything));
    }
}

pub(crate) fn add_path(paths: &mut Paths, key: &str, set: &Atoms) {
    if set.is_empty() {
        return;
    }
    if !key.is_empty() && paths.get("").is_some_and(|s| s.contains(&Atom::Saturated)) {
        join_atoms(
            paths.entry(String::new()).or_default(),
            set.iter().map(Atom::blurred),
        );
        return;
    }
    join_atoms(
        paths.entry(key.to_string()).or_default(),
        set.iter().cloned(),
    );
    if paths.len() > MAX_KEYS {
        let mut all = flatten(paths);
        all.insert(Atom::Saturated);
        paths.clear();
        paths.insert(String::new(), all);
    }
}

pub(crate) fn join_paths(dst: &mut Paths, src: &Paths) {
    for (k, v) in src {
        add_path(dst, k, v);
    }
}

pub(crate) fn project(paths: &Paths, rel: &str) -> Paths {
    let mut out = Paths::new();
    for (k, v) in paths {
        if let Some(rest) = under(rel, k) {
            let set: Atoms = v.iter().map(|a| a.field(rest)).collect();
            add_path(&mut out, "", &set);
        } else if let Some(rest) = under(k, rel) {
            add_path(&mut out, rest, v);
        }
    }
    out
}

pub(crate) fn flatten(paths: &Paths) -> Atoms {
    let mut out = Atoms::new();
    for (k, v) in paths {
        if k.is_empty() {
            join_atoms(&mut out, v.iter().cloned());
        } else {
            join_atoms(&mut out, v.iter().map(Atom::blurred));
        }
    }
    out
}

pub(crate) fn carries(paths: &Paths, param: usize, path: &str) -> bool {
    paths.values().flatten().any(
        |a| matches!(a, Atom::Param { param: p, path: q, .. } if *p == param && overlaps(q, path)),
    )
}

pub(crate) fn params_of(set: &Atoms) -> BTreeSet<usize> {
    set.iter()
        .filter_map(|a| match a {
            Atom::Param { param, .. } => Some(*param),
            _ => None,
        })
        .collect()
}
