use std::collections::{BTreeMap, BTreeSet};

use word_ir::reloc::{Decision, Fragment, FragmentCache, Optimization, OriginTable, RelocFunc};
use word_ir::{FuncId, IrFunc, IrModule, StrId};

use word_ir::reloc::OPTIMIZATION_DOMAIN as OPT;

#[derive(Default)]
pub struct OptReport {
    pub hits: usize,
    pub pending: Vec<(String, Vec<u8>)>,
}

struct Saved {
    result: IrFunc,
    retry: Option<IrFunc>,
    record: Optimization,
}

#[derive(Default)]
struct Unit {
    key: Option<String>,
    saved: Option<Saved>,
    hit: bool,
    input: Option<RelocFunc>,
    input_digest: Option<String>,
    retry: Option<RelocFunc>,
    candidate: bool,
    shared: bool,
    visited: bool,
    fingerprint: Option<String>,
    decisions: BTreeMap<usize, Decision>,
}

pub(super) struct Pass<'a> {
    storage: &'a dyn FragmentCache,
    origins: &'a OriginTable,
    names: Vec<String>,
    functions: &'a BTreeMap<String, FuncId>,
    strings: &'a [word_ir::IrLiteral],
    units: Vec<Unit>,
    stable_before: bool,
}

impl Pass<'_> {
    fn capture(&self, func: &IrFunc) -> RelocFunc {
        RelocFunc::capture(
            func,
            &self.names,
            self.strings,
            &self.origins.names,
            &[],
            Vec::new(),
        )
    }

    pub(super) fn classify(&mut self, functions: &[IrFunc], recursive: &[bool], calls: &[usize]) {
        for (i, unit) in self.units.iter_mut().enumerate() {
            unit.candidate = !recursive[i] && calls[i] != 0;
            unit.shared = calls[i] > 1;
            if unit.key.is_none() {
                continue;
            }
            if unit.saved.is_none() {
                let input = RelocFunc::capture(
                    &functions[i],
                    &self.names,
                    self.strings,
                    &self.origins.names,
                    &[],
                    Vec::new(),
                );
                unit.input_digest =
                    Some(self.storage.digest(OPT, &[b"pre-inline", &input.bytes()]));
                unit.input = Some(input);
            }
            unit.fingerprint =
                unit.key
                    .as_ref()
                    .zip(unit.input_digest.as_ref())
                    .map(|(key, digest)| {
                        self.storage.digest(
                            OPT,
                            &[
                                b"candidate",
                                digest.as_bytes(),
                                key.as_bytes(),
                                &[unit.candidate as u8, unit.shared as u8],
                            ],
                        )
                    });
        }
    }

    pub(super) fn retry(&mut self, id: usize, body: &IrFunc) {
        let retry = self.capture(body);
        let unit = &mut self.units[id];
        if let Some(key) = &unit.key {
            unit.fingerprint = Some(self.storage.digest(
                OPT,
                &[
                    b"inline-body",
                    key.as_bytes(),
                    &[unit.shared as u8],
                    &retry.bytes(),
                ],
            ));
        }
        unit.retry = Some(retry);
    }

    pub(super) fn replay(
        &mut self,
        id: usize,
        stable: bool,
        caller: &mut IrFunc,
    ) -> Option<IrFunc> {
        if let Some(saved) = self.units[id].saved.take() {
            let data = saved.record;
            if data.stable_after == stable
                && data.candidate == self.units[id].candidate
                && data.shared == self.units[id].shared
                && data.decisions.iter().all(|d| {
                    self.functions.get(&d.name).is_some_and(|callee| {
                        let target = &self.units[callee.0 as usize];
                        (!target.candidate || target.visited == d.visited)
                            && (!d.accepted || target.candidate)
                            && target.fingerprint.as_ref() == Some(&d.digest)
                    })
                })
            {
                self.units[id].hit = true;
                self.units[id].visited = true;
                let before = std::mem::replace(caller, saved.result);
                if let Some(retry) = saved.retry {
                    self.retry(id, &retry);
                    return Some(retry);
                }
                return Some(before);
            }
        }
        self.units[id].visited = true;
        if self.units[id].key.is_some() && self.units[id].input.is_none() {
            self.units[id].input = Some(self.capture(caller));
        }
        None
    }

    pub(super) fn decision(&mut self, id: usize, callee: usize, accepted: bool) {
        if self.units[id].key.is_none() {
            return;
        }
        if let Some(prior) = self.units[id].decisions.get_mut(&callee) {
            prior.accepted |= accepted;
            return;
        }
        let Some(digest) = self.units[callee].fingerprint.clone() else {
            self.units[id].key = None;
            self.units[id].fingerprint = None;
            return;
        };
        let visited = self.units[callee].visited && callee != id;
        self.units[id].decisions.insert(
            callee,
            Decision {
                visited,
                name: self.names[callee].clone(),
                digest,
                accepted,
            },
        );
    }

    fn finish(mut self, functions: &mut [IrFunc], has_calls: bool, stable: bool) -> OptReport {
        let mut report = OptReport::default();
        for (id, func) in functions.iter_mut().enumerate() {
            if !has_calls {
                if let Some(saved) = self.units[id].saved.take() {
                    *func = saved.result;
                    self.units[id].hit = true;
                }
            }
            if self.units[id].hit {
                report.hits += 1;
                continue;
            }
            super::optimize_func(func, stable);
            let unit = std::mem::take(&mut self.units[id]);
            if let Some(key) = unit.key {
                let record = Optimization {
                    before_inline: unit.input,
                    input_digest: unit.input_digest,
                    retry: unit.retry,
                    stable_before: self.stable_before,
                    stable_after: stable,
                    candidate: unit.candidate,
                    shared: unit.shared,
                    decisions: unit.decisions.into_values().collect(),
                };
                let fragment = Fragment {
                    function: self.capture(func),
                    optimization: Some(record),
                };
                if let Some(bytes) = fragment.encode(self.storage, OPT, &key) {
                    report.pending.push((key, bytes));
                }
            }
        }
        report
    }
}

pub fn optimize_cached(
    module: &mut IrModule,
    storage: &dyn FragmentCache,
    lower: &BTreeMap<String, String>,
    origins: &OriginTable,
) -> Result<OptReport, String> {
    optimize_cached_selected(module, storage, lower, origins, &BTreeSet::new())
}

pub fn optimize_cached_selected(
    module: &mut IrModule,
    storage: &dyn FragmentCache,
    lower: &BTreeMap<String, String>,
    origins: &OriginTable,
    excluded: &BTreeSet<String>,
) -> Result<OptReport, String> {
    let stable_before = super::single_threaded(module);
    let has_calls = super::has_calls(module);
    let flags = [stable_before as u8, has_calls as u8];
    let names = module.functions.iter().map(|f| f.name.clone()).collect();
    let strings: BTreeMap<_, _> = module
        .strings
        .iter()
        .enumerate()
        .map(|(i, s)| (s, StrId(i as u32)))
        .collect();
    let mut units = Vec::with_capacity(module.functions.len());
    for f in &mut module.functions {
        let key = lower.get(&f.name).map(|lower| {
            storage.digest(
                OPT,
                &[b"release-v9", lower.as_bytes(), &flags, &[f.is_pub as u8]],
            )
        });
        let saved = key.as_ref().and_then(|key| {
            let entry = Fragment::load(storage, OPT, key)?;
            let mut record = entry.optimization?;
            if record.stable_before != stable_before
                || record.before_inline.is_some() != has_calls
                || record.input_digest.is_some() != has_calls
                || (!has_calls
                    && (record.stable_after != stable_before
                        || record.retry.is_some()
                        || record.candidate
                        || record.shared
                        || !record.decisions.is_empty()))
                || (record.retry.is_some() && !record.candidate)
            {
                return None;
            }
            let resolve = |r: RelocFunc| {
                for sig in &r.extern_sigs {
                    let i = module
                        .externs
                        .binary_search_by(|current| current.name.cmp(&sig.name))
                        .ok()?;
                    if &module.externs[i] != sig {
                        return None;
                    }
                }
                r.resolve(
                    &f.name,
                    f.id,
                    |name| module.fn_index.get(name).copied(),
                    |s| strings.get(s).copied(),
                    |s, i| origins.lookup(s, i),
                )
            };
            let result = resolve(entry.function)?;
            if result.leaf_const_ret != super::detect_leaf_const_ret(&result) {
                return None;
            }
            let retry = match record.retry.take() {
                Some(body) => Some(resolve(body)?),
                None => None,
            };
            if let Some(input) = record.before_inline.take() {
                *f = resolve(input)?;
            }
            Some(Saved {
                result,
                retry,
                record,
            })
        });
        if has_calls && saved.is_none() {
            super::prepare(f, stable_before);
        }
        units.push(Unit {
            key,
            input_digest: saved.as_ref().and_then(|s| s.record.input_digest.clone()),
            saved,
            ..Unit::default()
        });
    }
    let stable = stable_before || (has_calls && super::single_threaded(module));
    if has_calls {
        word_ir::verify::verify_bodies(module)
            .map_err(|e| format!("word-ir pre-inline verify failed:\n{}", e.join("\n")))?;
    }
    let mut pass = Pass {
        storage,
        origins,
        names,
        functions: &module.fn_index,
        strings: &module.strings,
        units,
        stable_before,
    };
    if has_calls {
        let order = super::inline::order(module);
        super::inline::expand(&mut module.functions, stable, order, Some(&mut pass));
    }
    let report = pass.finish(&mut module.functions, has_calls, stable);
    word_ir::live::compact(module, excluded)?;
    Ok(report)
}
