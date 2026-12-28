use std::collections::BTreeSet;
use std::path::Path;

use word_hash::{cap_policy_hash, record, DomainHasher, DOMAIN_PROOF};
use word_pkg::resolve::ResolvedWorkspace;
use word_verify::ProofOptions;

use crate::pipeline::generic_templates;
use crate::scheduler::Scheduler;
use crate::ws::{verify_with_layers, CrateVerifyResult, ProofLayers};

struct Dependencies<'a> {
    dir: &'a Path,
    fallback: Option<&'a record::ProofSource>,
    inputs: String,
}

impl<'a> Dependencies<'a> {
    fn new(ws: &ResolvedWorkspace, names: &[String], cache: &'a ProofLayers) -> Option<Self> {
        let dir = cache.dir.as_deref()?;
        if names.is_empty() {
            return None;
        }
        let mut inputs = DomainHasher::new("WORD_STD_INPUTS_3");
        for name in names {
            let spec = &ws.graph.crates[name];
            let unit = &ws.crates[name];
            inputs.write_str(name);
            inputs.write_str(&unit.crate_abi_hash);
            inputs.write_u64(spec.kind as u64);
            inputs.write_str(&cap_policy_hash(spec.allowed_effects.as_ref()));
            inputs.write_str(&cap_policy_hash(Some(&spec.sealed_effects)));
            inputs.write_u64(spec.deps.len() as u64);
            for dep in &spec.deps {
                inputs.write_str(dep);
            }
            inputs.write_u64(unit.source_files.len() as u64);
            for (id, path) in &unit.source_files {
                inputs.write_bytes(path.as_os_str().as_encoded_bytes());
                inputs.write_str(ws.source_map.snapshot(*id)?.text());
            }
        }
        Some(Self {
            dir,
            fallback: cache.fallback(names),
            inputs: inputs.finish_hex(),
        })
    }

    fn load(
        &self,
        key: &str,
        ws: &ResolvedWorkspace,
        names: &[String],
        proof: &ProofOptions,
    ) -> Option<Vec<CrateVerifyResult>> {
        let record = record::read(self.dir, DOMAIN_PROOF, key, self.inputs.as_bytes())
            .or_else(|| self.fallback?.read(key, self.inputs.as_bytes()))?;
        if record.counts != [0; 3] {
            return None;
        }
        let mut fields = std::str::from_utf8(&record.payload)
            .ok()?
            .split_terminator('\0');
        let used_z3 = match fields.next()? {
            "0" => false,
            "1" if proof.solver_stats().is_some() => true,
            _ => return None,
        };
        let mut results = Vec::with_capacity(names.len());
        for name in names {
            let unit = &ws.crates[name];
            let mut number = || fields.next()?.parse::<u32>().ok().map(|v| v as usize);
            let functions_verified = number()?;
            let runtime_checks = number()?;
            if runtime_checks != 0 && !proof.runtime_checks {
                return None;
            }
            let proven_obligations = number()?;
            let eliminated_bounds_checks = number()?;
            let eliminated_div_checks = number()?;
            let mut set = || {
                let mut entries = BTreeSet::new();
                loop {
                    let item = fields.next()?;
                    if item.is_empty() {
                        return Some(entries);
                    }
                    if !entries.insert(item.to_owned()) {
                        return None;
                    }
                }
            };
            results.push(CrateVerifyResult {
                crate_name: name.clone(),
                abi_hash: unit.crate_abi_hash.clone(),
                functions_verified,
                cache_hits: functions_verified,
                fresh_queries: 0,
                verify_us: 0,
                runtime_checks,
                proven_obligations,
                eliminated_bounds_checks,
                eliminated_div_checks,
                diagnostics: Vec::new(),
                templates: generic_templates(&unit.resolved_program),
                instantiated: set()?,
                checked: set()?,
                instances: set()?,
            });
        }
        if fields.next().is_some() {
            return None;
        }
        if used_z3 {
            proof.reuse_z3_proof();
        }
        Some(results)
    }

    fn save(&self, key: &str, results: &[CrateVerifyResult], used_z3: bool) {
        let mut payload = vec![if used_z3 { b'1' } else { b'0' }, 0];
        for result in results {
            if !result.diagnostics.is_empty() {
                return;
            }
            for n in [
                result.functions_verified,
                result.runtime_checks,
                result.proven_obligations,
                result.eliminated_bounds_checks,
                result.eliminated_div_checks,
            ] {
                payload.extend(n.to_string().bytes());
                payload.push(0);
            }
            for set in [&result.instantiated, &result.checked, &result.instances] {
                for item in set {
                    if item.is_empty() || item.contains('\0') {
                        return;
                    }
                    payload.extend(item.as_bytes());
                    payload.push(0);
                }
                payload.push(0);
            }
        }
        let _ = record::write(
            self.dir,
            DOMAIN_PROOF,
            key,
            self.inputs.as_bytes(),
            [0; 3],
            &payload,
        );
    }
}

pub(super) fn verify(
    ws: &ResolvedWorkspace,
    closure: &[String],
    target: &str,
    scheduler: &Scheduler,
    cache: &ProofLayers,
) -> Result<Vec<CrateVerifyResult>, String> {
    let check =
        |selected| verify_with_layers(ws, selected, target, scheduler, cache).map(|s| s.results);
    let Some((root, deps)) = closure.split_last().filter(|(name, _)| *name == "root") else {
        return check(closure);
    };
    let Some(summary) = Dependencies::new(ws, deps, cache) else {
        return check(closure);
    };
    let key = |proof: &ProofOptions| {
        let mut scope = DomainHasher::new("WORD_STD_SCOPE_3");
        scope.write_str(target);
        scope.write_str(proof.solver_identity()?);
        scope.write_bool(proof.runtime_checks);
        for name in deps {
            let spec = &ws.graph.crates[name];
            scope.write_str(name);
            scope.write_bytes(spec.root_dir.as_os_str().as_encoded_bytes());
        }
        Some(scope.finish_hex())
    };
    let proof = &scheduler.proof;
    let strict = ProofOptions::default();
    let cached = (!proof.is_default())
        .then(|| summary.load(&key(&strict)?, ws, deps, &strict))
        .flatten();
    let mut results = if let Some(results) = cached {
        results
    } else {
        let Some(key) = key(proof) else {
            return check(closure);
        };
        if let Some(results) = summary.load(&key, ws, deps, proof) {
            results
        } else {
            let results = check(deps)?;
            summary.save(&key, &results, proof.used_z3());
            results
        }
    };
    results.extend(check(std::slice::from_ref(root))?);
    Ok(results)
}
