use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::load::{self, LoadedWorkspace};
use word_hash::{record, DomainHasher, DOMAIN_PROOF};
use word_pkg::{PkgError, ResolvedWorkspace, WorkspaceGraph};
use word_verify::ProofOptions;

use super::{dependencies, CrateVerifyResult, WorkspaceVerifySummary};

pub(super) enum Mode<'a> {
    Verify {
        contracts: super::ContractPolicy,
        deny_warnings: bool,
        filter: Option<&'a str>,
    },
    Audit {
        verify: bool,
        agent_fmt: bool,
    },
}

impl Mode<'_> {
    fn key(self, inputs: &str) -> String {
        let mut hash = DomainHasher::new("WORD_WS_RECEIPT_6");
        hash.write_str(inputs);
        match self {
            Mode::Verify {
                contracts,
                deny_warnings,
                filter,
            } => {
                hash.write_str("verify");
                hash.write_bool(contracts.allow_weakening);
                hash.write_bool(contracts.lock.allow_safe_effects);
                hash.write_bool(contracts.lock.tests);
                hash.write_bool(contracts.lock.asserts);
                hash.write_bool(deny_warnings);
                hash.write_bool(filter.is_some());
                if let Some(name) = filter {
                    hash.write_str(name);
                }
            }
            Mode::Audit { verify, agent_fmt } => {
                hash.write_str("audit");
                hash.write_bool(verify);
                hash.write_bool(agent_fmt);
            }
        }
        hash.finish_hex()
    }
}

pub(super) struct Receipt {
    dir: PathBuf,
    key: String,
    inputs: String,
    sources: BTreeMap<PathBuf, (String, Option<String>)>,
    selections: Vec<Vec<PathBuf>>,
}

pub(super) struct Input {
    graph: WorkspaceGraph,
    root: Option<PathBuf>,
}

impl Input {
    pub fn load(path: &Path, target: &str, std_dir: Option<&Path>) -> Result<Self, PkgError> {
        let root = load::std_root(path, std_dir)?;
        let graph = load::workspace_graph(path, target, root.as_deref())?;
        Ok(Self { graph, root })
    }

    pub fn std_used(&self) -> Option<String> {
        load::std_used(&self.graph, self.root.as_deref())
    }

    pub fn resolve(self) -> Result<LoadedWorkspace, PkgError> {
        let std_used = self.std_used();
        let ws = ResolvedWorkspace::from_graph(self.graph)?;
        Ok(LoadedWorkspace { ws, std_used })
    }
}

pub(super) struct Conclusion {
    pub status: String,
    pub verdict: String,
    pub human_warnings: String,
    pub fields: String,
    pub unverified: Vec<String>,
}

fn inventory(dir: &Path, files: &mut BTreeSet<PathBuf>, all: bool) -> Option<()> {
    for entry in fs::read_dir(dir).ok()? {
        let entry = entry.ok()?;
        if matches!(
            entry.file_name().to_str(),
            Some(".git" | ".wordcache" | "target")
        ) {
            continue;
        }
        let kind = entry.file_type().ok()?;
        let path = entry.path();
        if kind.is_dir() {
            inventory(&path, files, all)?;
        } else if kind.is_file()
            && (all || path.ends_with("Word.toml") || path.extension().is_some_and(|e| e == "word"))
        {
            files.insert(path);
        } else if kind.is_symlink() {
            return None;
        }
    }
    Some(())
}

impl Receipt {
    pub fn new(
        mode: Mode,
        candidate: &Input,
        baseline: Option<&Input>,
        proof: &ProofOptions,
    ) -> Option<Self> {
        let dir = crate::single::cache_root(true)?;
        let mut hash = DomainHasher::new("WORD_WS_INPUTS_6");
        hash.write_str(record::build_id());
        hash.write_str(proof.solver_identity()?);
        hash.write_bool(proof.runtime_checks);
        hash.write_str(std::env::current_dir().ok()?.to_str()?);
        dependencies::hash_seed(&mut hash, &candidate.graph, candidate.root.as_deref())?;
        let mut sources = BTreeMap::new();
        let mut selections = Vec::new();
        let mut roots = BTreeMap::new();
        let mut signatures = Vec::new();
        for input in std::iter::once(candidate).chain(baseline) {
            let graph = &input.graph;
            let mut signature = DomainHasher::new("WORD_WS_TREE_2");
            let write_path = |hash: &mut DomainHasher, path: &Path| {
                let relative = path.strip_prefix(&graph.root_dir);
                hash.write_bool(relative.is_ok());
                hash.write_str(relative.unwrap_or(path).to_str()?);
                Some(())
            };
            signature.write_str(&graph.target);
            let mut files = BTreeSet::from([graph.root_dir.join("Word.toml")]);
            inventory(&graph.root_dir, &mut files, false)?;
            signature.write_bool(input.root.is_some());
            if let Some(root) = &input.root {
                signature.write_str(root.to_str()?);
                if !roots.contains_key(root) {
                    let mut std_files = BTreeSet::new();
                    inventory(root, &mut std_files, true)?;
                    roots.insert(root, std_files);
                }
                files.extend(roots[root].iter().cloned());
            }
            signature.write_u64(graph.topo_order.len() as u64);
            for name in &graph.topo_order {
                let spec = &graph.crates[name];
                dependencies::hash_spec(&mut signature, graph, name);
                signature.write_str(&spec.ident);
                write_path(&mut signature, &spec.root_dir)?;
                write_path(&mut signature, &spec.manifest_path)?;
                signature.write_bool(spec.supports_target(&graph.target));
                files.insert(spec.manifest_path.clone());
            }
            let selected = word_pkg::resolve::selected_sources(graph).ok()?;
            signature.write_u64(selected.len() as u64);
            for path in &selected {
                write_path(&mut signature, path)?;
                files.insert(path.clone());
            }
            selections.push(selected);
            signature.write_u64(files.len() as u64);
            for path in files {
                write_path(&mut signature, &path)?;
                let std_source = input
                    .root
                    .as_ref()
                    .is_some_and(|root| path.starts_with(root))
                    && path.extension().is_some_and(|ext| ext == "word");
                let digest = match sources.entry(path) {
                    std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let bytes = fs::read(entry.key()).ok()?;
                        let digest = if entry.key().ends_with("Word.toml") {
                            dependencies::manifest_digest(&bytes)?
                        } else {
                            word_hash::sha256_hex(&bytes)
                        };
                        let mut receipt = None;
                        if std_source {
                            let mut hash = DomainHasher::new("WORD_WS_LOCATIONS_1");
                            let mut spans = dependencies::hash_tokens(
                                &mut hash,
                                std::str::from_utf8(&bytes).ok()?,
                                0,
                            )?;
                            spans.pop();
                            for span in spans {
                                hash.write_u64(span.line as u64);
                                hash.write_u64(span.col as u64);
                            }
                            receipt = Some(hash.finish_hex());
                        }
                        entry.insert((digest, receipt))
                    }
                };
                signature.write_str(if std_source {
                    digest.1.as_ref()?
                } else {
                    &digest.0
                });
            }
            signatures.push(signature.finish_hex());
        }
        hash.write_str(candidate.graph.root_dir.to_str()?);
        hash.write_str(&signatures[0]);
        if let Some(base) = baseline.filter(|_| signatures[1] != signatures[0]) {
            hash.write_str(base.graph.root_dir.to_str()?);
            hash.write_str(&signatures[1]);
        }
        let inputs = hash.finish_hex();
        Some(Self {
            dir,
            key: mode.key(&inputs),
            inputs,
            sources,
            selections,
        })
    }

    pub fn matches_baseline(&self, ws: &ResolvedWorkspace) -> bool {
        self.selections
            .get(1)
            .is_some_and(|selected| self.matches(ws, selected))
    }

    fn matches(&self, ws: &ResolvedWorkspace, selected: &[PathBuf]) -> bool {
        let mut expected = selected.iter();
        for name in &ws.graph.topo_order {
            for (id, path) in &ws.crates[name].source_files {
                if Some(path) != expected.next()
                    || !ws.source_map.snapshot(*id).is_some_and(|source| {
                        self.sources.get(path).is_some_and(|digest| {
                            digest.0 == word_hash::sha256_hex(source.text().as_bytes())
                        })
                    })
                {
                    return false;
                }
            }
        }
        expected.next().is_none()
    }

    pub fn save_audit(
        &self,
        ws: &ResolvedWorkspace,
        functions: usize,
        fields: &str,
        warnings: &str,
    ) {
        if self.matches(ws, &self.selections[0]) {
            self.store_audit(&self.key, ws.crates.len(), functions, fields, warnings);
        }
    }

    pub fn write_audit(
        &self,
        verify: bool,
        agent_fmt: bool,
        crates: usize,
        functions: usize,
        fields: &str,
        warnings: &str,
    ) {
        let key = Mode::Audit { verify, agent_fmt }.key(&self.inputs);
        self.store_audit(&key, crates, functions, fields, warnings);
    }

    fn store_audit(
        &self,
        key: &str,
        crates: usize,
        functions: usize,
        fields: &str,
        warnings: &str,
    ) {
        let _ = record::write(
            &self.dir,
            DOMAIN_PROOF,
            key,
            b"audit-v3",
            [crates, functions, fields.len()],
            [fields, warnings, "\0", crate::trust::seed_notice()]
                .concat()
                .as_bytes(),
        );
    }

    pub fn read_audit(&self) -> Option<(usize, usize, String, String)> {
        let record = record::read(&self.dir, DOMAIN_PROOF, &self.key, b"audit-v3")?;
        let [crates, functions, len] = record.counts;
        let (fields, warnings) = std::str::from_utf8(&record.payload)
            .ok()?
            .split_at_checked(len)?;
        let (warnings, notice) = warnings.split_once('\0')?;
        crate::trust::replay_seed(notice);
        Some((crates, functions, fields.into(), warnings.into()))
    }

    pub fn save(
        &self,
        ws: &ResolvedWorkspace,
        summary: &WorkspaceVerifySummary,
        result: &Conclusion,
    ) -> Option<()> {
        if !self.matches(ws, &self.selections[0]) {
            return None;
        }
        let mut values = vec![
            crate::trust::seed_notice().to_owned(),
            result.status.clone(),
            result.verdict.clone(),
            result.human_warnings.clone(),
            result.fields.clone(),
        ];
        values.extend_from_slice(&result.unverified);
        for r in &summary.results {
            values.extend([
                r.crate_name.clone(),
                r.abi_hash.clone(),
                r.functions_verified.to_string(),
                r.proven_obligations.to_string(),
                r.eliminated_bounds_checks.to_string(),
                r.eliminated_div_checks.to_string(),
            ]);
        }
        if values.iter().any(|value| value.contains('\0')) {
            return None;
        }
        record::write(
            &self.dir,
            DOMAIN_PROOF,
            &self.key,
            b"workspace",
            [
                summary.results.len(),
                summary.total_functions(),
                result.unverified.len(),
            ],
            values.join("\0").as_bytes(),
        )
        .ok()
    }

    pub fn read(&self) -> Option<(WorkspaceVerifySummary, Conclusion)> {
        self.read_verification(&self.key)
    }

    pub fn verified(&self, ws: &ResolvedWorkspace) -> Option<(WorkspaceVerifySummary, Conclusion)> {
        if !self.matches(ws, &self.selections[0]) {
            return None;
        }
        [false, true].into_iter().find_map(|deny_warnings| {
            let key = Mode::Verify {
                contracts: Default::default(),
                deny_warnings,
                filter: None,
            }
            .key(&self.inputs);
            self.read_verification(&key)
        })
    }

    fn read_verification(&self, key: &str) -> Option<(WorkspaceVerifySummary, Conclusion)> {
        let record = record::read(&self.dir, DOMAIN_PROOF, key, b"workspace")?;
        let [crates, functions, warnings] = record.counts;
        let mut fields = std::str::from_utf8(&record.payload).ok()?.split('\0');
        let notice = fields.next()?;
        let result = Conclusion {
            status: fields.next()?.into(),
            verdict: fields.next()?.into(),
            human_warnings: fields.next()?.into(),
            fields: fields.next()?.into(),
            unverified: fields.by_ref().take(warnings).map(String::from).collect(),
        };
        let mut results = Vec::new();
        for _ in 0..crates {
            let crate_name = fields.next()?.to_owned();
            let abi_hash = fields.next()?.to_owned();
            let mut number = || fields.next()?.parse::<usize>().ok();
            let functions_verified = number()?;
            results.push(CrateVerifyResult {
                crate_name,
                abi_hash,
                functions_verified,
                cache_hits: functions_verified,
                proven_obligations: number()?,
                eliminated_bounds_checks: number()?,
                eliminated_div_checks: number()?,
                ..Default::default()
            });
        }
        let summary = WorkspaceVerifySummary {
            results,
            total_verify_us: 0,
        };
        if crates == 0 || fields.next().is_some() || functions != summary.total_functions() {
            return None;
        }
        crate::trust::replay_seed(notice);
        Some((summary, result))
    }
}
