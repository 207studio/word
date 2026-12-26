use std::collections::{BTreeMap, HashMap};

use word_ast::ast::{FnDecl, Program};

use crate::builtins::is_builtin_callee;
use crate::contract::{contract_hash, contract_hash_with_origin};
use crate::expand::Closure;
use crate::hasher::DomainHasher;
use crate::index::ProgramIndex;
use crate::refs::{collect_fn_sig_refs, SymbolRefs};
use crate::sealed;
use crate::stmt::hash_stmt;
use crate::DOMAIN_PROOF_V2;

/// Context passed to [`proof_unit_hash`].
///
/// Implemented for [`Program`] (full v2 soundness: resolves callee contracts AND transitively
/// hashes referenced structs, enums, resources, consts, and type aliases in deterministic
/// `BTreeMap` order) as well as [`HashMap<String, String>`] and [`BTreeMap<String, String>`]
/// for backward compatibility with contract-map callers.
pub trait ProofUnitContext: sealed::Sealed {}

impl ProofUnitContext for Program {}
impl ProofUnitContext for HashMap<String, String> {}
impl ProofUnitContext for BTreeMap<String, String> {}

/// Target pointer/address data-model class included in v2 proof cache keys so
/// 32-bit targets (`wasm32`) can never reuse 64-bit proofs.
pub fn target_data_model(target: &str) -> &'static str {
    if target.starts_with("wasm32") {
        "ptr32"
    } else {
        "ptr64"
    }
}

impl<'a> ProgramIndex<'a> {
    pub fn proof_unit_hash(&self, f: &FnDecl) -> String {
        self.proof_unit_hash_with_origin(f, f.mono_origin.as_deref())
    }

    fn proof_unit_hash_with_origin(&self, f: &FnDecl, mono_origin: Option<&str>) -> String {
        let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
        h.write_tag("PROOF_UNIT");
        h.write_str(&f.crate_name);
        h.write_bool(f.is_pub);
        h.write_str(&contract_hash_with_origin(f, mono_origin));

        let mut refs = SymbolRefs::default();
        collect_fn_sig_refs(f, &mut refs);

        let mut env = HashMap::new();
        for (idx, p) in f.params.iter().enumerate() {
            env.insert(p.name.clone(), format!("$p{}", idx));
        }
        let mut next_local = 0usize;

        h.write_tag("BODY");
        h.write_u64(f.body.len() as u64);
        for stmt in &f.body {
            hash_stmt(&mut h, stmt, &mut env, &mut next_local, &mut refs);
        }

        h.write_tag("SELF_SCC");
        let self_key = word_hir::canonical_key(&f.crate_name, &f.name);
        if refs.has_closure {
            let plans = self.plans.get_or_init(|| {
                let mut by_owner = BTreeMap::<String, Vec<_>>::new();
                if let Ok(elaboration) = word_hir::plan_closures(self.program) {
                    for (key, plan) in elaboration.closures {
                        by_owner.entry(key.owner_template).or_default().push(plan);
                    }
                }
                by_owner
            });
            if let Some(sites) = plans.get(&self_key) {
                h.write_tag("CLOSURE_PLANS");
                h.write_u64(sites.len() as u64);
                for site in sites {
                    hash_plan(&mut h, site, &mut refs, |id| u64::from(id.0));
                }
            } else {
                h.write_tag("UNRESOLVED_CLOSURES");
            }
        }
        if let Some(sum) = self.summaries.by_key.get(&self_key) {
            h.write_bool(sum.in_recursive_scc);
            h.write_u64(sum.scc_members.len() as u64);
            for m in &sum.scc_members {
                h.write_str(m);
            }
        } else {
            h.write_bool(false);
        }

        h.write_tag("context:program");
        self.expand_and_hash(&mut h, &mut refs, Closure::Proof);
        h.finish_hex()
    }

    pub fn proof_unit_hash_v2(
        &self,
        f: &FnDecl,
        target: &str,
        cap_hash: &str,
        dep_abi_hashes: &BTreeMap<String, String>,
    ) -> String {
        self.proof_unit_hash_v2_with_origin(
            f,
            f.mono_origin.as_deref(),
            target,
            cap_hash,
            dep_abi_hashes,
        )
    }

    pub fn proof_unit_hash_v2_with_origin(
        &self,
        f: &FnDecl,
        mono_origin: Option<&str>,
        target: &str,
        cap_hash: &str,
        dep_abi_hashes: &BTreeMap<String, String>,
    ) -> String {
        let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
        h.write_tag("PROOF_UNIT_V2");
        h.write_str(target);
        h.write_str(target_data_model(target));
        h.write_str(cap_hash);
        h.write_tag("DEP_ABIS");
        h.write_u64(dep_abi_hashes.len() as u64);
        for (dep_crate, abi_hash) in dep_abi_hashes {
            h.write_str(dep_crate);
            h.write_str(abi_hash);
        }
        h.write_tag("UNIT_DIGEST");
        h.write_str(&self.proof_unit_hash_with_origin(f, mono_origin));
        h.finish_hex()
    }
}

pub(crate) fn hash_plan(
    h: &mut DomainHasher,
    plan: &word_hir::ClosurePlan,
    refs: &mut SymbolRefs,
    mut local: impl FnMut(word_hir::LocalId) -> u64,
) {
    use crate::canon::{hash_effects, hash_strs, hash_type, hash_types};
    use crate::refs::collect_type_refs;
    h.write_str(&plan.key.owner_template);
    h.write_u64(plan.key.lexical_path.len() as u64);
    for component in &plan.key.lexical_path {
        h.write_u64(u64::from(*component));
    }
    hash_types(h, &plan.key.outer_substitution);
    crate::contract::hash_callable(h, &plan.signature);
    for input in &plan.signature.inputs {
        collect_type_refs(&input.ty, refs);
    }
    collect_type_refs(&plan.signature.result.ty, refs);
    h.write_u64(plan.call_kind as u64);
    hash_effects(h, &plan.effects);
    h.write_str(&plan.body_definition);
    h.write_u64(plan.captures.len() as u64);
    for capture in &plan.captures {
        h.write_u64(local(capture.source.root));
        h.write_u64(capture.source.fields.len() as u64);
        for index in &capture.source.fields {
            h.write_u64(*index as u64);
        }
        hash_strs(h, &capture.fields);
        h.write_u64(capture.mode as u64);
        hash_type(h, &capture.ty);
        collect_type_refs(&capture.ty, refs);
    }
}

fn hash_contract_map_context<'a, F>(lookup: F, h: &mut DomainHasher, refs: &SymbolRefs)
where
    F: Fn(&str) -> Option<&'a str>,
{
    h.write_tag("context:contract_map");
    h.write_tag("CALLEES");
    h.write_u64(refs.callees.len() as u64);
    for callee in &refs.callees {
        if let Some(ch) = lookup(callee.as_str()) {
            h.write_tag("callee_contract");
            h.write_str(callee);
            h.write_str(ch);
        } else if is_builtin_callee(callee) {
            h.write_tag("callee_builtin");
            h.write_str(callee);
        } else {
            h.write_tag("callee_unresolved");
            h.write_str(&format!("UNRESOLVED:{}", callee));
        }
    }
}

/// Computes the domain-separated SHA-256 proof-unit hash of a function:
/// schema version + `f.crate_name` + `f.is_pub` + contract hash + alpha-normalized body +
/// transitively referenced struct/enum/resource/const definitions + all callee contracts
/// (fail-closed with `"UNRESOLVED:<callee>"` for unknown non-builtin callees).
///
/// Accepts `&Program` (recommended v2) or `&HashMap<String, String>` (backward compatible).
pub fn proof_unit_hash<C: ProofUnitContext + ?Sized>(f: &FnDecl, prog: &C) -> String {
    if let sealed::ContextRef::Program(p) = prog.as_context() {
        return ProgramIndex::new(p).proof_unit_hash(f);
    }
    let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
    h.write_tag("PROOF_UNIT");
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(&contract_hash(f));

    let mut refs = SymbolRefs::default();
    collect_fn_sig_refs(f, &mut refs);

    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        env.insert(p.name.clone(), format!("$p{}", idx));
    }
    let mut next_local = 0usize;

    h.write_tag("BODY");
    h.write_u64(f.body.len() as u64);
    for stmt in &f.body {
        hash_stmt(&mut h, stmt, &mut env, &mut next_local, &mut refs);
    }

    match prog.as_context() {
        sealed::ContextRef::Program(_) => unreachable!(),
        sealed::ContextRef::HashMap(m) => {
            hash_contract_map_context(|k| m.get(k).map(String::as_str), &mut h, &refs)
        }
        sealed::ContextRef::BTreeMap(m) => {
            hash_contract_map_context(|k| m.get(k).map(String::as_str), &mut h, &refs)
        }
    }
    h.finish_hex()
}

/// Computes the full v2 mega-repo proof-unit hash incorporating compilation `target`,
/// capability policy digest `cap_hash`, upstream `dep_abi_hashes`, and the function's
/// full sound proof-unit digest.
pub fn proof_unit_hash_v2(
    f: &FnDecl,
    prog: &Program,
    target: &str,
    cap_hash: &str,
    dep_abi_hashes: &BTreeMap<String, String>,
) -> String {
    ProgramIndex::new(prog).proof_unit_hash_v2(f, target, cap_hash, dep_abi_hashes)
}
