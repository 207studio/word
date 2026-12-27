use crate::unit::UnitId;
use crate::{cap_policy_hash, fn_canonical_key, loop_plan, CallGraph, Frozen, RULES_VERSION};
use std::collections::{BTreeMap, BTreeSet};
use word_ast::{FnDecl, NodeKey};
use word_hash::{
    record, target_data_model, DependencyKind, DomainHasher, ProofBody, DOMAIN_PROOF,
    SCHEMA_VERSION,
};

#[derive(Clone)]
pub(crate) struct ProofKey {
    pub unit: UnitId,
    pub order: usize,
    pub digest: String,
    pub dependencies: String,
    pub reusable: bool,
}

struct Member {
    unit: UnitId,
    name: String,
    body: String,
    interface: String,
    env: String,
    dependencies: String,
    calls: BTreeSet<String>,
    reusable: bool,
}

fn node(h: &mut DomainHasher, node: &NodeKey) {
    h.write_u64(node.expansion_role.clone() as u64);
    let path = node.lexical_child_path.get(1..).unwrap_or_default();
    h.write_u64(path.len() as u64);
    for &part in path {
        h.write_u64(part.into());
    }
}

fn exits(h: &mut DomainHasher, f: &FnDecl, plans: &word_own::BodyPlan) {
    h.write_tag("ExitPlan");
    h.write_u64(plans.len() as u64);
    for plan in plans.values() {
        node(h, &plan.edge);
        h.write_u64(plan.kind as u64);
        for nodes in [&plan.transfer, &plan.live_flags] {
            h.write_u64(nodes.len() as u64);
            for n in nodes {
                node(h, n);
            }
        }
        h.write_u64(plan.cleanup_lifo.len() as u64);
        for action in &plan.cleanup_lifo {
            node(h, &action.binding);
            h.write_str(&action.type_key);
        }
        h.write_u64(plan.writebacks.len() as u64);
        for name in &plan.writebacks {
            let param = f.params.iter().position(|p| p.name == *name);
            h.write_u64(param.map_or(u64::MAX, |i| i as u64));
        }
    }
}

fn optional(h: &mut DomainHasher, value: Option<&String>) {
    h.write_bool(value.is_some());
    if let Some(s) = value {
        h.write_str(s);
    }
}

impl Frozen<'_> {
    fn environment(&self) -> String {
        let mut env = DomainHasher::new("WORD_ENV_3");
        for version in [
            record::build_id(),
            SCHEMA_VERSION,
            RULES_VERSION,
            "solver:bounded-v1",
            self.options.solver_identity().unwrap_or("z3-unavailable"),
            "synthesis:affine-v1",
            "intrinsics:checked-v2",
            "loans:last-use-v2",
            "abi:word-v3",
            &self.target,
            target_data_model(&self.target),
            &self.cap_policy.crate_name,
        ] {
            env.write_str(version);
        }
        let word_smt::SolverConfig {
            dpll_budget,
            max_dpll_depth,
            fm_work_budget,
            max_fm_ineqs,
            max_bb_depth,
            coi_dead_branch_limit,
        } = word_smt::SolverConfig::default();
        for limit in [
            dpll_budget,
            max_dpll_depth,
            fm_work_budget,
            max_fm_ineqs,
            max_bb_depth,
            coi_dead_branch_limit,
            loop_plan::ATOMS,
            loop_plan::RANKS,
            loop_plan::REMOVALS,
            loop_plan::LOOP_QUERIES,
            loop_plan::FUNCTION_QUERIES,
        ] {
            env.write_u64(limit as u64);
        }
        let functions = (0..self.program.functions.len()).map(UnitId::Function);
        let drops = (0..self.items.units.len()).map(|index| UnitId::Drop {
            index,
            instance: false,
        });
        let mut storage = Vec::new();
        for unit in functions.chain(drops) {
            let f = unit.declaration(self);
            if matches!(
                f.crate_name.as_str(),
                "std-alloc" | "std-collections" | "std-core"
            ) {
                let mut input =
                    ProofBody::new(f, f.mono_origin.as_deref(), &self.view.program.defs);
                let typed = self.typed_body(unit, &mut input).is_some();
                let inputs = self.program_index.proof_inputs(input, &BTreeSet::new());
                storage.push((inputs.body, inputs.dependencies, typed));
            }
        }
        storage.sort_unstable();
        env.write_tag("StorageImplementations");
        env.write_u64(storage.len() as u64);
        for (body, deps, typed) in storage {
            env.write_str(&body);
            env.write_str(&deps);
            env.write_bool(typed);
        }
        env.write_bool(self.options.runtime_checks);
        env.write_bool(crate::loop_replay::enabled());
        env.write_bool(crate::loop_replay::written_only());
        env.write_bool(crate::loop_replay::force_unknown());
        env.write_bool(
            self.program
                .functions
                .iter()
                .any(|f| f.effects.iter().any(|e| e == "raw_mem")),
        );
        env.write_dependency(DependencyKind::EffectPolicy);
        if !self.cap_policy.pal_constructors.is_empty() {
            env.write_str("PAL_V1");
            env.write_u64(self.cap_policy.pal_constructors.len() as u64);
            for (key, op) in &self.cap_policy.pal_constructors {
                env.write_str(key);
                env.write_str(op.effect());
            }
        }
        env.write_u64(self.cap_policy.sealed.len() as u64);
        for (name, effects) in &self.cap_policy.sealed {
            env.write_str(name);
            env.write_str(&cap_policy_hash(Some(effects)));
        }
        env.finish_hex()
    }

    fn summary(&self, key: &str) -> String {
        let mut h = DomainHasher::new("WORD_SUMMARY_3");
        h.write_str(key);
        let summary = self.view.program.summaries.by_key.get(key);
        h.write_bool(summary.is_some());
        if let Some(summary) = summary {
            h.write_bytes(&summary.canonical_bytes());
        }
        let placement = self.placed.placements.get(key);
        h.write_bool(placement.is_some());
        if let Some(placement) = placement {
            h.write_bytes(&placement.canonical_bytes());
        }
        let writes = self.param_writes.get(key);
        h.write_bool(writes.is_some());
        if let Some(writes) = writes {
            h.write_u64(writes.bits.len() as u64);
            for &bit in &writes.bits {
                h.write_bool(bit);
            }
        }
        let effects = self.fn_effects.get(key);
        h.write_bool(effects.is_some());
        if let Some(effects) = effects {
            h.write_u64(effects.len() as u64);
            for (source, via) in effects {
                h.write_str(&source.effect);
                h.write_str(&source.origin);
                optional(&mut h, source.via_type.as_ref());
                optional(&mut h, via.as_ref());
            }
        }
        optional(&mut h, self.items.generics.instances.get(key));
        optional(&mut h, self.items.generics.drop_types.get(key));
        h.finish_hex()
    }

    fn member(&self, unit: UnitId, base: &str, summaries: &mut BTreeMap<String, String>) -> Member {
        let f = unit.declaration(self);
        let name = fn_canonical_key(f);
        let owner = if f.crate_name.is_empty() {
            &self.cap_policy.crate_name
        } else {
            &f.crate_name
        };
        let budget = cap_policy_hash(self.cap_policy.budget_for_crate(owner));
        let (kind, origin) = match unit {
            UnitId::Function(_) => ("function", f.mono_origin.as_deref()),
            UnitId::Modular(_) => ("modular", f.mono_origin.as_deref()),
            UnitId::Drop {
                index,
                instance: true,
            } => (
                "drop-instance",
                Some(self.items.units[index].type_name.as_str()),
            ),
            UnitId::Drop { .. } => ("drop", f.mono_origin.as_deref()),
        };
        let env = record::digest(
            "WORD_ENV_3",
            &[
                base.as_bytes(),
                kind.as_bytes(),
                owner.as_bytes(),
                budget.as_bytes(),
            ],
        );
        let mut input = ProofBody::new(f, origin, &self.view.program.defs);
        let typed = self.typed_body(unit, &mut input).is_some();
        let mut edges = self
            .call_graph
            .edges
            .get(&name)
            .cloned()
            .unwrap_or_default();
        let mut deps = DomainHasher::new("WORD_READS_3");
        deps.write_tag("Termination");
        deps.write_bool(self.call_graph.is_recursive(&name));
        deps.write_u64(edges.len() as u64);
        for target in &edges {
            deps.write_str(target);
            deps.write_bool(self.call_graph.in_same_recursive_scc(&name, target));
        }
        for asked in [
            self.placed.asked.get(&name),
            self.param_writes.get(&name).map(|w| &w.callees),
        ] {
            deps.write_u64(asked.map_or(0, BTreeSet::len) as u64);
            for key in asked.into_iter().flatten() {
                deps.write_str(key);
                edges.insert(key.clone());
            }
        }
        if let Some(sum) = self.view.program.summaries.by_key.get(&name) {
            edges.extend(sum.scc_members.iter().cloned());
        }
        let inputs = self.program_index.proof_inputs(input, &edges);
        let selected = self.dep_abi_hashes.iter().filter(|(owner, _)| {
            owner.starts_with("target-source:")
                || inputs.owners.contains(*owner)
                || !inputs.complete
        });
        deps.write_u64(selected.clone().count() as u64);
        for (owner, hash) in selected {
            deps.write_dependency(if owner.starts_with("target-source:") {
                DependencyKind::TargetSource
            } else {
                DependencyKind::DependencyAbi
            });
            deps.write_str(owner);
            deps.write_str(hash);
        }
        let valid_ownership = self
            .items
            .own
            .get(&name)
            .is_none_or(|report| report.diags.is_empty())
            && self
                .placed
                .reports
                .get(&name)
                .is_none_or(|report| report.diags.is_empty());
        let mut body = DomainHasher::new("WORD_HIR_3");
        body.write_str(&inputs.body);
        if let Some(own) = self.items.own.get(&name) {
            exits(&mut body, f, &own.exits);
        }
        let mut leaf = |key: &str| {
            summaries
                .entry(key.to_owned())
                .or_insert_with(|| self.summary(key))
                .clone()
        };
        let interface = record::digest(
            "WORD_INTERFACE_3",
            &[inputs.contract.as_bytes(), leaf(&name).as_bytes()],
        );
        deps.write_str(&inputs.dependencies);
        deps.write_dependency(DependencyKind::Summary);
        deps.write_u64(inputs.calls.len() as u64);
        for key in &inputs.calls {
            deps.write_str(key);
            deps.write_str(&leaf(key));
        }
        Member {
            unit,
            name,
            body: body.finish_hex(),
            interface,
            env,
            dependencies: deps.finish_hex(),
            calls: inputs.calls,
            reusable: typed && inputs.complete && valid_ownership,
        }
    }

    pub(crate) fn proof_groups(&self, units: Vec<UnitId>) -> Vec<Vec<ProofKey>> {
        let base = self.environment();
        let mut summaries = BTreeMap::new();
        let members: Vec<_> = units
            .into_iter()
            .map(|unit| self.member(unit, &base, &mut summaries))
            .collect();
        let graph: BTreeMap<_, _> = members
            .iter()
            .map(|m| (m.name.clone(), m.calls.clone()))
            .collect();
        let (components, _) = CallGraph::components(&graph);
        let mut groups = BTreeMap::<usize, Vec<_>>::new();
        for (i, member) in members.into_iter().enumerate() {
            groups
                .entry(components[&member.name])
                .or_default()
                .push((i, member));
        }
        groups
            .into_values()
            .map(|mut members| {
                members.sort_by(|a, b| a.1.name.cmp(&b.1.name));
                let mut group = DomainHasher::new("WORD_SCC_3");
                group.write_u64(members.len() as u64);
                for (_, m) in &members {
                    group.write_str(&m.name);
                    group.write_str(&m.body);
                    group.write_str(&m.interface);
                    group.write_str(&m.env);
                    group.write_str(&m.dependencies);
                }
                let group = group.finish_hex();
                members
                    .into_iter()
                    .map(|(order, m)| {
                        let digest = record::digest(
                            DOMAIN_PROOF,
                            &[
                                m.env.as_bytes(),
                                m.name.as_bytes(),
                                m.body.as_bytes(),
                                m.interface.as_bytes(),
                                group.as_bytes(),
                                m.dependencies.as_bytes(),
                            ],
                        );
                        ProofKey {
                            order,
                            unit: m.unit,
                            digest,
                            dependencies: m.dependencies,
                            reusable: m.reusable,
                        }
                    })
                    .collect()
            })
            .collect()
    }
}
