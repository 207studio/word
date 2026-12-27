use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{FnDecl, Ownership, Program, Type};

use crate::{fn_canonical_key, CrateCapPolicy, EffectBudgetViolation, FnEffects};

pub const ENTRY: &str = "word_pal_v1_step";

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PalAudit {
    pub effects: BTreeSet<String>,
    pub services: BTreeSet<String>,
    pub system_calls: BTreeSet<String>,
    pub extern_calls: BTreeSet<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Constructor {
    effect: &'static str,
    service: Option<&'static str>,
}

pub type Constructors = BTreeMap<String, Constructor>;

pub fn constructors(kit: &Program) -> Constructors {
    kit.functions
        .iter()
        .filter_map(|f| {
            if f.crate_name != "word-pal"
                || !f.is_pub
                || f.is_extern_c
                || f.is_proof()
                || !f.type_params.is_empty()
            {
                return None;
            }
            let (effect, service) = match f.name.strip_prefix("word_pal__")? {
                "pal_arm" | "pal_cancel" => ("clock", Some("timer")),
                "pal_set_title" => ("os", Some("window")),
                "pal_open_read" | "pal_read" => ("fs", Some("read")),
                "pal_open_write" | "pal_write" => ("fs", Some("write")),
                "pal_close_file" => ("fs", None),
                "pal_connect" | "pal_receive" | "pal_send" | "pal_close_net" => {
                    ("net", Some("net"))
                }
                "pal_clipboard_read" | "pal_clipboard_write" => ("os", Some("clipboard")),
                _ => return None,
            };
            Some((fn_canonical_key(f), Constructor { effect, service }))
        })
        .collect()
}

impl Constructor {
    pub fn effect(self) -> &'static str {
        self.effect
    }
}

pub(super) fn system_call(name: &str) -> bool {
    matches!(
        name.split_once('.'),
        Some(("os" | "fs" | "net" | "clock" | "time" | "io", _))
    )
}

fn signature(f: &FnDecl) -> bool {
    f.is_pub
        && !f.is_proof()
        && f.type_params.is_empty()
        && f.requires.is_empty()
        && f.ret_ty == Type::I64
        && matches!(f.params.as_slice(), [p] if p.ownership == Ownership::Inout && p.refinement.is_none() && matches!(&p.ty, Type::Array(t, 8192) if **t == Type::I64))
}

#[derive(Default)]
pub struct Boundaries {
    pub entries: BTreeMap<String, PalAudit>,
    pub violations: Vec<EffectBudgetViolation>,
}

impl Boundaries {
    fn reject(&mut self, f: &FnDecl, effect: &str, via: Option<String>, hint: &str) {
        self.violations.push(EffectBudgetViolation {
            crate_name: if f.crate_name.is_empty() {
                "root".into()
            } else {
                f.crate_name.clone()
            },
            fn_name: f.name.clone(),
            effect: effect.to_string(),
            via_callee: via,
            span: f.span,
            fix_hint: hint.to_string(),
        });
    }

    pub(super) fn inspect(
        program: &Program,
        policy: &CrateCapPolicy,
        calls: &BTreeMap<String, BTreeSet<(String, bool)>>,
        effects: &BTreeMap<String, FnEffects>,
    ) -> Self {
        let mut result = Self::default();
        for f in &program.functions {
            if f.crate_name == "word-pal" && !policy.pal_constructors.is_empty() {
                if let Some(op) = policy.pal_constructors.get(&fn_canonical_key(f)) {
                    if !f.effects.iter().any(|e| e == op.effect) {
                        result.reject(
                            f,
                            op.effect,
                            None,
                            "declare the required effect on the PAL constructor",
                        );
                    }
                }
            }
            if f.name != ENTRY || !f.is_extern_c {
                continue;
            }
            let owner = if f.crate_name.is_empty() {
                "root"
            } else {
                &f.crate_name
            };
            let key = fn_canonical_key(f);
            let mut audit = PalAudit::default();
            audit.effects.extend(
                effects
                    .get(&key)
                    .into_iter()
                    .flat_map(|sources| sources.keys().map(|s| s.effect.clone())),
            );
            let valid = signature(f);
            if !valid {
                result.reject(
                    f,
                    "pal.abi",
                    None,
                    "export pub extern \"C\" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64",
                );
            }
            let allowed = |effect: &str| {
                audit.effects.contains(effect)
                    && f.effects.iter().any(|e| e == effect)
                    && policy
                        .budget_for_crate(owner)
                        .is_none_or(|b| b.contains(effect))
            };
            let foreign: BTreeSet<_> = program
                .extern_fns
                .iter()
                .map(|e| {
                    if e.crate_name.is_empty() {
                        e.name.clone()
                    } else {
                        format!("{}::{}", e.crate_name, e.name)
                    }
                })
                .chain(
                    program
                        .functions
                        .iter()
                        .filter(|callee| callee.is_extern_c && callee.name != ENTRY)
                        .map(fn_canonical_key),
                )
                .collect();
            let mut pending = vec![key.as_str()];
            let mut seen = BTreeSet::new();
            while let Some(node) = pending.pop() {
                if !seen.insert(node) {
                    continue;
                }
                if system_call(node) {
                    audit.system_calls.insert(node.to_owned());
                } else if foreign.contains(node) {
                    audit.extern_calls.insert(node.to_owned());
                } else if let Some(op) = policy.pal_constructors.get(node) {
                    if !f.effects.iter().any(|effect| effect == op.effect) {
                        result.reject(
                            f,
                            op.effect,
                            Some(node.to_owned()),
                            "declare the service effect on the PAL entry point",
                        );
                    } else if let Some(service) = op.service.filter(|_| allowed(op.effect)) {
                        audit.services.insert(service.to_owned());
                    }
                }
                if let Some(next) = calls.get(node) {
                    pending.extend(next.iter().map(|(name, _)| name.as_str()));
                }
            }
            if allowed("os") {
                audit.services.insert("window".into());
            }
            audit.services.insert("image".into());
            for call in audit.system_calls.iter().chain(&audit.extern_calls) {
                result.reject(
                    f,
                    "pal.boundary",
                    Some(call.clone()),
                    "use a PAL request instead of a direct system intrinsic or external function",
                );
            }
            result.entries.insert(owner.to_string(), audit);
        }
        result
    }
}
