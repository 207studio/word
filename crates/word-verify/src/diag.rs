use std::collections::BTreeMap;
use word_ast::{edits_json, json_escape, EditCandidate, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagCause {
    Semantic,
    RealCounterexample,
    ContractCounterexample,
    InsufficientInvariant,
    SolverBudgetExceeded,
    UnsupportedTheory,
    UnconfirmedCounterexample,
}

impl DiagCause {
    pub fn as_str(self) -> &'static str {
        match self {
            DiagCause::Semantic => "semantic",
            DiagCause::RealCounterexample => "real_counterexample",
            DiagCause::ContractCounterexample => "contract_counterexample",
            DiagCause::InsufficientInvariant => "insufficient_invariant",
            DiagCause::SolverBudgetExceeded => "solver_budget_exceeded",
            DiagCause::UnsupportedTheory => "unsupported_theory",
            DiagCause::UnconfirmedCounterexample => "unconfirmed_counterexample",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub code: &'static str,
    pub cause: DiagCause,
    pub crate_name: String,
    pub owner_crate: String,
    pub file: String,
    pub function: String,
    pub line: usize,
    pub col: usize,
    pub span: Span,
    pub message: String,
    pub violated_contract: Option<String>,
    pub counterexample: Option<BTreeMap<String, i128>>,
    pub known: Vec<String>,
    pub missing: Option<String>,
    pub repair_hint: String,
    pub fix_hint: Option<String>,
    pub edits: Vec<EditCandidate>,
}

impl Diagnostic {
    pub(crate) fn record_loop_products(&mut self, st: &crate::state::VerifyState) {
        use word_smt::{Formula, LinExpr};
        let names: BTreeMap<_, _> = st
            .ssa_map
            .iter()
            .filter(|(name, _)| !name.starts_with(['$', '_']) && !name.contains(['#', '$']))
            .map(|(name, ssa)| (ssa.as_str(), name.as_str()))
            .collect();
        let visible = |term: &LinExpr| names.get(crate::state::single_var(term)?).copied();
        for (a, b, product) in st.mul_terms.iter() {
            let (Some(a), Some(b)) = (visible(a), visible(b)) else {
                continue;
            };
            for key in st.loop_entries.keys() {
                let Some(name) = names.get(key.as_str()) else {
                    continue;
                };
                let eq = Formula::eq(LinExpr::var(key), LinExpr::var(product));
                if st
                    .path_conds
                    .iter()
                    .any(|fact| crate::prove::same_formula(fact, &eq))
                {
                    self.known.push(format!("{name} == {a} * {b}"));
                }
            }
        }
    }

    pub fn effect(&self) -> Option<&str> {
        if self.code != "E_CAP_BUDGET_EXCEEDED" {
            return None;
        }
        self.missing.as_deref()
    }

    pub fn classification(&self) -> &'static str {
        use DiagCause::*;
        match (self.cause, self.code) {
            (SolverBudgetExceeded, _) | (_, "E_VERIFY_BUDGET") => "budget_exceeded",
            (RealCounterexample | ContractCounterexample, _) => "counterexample",
            (InsufficientInvariant | UnsupportedTheory | UnconfirmedCounterexample, _)
            | (_, "E_PROOF_UNKNOWN" | "E_BOUNDS_UNPROVEN" | "E_MEM_BOUNDS_UNPROVEN") => {
                "solver_incomplete"
            }
            (Semantic, "E_CONTRACT_UNDECIDABLE" | "E_POSTCOND_UNPROVEN")
                if self.violated_contract.is_some() =>
            {
                "solver_incomplete"
            }
            (Semantic, _) => "semantic",
        }
    }

    pub(crate) fn fatal_semantic_error(&self) -> bool {
        self.cause == DiagCause::Semantic
            && matches!(
                self.code,
                "E_ALIAS_CONFLICT"
                    | "E_MISSING_RETURN"
                    | "E_TYPE_MISMATCH"
                    | "E_ARITY_MISMATCH"
                    | "E_UNDEFINED_VAR"
                    | "E_UNKNOWN_FN"
                    | "E_UNKNOWN_FIELD"
                    | "E_UNKNOWN_STRUCT"
                    | "E_UNKNOWN_VARIANT"
                    | "E_USE_AFTER_MOVE"
                    | "E_PARTIAL_MOVE"
                    | "E_USE_AFTER_FREE"
                    | "E_STACK_ESCAPE"
                    | "E_VIEW_MUTATE"
                    | "E_RESOURCE_LEAK"
                    | "E_DROP_TEMP"
                    | "E_UNSUPPORTED_DROP"
                    | "E_EXIT_PLAN"
            )
    }

    pub(crate) fn proof_failure(&self) -> bool {
        matches!(
            self.classification(),
            "counterexample" | "solver_incomplete"
        ) || matches!(
            self.code,
            "E_POSTCOND_FAIL"
                | "E_PRECOND_FAIL"
                | "E_ASSERT_FAIL"
                | "E_DIV_BY_ZERO"
                | "E_INT_OVERFLOW"
                | "E_SLICE_BOUNDS"
        )
    }

    pub fn fn_name(&self) -> &str {
        &self.function
    }

    pub fn hint(&self) -> &str {
        self.fix_hint.as_deref().unwrap_or(&self.repair_hint)
    }

    pub fn to_json(&self) -> String {
        let ce = match &self.counterexample {
            Some(map) => {
                let items: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("\"{}\": {}", json_escape(k), v))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            None => "null".to_string(),
        };
        let vc = match &self.violated_contract {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        let known_json: Vec<String> = self
            .known
            .iter()
            .map(|k| format!("\"{}\"", json_escape(k)))
            .collect();
        let missing_json = match &self.missing {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        let fh = match &self.fix_hint {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        let message = json_escape(&self.message);
        let effect = self
            .effect()
            .map(|v| format!(r#""effect": "{}", "#, json_escape(v)))
            .unwrap_or_default();
        format!(
            concat!(
                r#"{{"schema": "word.diagnostic.v3", "code": "{}", "cause": "{}", "classification": "{}", "#,
                r#""crate": "{}", "file": "{}", "fn": "{}", "line": {}, "col": {}, "#,
                r#"{}"message": "{}", "msg": "{}", "violated": {}, "counterexample": {}, "#,
                r#""known": [{}], "missing": {}, "repair_hint": "{}", "fix_hint": {}, "#,
                r#""trust_assumptions": [], "edits": {}}}"#,
            ),
            json_escape(self.code),
            self.cause.as_str(),
            self.classification(),
            json_escape(&self.crate_name),
            json_escape(&self.file),
            json_escape(&self.function),
            self.line,
            self.col,
            effect,
            message,
            message,
            vc,
            ce,
            known_json.join(", "),
            missing_json,
            json_escape(&self.repair_hint),
            fh,
            edits_json(&self.edits),
        )
    }
}

#[derive(Debug, Clone, Default)]
pub struct VerifyReport {
    pub runtime_checks: word_hir::RuntimeChecks,
    pub total_functions: usize,
    pub cached_hits: usize,
    pub fresh_queries: usize,
    pub proven_obligations: usize,
    pub eliminated_bounds_checks: usize,
    pub eliminated_div_checks: usize,
    #[allow(dead_code)]
    pub proof_hashes: BTreeMap<String, String>,
    pub diagnostics: Vec<Diagnostic>,
    pub warnings: Vec<Diagnostic>,
}

#[derive(Default)]
pub(crate) struct FloatWitness {
    pub(crate) values: BTreeMap<String, i128>,
    pub(crate) known: Vec<String>,
}

impl FloatWitness {
    pub(crate) fn message(&self, mut message: String) -> String {
        for (key, bits) in &self.values {
            let (name, width, value) = if let Some(name) = key.strip_suffix(".f32_bits") {
                let Ok(raw) = u32::try_from(*bits) else {
                    continue;
                };
                (name, "f32", format!("{:?}", f32::from_bits(raw)))
            } else if let Some(name) = key.strip_suffix(".f64_bits") {
                let Ok(raw) = u64::try_from(*bits) else {
                    continue;
                };
                (name, "f64", format!("{:?}", f64::from_bits(raw)))
            } else {
                continue;
            };
            let decoded = match value.as_str() {
                "inf" => "+Inf",
                "-inf" => "-Inf",
                other => other,
            };
            message.push_str(&format!(", {name} = {decoded} ({width}_bits={bits})"));
        }
        message
    }

    pub(crate) fn describe(&mut self, name: &str, value: f64, single: bool) {
        let width = if single { "f32" } else { "f64" };
        let decoded = if value == f64::INFINITY {
            "+inf".to_owned()
        } else if single {
            format!("{:?}", value as f32)
        } else {
            format!("{value:?}")
        };
        self.known.push(format!("{name} = {decoded} ({width})"));
    }

    pub(crate) fn float(&mut self, name: String, value: f64, single: bool) {
        self.describe(&name, value, single);
        if value.is_finite()
            && value.fract() == 0.0
            && value.abs() <= u64::MAX as f64
            && value.to_bits() != (-0.0f64).to_bits()
        {
            self.values.insert(name, value as i128);
        } else {
            let (width, bits) = if single {
                ("f32", u64::from((value as f32).to_bits()))
            } else {
                ("f64", value.to_bits())
            };
            self.values
                .insert(format!("{name}.{width}_bits"), i128::from(bits));
        }
    }
}
