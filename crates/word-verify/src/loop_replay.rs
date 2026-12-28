use crate::state::VerifyState;
use crate::{fn_canonical_key, UnitCx};
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;
use std::sync::OnceLock;
use word_ast::{Expr, FnDecl, Span, Stmt};
use word_smt::{Formula, LinExpr, ProveErr, SolverConfig};

#[derive(Debug)]
pub enum Property {
    Invariant(Expr),
    Measure(Expr),
}

type Location = (PathBuf, usize, usize);

#[derive(Default)]
pub struct Replay {
    pub properties: BTreeMap<Location, BTreeMap<usize, Property>>,
    pub written_only: bool,
    pub force_unknown: bool,
}

static REPLAY: OnceLock<Replay> = OnceLock::new();

pub fn install(replay: Replay) -> Result<(), &'static str> {
    REPLAY
        .set(replay)
        .map_err(|_| "loop replay already configured")
}

pub(crate) fn enabled() -> bool {
    REPLAY.get().is_some()
}

pub(crate) fn written_only() -> bool {
    REPLAY.get().is_some_and(|r| r.written_only)
}

pub(crate) fn force_unknown() -> bool {
    REPLAY.get().is_some_and(|r| r.force_unknown)
}

#[derive(Debug)]
pub(crate) struct Audit {
    location: String,
    span: Span,
    properties: &'static BTreeMap<usize, Property>,
    measures: Vec<(Expr, LinExpr)>,
    guard_checked: Cell<bool>,
    edge_checked: Cell<bool>,
    diagnostics: usize,
}

impl UnitCx<'_, '_> {
    fn replay_error(&mut self, f: &FnDecl, span: &Span, property: &str) {
        self.emit_fn_diag(
            f,
            "E_SHADOW_REPLAY",
            span,
            format!("could not independently prove original loop property: {property}"),
            Some(property.to_string()),
            "retain the original clause or strengthen the inductive facts".to_string(),
        );
    }

    pub(crate) fn replay_reachable(&self, state: &VerifyState) -> bool {
        if !self.work.charge(
            self.work_span,
            "loop reachability",
            state.path_conds.len() + 1,
        ) {
            return false;
        }
        self.fresh_queries.set(self.fresh_queries.get() + 1);
        let config = SolverConfig {
            coi_dead_branch_limit: usize::MAX,
            ..SolverConfig::default()
        };
        matches!(
            word_verify_logic::prove(
                &state.path_conds,
                &self.definitions,
                &Formula::False,
                &config
            ),
            Err(ProveErr::Counterexample(_))
        )
    }

    pub(crate) fn loop_audit(
        &mut self,
        f: &FnDecl,
        stmt: &Stmt,
        header: &VerifyState,
    ) -> Option<Audit> {
        let replay = REPLAY.get()?;
        if self.discovery.in_trial() {
            return None;
        }
        let span = stmt.span;
        let (_, file) = self.resolve_location(&f.crate_name, &span);
        let location = format!(
            "{file}\t{}\t{}\t{}",
            span.line,
            span.col,
            fn_canonical_key(f)
        );
        eprintln!("word3-loop\t{location}");
        let key = (std::fs::canonicalize(file).ok()?, span.line, span.col);
        let properties = replay.properties.get(&key)?;
        let mut audit = Audit {
            location,
            span,
            properties,
            measures: Vec::new(),
            guard_checked: Cell::new(false),
            edge_checked: Cell::new(false),
            diagnostics: self.diagnostics.len(),
        };
        let cx = self.isolated();
        let mut expressions: Vec<_> = properties
            .values()
            .map(|p| match p {
                Property::Invariant(e) | Property::Measure(e) => e.clone(),
            })
            .collect();
        if !crate::shadow::bind_loop_properties(f, &self.facts.path, &mut expressions) {
            self.replay_error(f, &span, "loop binding");
            return None;
        }
        for (property, e) in properties.values().zip(expressions) {
            let mut st = header.isolated();
            match property {
                Property::Invariant(_) => {
                    if !cx
                        .contract_formula(&e, &mut st, &HashMap::new())
                        .is_some_and(|goal| cx.prove(&st.path_conds, &goal).is_ok())
                    {
                        self.replay_error(f, &span, &format!("inv {}", e.to_source()));
                    }
                }
                Property::Measure(_) => {
                    if let Some(before) = cx.expr_to_lin(&e, &st, &HashMap::new()) {
                        audit.measures.push((e, before));
                    } else {
                        self.replay_error(f, &span, &format!("dec {}", e.to_source()));
                    }
                }
            }
        }
        Some(audit)
    }

    pub(crate) fn loop_audit_guard(
        &mut self,
        f: &FnDecl,
        audit: &Option<Audit>,
        guarded: &VerifyState,
    ) {
        let Some(audit) = audit else { return };
        let cx = self.isolated();
        let st = guarded.isolated();
        if !cx.replay_reachable(&st) {
            self.replay_error(f, &audit.span, "reachable loop body");
        }
        for (e, before) in &audit.measures {
            let goal = Formula::ge(before.clone(), LinExpr::constant(0));
            if cx.prove(&st.path_conds, &goal).is_err() {
                self.replay_error(f, &audit.span, &format!("dec {}", e.to_source()));
            }
        }
        audit.guard_checked.set(true);
    }

    pub(crate) fn loop_audit_edge(
        &mut self,
        f: &FnDecl,
        audit: &Option<Audit>,
        edge: &VerifyState,
        roots: &HashSet<String>,
    ) {
        let Some(audit) = audit else { return };
        let cx = self.isolated();
        let st = edge.isolated();
        if !audit.measures.is_empty() && !cx.replay_reachable(&st) {
            self.replay_error(f, &audit.span, "reachable back-edge");
        }
        let view = st.scoped_for_contract(roots);
        for (e, before) in &audit.measures {
            let proved = cx
                .expr_to_lin(e, &view, &HashMap::new())
                .is_some_and(|after| {
                    let strict = Formula::lt(after, before.clone());
                    cx.prove(&st.path_conds, &strict).is_ok()
                        && (audit.guard_checked.get()
                            || cx
                                .prove(
                                    &st.path_conds,
                                    &Formula::ge(before.clone(), LinExpr::constant(0)),
                                )
                                .is_ok())
                });
            if !proved {
                self.replay_error(f, &audit.span, &format!("dec {}", e.to_source()));
            }
        }
        audit.edge_checked.set(true);
    }

    pub(crate) fn loop_audit_end(&mut self, f: &FnDecl, audit: &Option<Audit>) {
        let Some(audit) = audit else { return };
        if !audit.measures.is_empty() && !(audit.guard_checked.get() && audit.edge_checked.get()) {
            self.replay_error(f, &audit.span, "missing rank obligation");
        }
        if self.diagnostics.len() == audit.diagnostics {
            for (index, property) in audit.properties {
                let kind = match property {
                    Property::Invariant(_) => "inv",
                    Property::Measure(_) => "dec",
                };
                eprintln!("word3-replay\t{}\t{index}\t{kind}", audit.location);
            }
        }
    }
}
