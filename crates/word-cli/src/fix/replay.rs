use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;
use word_ast::{Applicability, EditCandidate, Program, Stmt, StmtKind};
use word_hash::ProgramIndex;
use word_pkg::{PkgError, PkgErrorCode, ResolvedWorkspace};
use word_verify::Diagnostic;

use super::{plan, snapshot::Snapshot, spec_lock};
use crate::json::{contract_projection_json, diag_to_json, Issue};
use crate::trust::Trust;
use crate::{load, load_source_with_imports, single, ws, LoadError};

#[derive(Clone, PartialEq, Eq)]
pub struct Problem {
    pub code: String,
    pub function: String,
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
    pub edits: Vec<EditCandidate>,
    pub json: String,
}

impl Problem {
    pub(super) fn issue(issue: Issue) -> Self {
        Self {
            code: issue.code.into(),
            function: issue.fn_name.unwrap_or_default().into(),
            file: issue.file.unwrap_or_default().into(),
            line: issue.line.unwrap_or_default(),
            col: issue.col.unwrap_or_default(),
            message: issue.message.into(),
            json: issue.json(),
            edits: issue.edits,
        }
    }

    fn diagnostic(d: Diagnostic) -> Self {
        Self {
            json: diag_to_json(&d),
            code: d.code.into(),
            function: d.function,
            file: d.file,
            line: d.line,
            col: d.col,
            message: d.message,
            edits: d.edits,
        }
    }

    fn authorizes(&self, function: &str, effect: &str) -> bool {
        plan::effect_code(&self.code)
            && self.function == function
            && self.edits.iter().any(|edit| {
                edit.applicability == Applicability::Certain && plan::effect(edit) == Some(effect)
            })
    }

    fn key(&self, insertions: &[plan::Insertion]) -> (&str, &str, &str, usize, usize, &str) {
        let shift = insertions
            .iter()
            .filter(|i| i.file == self.file && i.line == self.line && i.col <= self.col)
            .map(|i| i.width)
            .sum::<usize>();
        (
            &self.file,
            &self.function,
            &self.code,
            self.line,
            self.col + shift,
            &self.message,
        )
    }
}

pub(super) fn strip_loop_proofs(body: &mut [Stmt]) {
    for stmt in body {
        match &mut stmt.kind {
            StmtKind::While {
                decreases,
                invariants,
                body,
                test_prefix,
                ..
            } => {
                *decreases = None;
                invariants.clear();
                strip_loop_proofs(test_prefix);
                strip_loop_proofs(body);
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                strip_loop_proofs(then_body);
                strip_loop_proofs(else_body);
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                for arm in arms {
                    strip_loop_proofs(&mut arm.body);
                }
            }
            _ => (),
        }
    }
}

#[derive(PartialEq, Eq)]
struct Semantics {
    paths: Vec<PathBuf>,
    api: String,
    bodies: Vec<(u32, String, String)>,
    effects: Vec<Vec<u8>>,
    locals: Vec<Vec<word_hir::HirTy>>,
    drop_targets: Vec<Option<word_hir::DefId>>,
    trust: Trust,
}

#[derive(PartialEq, Eq)]
struct Declaration {
    name: String,
    effects: Vec<String>,
    measure: Option<String>,
}

impl Semantics {
    fn of(program: &Program, paths: Vec<PathBuf>, entry: &Path) -> (Self, Vec<Declaration>) {
        let mut declarations = Vec::new();
        let mut normalized = program.clone();
        for f in normalized.functions.iter_mut().filter(|f| !f.is_proof()) {
            strip_loop_proofs(&mut f.body);
            if paths
                .get(f.span.file_id as usize)
                .is_some_and(|p| p == entry)
            {
                declarations.push(Declaration {
                    name: f.name.clone(),
                    effects: f.effects.clone(),
                    measure: f.decreases.take().map(|expr| expr.to_source()),
                });
                f.effects.retain(|e| !plan::safe_effect(e));
            }
        }
        for d in &mut normalized.drops {
            strip_loop_proofs(&mut d.body);
        }
        let hir = word_hir::build_hir(&normalized);
        let index = ProgramIndex::with_hir(&normalized, &hir);
        (
            Self {
                paths,
                api: contract_projection_json(&normalized),
                bodies: normalized
                    .functions
                    .iter()
                    .map(|f| (f.span.file_id, f.name.clone(), index.proof_unit_hash(f)))
                    .collect(),
                locals: hir
                    .fns
                    .iter()
                    .map(|f| &f.locals)
                    .chain(hir.drops.iter().map(|d| &d.locals))
                    .map(|locals| locals.iter().map(|local| local.ty.clone()).collect())
                    .collect(),
                drop_targets: hir.drops.iter().map(|d| d.target).collect(),
                effects: hir
                    .summaries
                    .by_key
                    .values()
                    .map(|s| s.canonical_bytes())
                    .collect(),
                trust: Trust::of_program(program),
            },
            declarations,
        )
    }
}

#[derive(Default, PartialEq, Eq)]
pub struct Review {
    pub problems: Vec<Problem>,
    pub trust: Trust,
    pub exit: i32,
    pub proof_only: bool,
    pub(super) unverified: Vec<String>,
    semantics: Option<Semantics>,
    declarations: Vec<Declaration>,
}

impl Review {
    fn load(error: LoadError) -> Self {
        let issue = Issue::load(&error);
        let exit = match &error {
            LoadError::Io { .. } => 4,
            LoadError::Pkg(e) => match e.code {
                PkgErrorCode::ManifestIo => 4,
                PkgErrorCode::InvalidEntry
                | PkgErrorCode::ManifestParse
                | PkgErrorCode::TargetUnsupported
                | PkgErrorCode::DepMissing => 2,
                _ => 1,
            },
            LoadError::Parse { .. } => 1,
        };
        Self {
            exit,
            problems: vec![Problem::issue(issue)],
            ..Self::default()
        }
    }

    pub(super) fn summary(&self) -> Self {
        Self {
            exit: self.exit,
            problems: self.problems.clone(),
            trust: self.trust.clone(),
            unverified: self.unverified.clone(),
            ..Self::default()
        }
    }

    fn package(error: PkgError) -> Self {
        Self::load(LoadError::pkg(error))
    }

    pub(super) fn rejected(diagnostics: Vec<Diagnostic>) -> Self {
        let exit = if diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
        {
            3
        } else {
            1
        };
        let proof_only = !diagnostics.is_empty()
            && diagnostics.iter().all(|d| {
                matches!(d.classification(), "counterexample" | "solver_incomplete")
                    || matches!(
                        d.code,
                        "E_POSTCOND_FAIL"
                            | "E_POSTCOND_UNPROVEN"
                            | "E_PRECOND_FAIL"
                            | "E_ASSERT_FAIL"
                            | "E_RANGE_WRITE"
                            | "E_INT_OVERFLOW"
                            | "E_DIV_BY_ZERO"
                            | "E_SLICE_BOUNDS"
                            | "E_SHIFT_OVERFLOW"
                            | "E_NARROW_OVERFLOW"
                            | "E_REFINEMENT_FAIL"
                    )
            });
        let mut seen = BTreeSet::new();
        Self {
            exit,
            proof_only,
            problems: diagnostics
                .into_iter()
                .filter(|d| {
                    seen.insert((
                        d.code,
                        crate::json::relative_file(&d.file).to_owned(),
                        d.line,
                        d.col,
                        d.function.clone(),
                        d.message.clone(),
                    ))
                })
                .map(Problem::diagnostic)
                .collect(),
            ..Self::default()
        }
    }

    fn verification_issues(mut diagnostics: Vec<Diagnostic>, locked: bool) -> Self {
        if locked {
            crate::qualify_locked_hints(&mut diagnostics);
        }
        Self::rejected(diagnostics)
    }

    fn single(outcome: Result<single::Checked, single::Failure>, locked: bool) -> Self {
        match outcome {
            Ok(checked) => Self {
                trust: checked.trust,
                unverified: checked.unverified,
                ..Self::default()
            },
            Err(single::Failure::Rejected {
                trust,
                diagnostics,
                unverified,
                ..
            }) => Self {
                trust: *trust,
                unverified,
                ..Self::verification_issues(diagnostics, locked)
            },
            Err(single::Failure::Load(e)) => Self::load(e),
        }
    }

    pub fn weakened(&self) -> bool {
        self.problems.iter().any(|p| p.code == "E_SPEC_WEAKENED")
    }

    pub fn parsed(&self) -> bool {
        self.semantics.is_some()
    }

    pub fn has_certain_edits(&self) -> bool {
        self.problems
            .iter()
            .flat_map(|p| &p.edits)
            .any(|edit| edit.applicability == Applicability::Certain)
    }

    fn preserves_declarations(&self, old: &Self) -> bool {
        if self.declarations.len() != old.declarations.len() {
            return false;
        }
        for (new, previous) in self.declarations.iter().zip(&old.declarations) {
            if new.name != previous.name
                || !new.effects.starts_with(&previous.effects)
                || previous.measure.is_some() && new.measure != previous.measure
            {
                return false;
            }
            for added in &new.effects[previous.effects.len()..] {
                if !old.problems.iter().any(|p| p.authorizes(&new.name, added)) {
                    return false;
                }
            }
        }
        true
    }

    pub fn propagates_effects(&self, old: &Self) -> bool {
        let repairable = |p: &Problem| {
            plan::effect_code(&p.code)
                && p.edits
                    .iter()
                    .any(|e| e.applicability == Applicability::Certain && plan::effect(e).is_some())
        };
        self.exit == 1
            && old.parsed()
            && self.semantics == old.semantics
            && self.preserves_declarations(old)
            && self
                .declarations
                .iter()
                .zip(&old.declarations)
                .any(|(new, prev)| new.effects.len() > prev.effects.len())
            && self
                .unverified
                .iter()
                .all(|name| old.unverified.contains(name))
            && old.problems.iter().all(repairable)
            && self.problems.iter().all(repairable)
    }

    pub fn reduces(&self, old: &Self, insertions: &[plan::Insertion]) -> bool {
        let previous: BTreeSet<_> = old.problems.iter().map(|p| p.key(insertions)).collect();
        let next: BTreeSet<_> = self.problems.iter().map(|p| p.key(&[])).collect();
        self.exit <= 1
            && self.problems.len() < old.problems.len()
            && next.len() < previous.len()
            && next.is_subset(&previous)
            && old.problems.iter().all(|problem| {
                !next.contains(&problem.key(insertions))
                    || !problem
                        .edits
                        .iter()
                        .any(|edit| edit.applicability == Applicability::Certain)
            })
            && self
                .unverified
                .iter()
                .all(|name| old.unverified.contains(name))
            && (old.semantics.is_none()
                || (self.semantics == old.semantics && self.preserves_declarations(old)))
    }
}

fn workspace(
    req: &single::Request,
    snapshot: &Snapshot,
    mut ws: ResolvedWorkspace,
    text: &str,
    locked: bool,
) -> io::Result<Review> {
    let paths = snapshot.sources_for(&ws.source_map, text)?;
    let order = match ws.graph.filter_for_target(req.target) {
        Ok(order) => order,
        Err(e) => return Ok(Review::package(e.into())),
    };
    let Some(owner) = order.iter().find(|name| {
        ws.crates[*name]
            .source_files
            .iter()
            .any(|(id, _)| paths.get(*id as usize) == Some(&snapshot.entry))
    }) else {
        return Ok(Review::package(PkgError::new(
            PkgErrorCode::InvalidEntry,
            "source is not selected for this target",
        )));
    };
    let (layers, proof) = ws::ProofLayers::prepare(
        &mut ws,
        &order,
        req.cache_mode,
        snapshot.std_root.as_deref().and_then(Path::to_str),
        &req.proof,
    );
    let scheduler = crate::scheduler::Scheduler::new(req.jobs).with_proof(&proof);
    let summary = layers
        .verify(&ws, &order, req.target, &scheduler)
        .map_err(io::Error::other)?;
    let unverified = summary.unverified_generics();
    let mut review = if summary.is_ok() {
        Review::default()
    } else {
        Review::verification_issues(
            summary
                .results
                .into_iter()
                .flat_map(|r| r.diagnostics)
                .collect(),
            locked,
        )
    };
    review.trust = match snapshot.std_root.as_deref() {
        Some(root) => Trust::of_workspace(&ws, &order, Some(root)),
        None => Trust::of_crates(&ws, &order),
    }
    .with_unverified(&unverified);
    review.unverified = unverified;
    let (shape, declarations) =
        Semantics::of(&ws.crates[owner].verify_program, paths, &snapshot.entry);
    review.semantics = Some(shape);
    review.declarations = declarations;
    Ok(review)
}

pub fn verify(
    req: &single::Request,
    snapshot: &Snapshot,
    text: &str,
    lock: Option<&Path>,
    previous: Option<&str>,
) -> io::Result<Review> {
    let invalid = |e| io::Error::new(io::ErrorKind::InvalidData, e);
    if let Some(path) = lock {
        match spec_lock::parse(text) {
            Ok(program) => {
                let issues = spec_lock::check_baseline(path, &program, req, Default::default())
                    .map_err(invalid)?;
                if !issues.is_empty() {
                    return Ok(Review::rejected(issues));
                }
            }
            Err(e) => {
                let review = verify_source(req, snapshot, text, lock.is_some())?;
                if review.parsed() {
                    return Err(invalid(e));
                }
                return Ok(review);
            }
        }
    }
    if let Some(before) = previous {
        let issues = spec_lock::check_spec_lock_sources(before, text, req.file).map_err(invalid)?;
        if !issues.is_empty() {
            return Ok(Review::rejected(issues));
        }
    }
    verify_source(req, snapshot, text, lock.is_some())
}

pub(super) fn verify_source(
    req: &single::Request,
    snapshot: &Snapshot,
    text: &str,
    locked: bool,
) -> io::Result<Review> {
    if let Some(root) = &snapshot.root {
        return match load::workspace_graph(root, req.target, snapshot.std_root.as_deref()).and_then(
            |graph| ResolvedWorkspace::from_graph_with_source(graph, Path::new(req.file), text),
        ) {
            Ok(ws) => workspace(req, snapshot, ws, text, locked),
            Err(error) => Ok(Review::package(error)),
        };
    }
    let start = Instant::now();
    let ((shape, declarations), mut review) =
        match load::single_input(req.file, req.target, req.std_dir, Some(text)) {
            Err(e) => return Ok(Review::package(e)),
            Ok(Some(loaded)) => {
                let paths = snapshot.sources_for(&loaded.ws.source_map, text)?;
                let shape = Semantics::of(
                    &loaded.ws.crates["root"].verify_program,
                    paths,
                    &snapshot.entry,
                );
                (
                    shape,
                    Review::single(
                        single::check_std(req, loaded, start.elapsed().as_micros()),
                        locked,
                    ),
                )
            }
            Ok(None) => {
                let (program, map) = match load_source_with_imports(req.file, Some(text)) {
                    Ok(input) => input,
                    Err(e) => return Ok(Review::load(e)),
                };
                let paths = snapshot.sources_for(&map, text)?;
                let shape = Semantics::of(&program, paths, &snapshot.entry);
                (
                    shape,
                    Review::single(single::check_plain(req, program, map, start), locked),
                )
            }
        };
    review.semantics = Some(shape);
    review.declarations = declarations;
    Ok(review)
}
