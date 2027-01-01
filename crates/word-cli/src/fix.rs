mod candidates;
mod plan;
mod replay;
mod snapshot;
pub(crate) use plan::{call_edits, missing_effect_edit, syntax_edits};
#[path = "spec_lock.rs"]
pub mod spec_lock;

use crate::{
    json::{wants_agent_format, Issue},
    single,
};
use plan::History;
use replay::Review;
use snapshot::Snapshot;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::{Duration, Instant};
use word_ast::Applicability;

const DEFAULT_BUDGET_MS: u64 = 12_000;
const EXTENDED_BUDGET_MS: u64 = 120_000;
pub const USAGE: &str = "<file.word> [--check] [--budget-ms=N] [--no-cache] [--spec-lock=<baseline.word>] [--allow-safe-effects] [--format=agent|human] [--target=<t>] [--std=DIR]";

struct Options<'a> {
    req: single::Request<'a>,
    flags: Flags,
}

#[derive(Clone, Copy)]
struct Flags {
    check: bool,
    budget: Duration,
    allow_safe_effects: bool,
    use_cache: bool,
}

impl Flags {
    fn bind<'a>(self, file: &'a str, target: &'a str, std_dir: Option<&'a Path>) -> Options<'a> {
        Options {
            req: single::Request {
                proof: Default::default(),
                file,
                target,
                std_dir,
                cache_mode: self.use_cache.into(),
                jobs: crate::ws::default_jobs(),
                artifact: crate::pipeline::ArtifactKind::CheckOnly,
            },
            flags: self,
        }
    }
}

fn options(args: &[String]) -> Option<Options<'_>> {
    let mut file = None;
    let mut check = false;
    let mut budget_ms = None;
    let mut use_cache = true;
    let mut allow_safe_effects = false;
    let mut target = None;
    let mut std_dir = None;
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--check" => check = true,
            "--no-cache" => use_cache = false,
            s if s.starts_with("--budget-ms=") && budget_ms.is_none() => {
                budget_ms = Some(s.strip_prefix("--budget-ms=")?.parse().ok()?);
            }
            "--allow-safe-effects" if !allow_safe_effects => allow_safe_effects = true,
            "--format=human" | "--format=agent" | "--json" => (),
            "--format" if matches!(args.next()?, "human" | "agent") => (),
            "--target" if target.is_none() => target = Some(args.next()?),
            "--std" if std_dir.is_none() => std_dir = Some(args.next()?),
            s if s.starts_with("--target=") && target.is_none() => {
                target = s.strip_prefix("--target=")
            }
            s if s.starts_with("--std=") && std_dir.is_none() => std_dir = s.strip_prefix("--std="),
            s if !s.starts_with('-') && file.is_none() && !s.is_empty() => file = Some(s),
            _ => return None,
        }
    }
    let target = target.unwrap_or(crate::link::default_target());
    if !crate::ws::is_valid_target(target)
        || std_dir.is_some_and(|s| s.is_empty() || s.starts_with('-'))
    {
        return None;
    }
    let file = file?;
    let std_dir = std_dir.map(Path::new);
    let budget_ms = budget_ms.unwrap_or_else(|| {
        let parent = Path::new(file).parent().unwrap_or(Path::new("."));
        if allow_safe_effects
            || crate::load::std_root(parent, std_dir).is_ok_and(|root| root.is_some())
        {
            EXTENDED_BUDGET_MS
        } else {
            DEFAULT_BUDGET_MS
        }
    });
    let flags = Flags {
        use_cache,
        check,
        budget: Duration::from_millis(budget_ms),
        allow_safe_effects,
    };
    Some(flags.bind(file, target, std_dir))
}

fn report_error(agent: bool, exit: i32, issue: Issue) -> i32 {
    if agent {
        println!(
            r#"{{"ok": false, "status": "rejected", "diagnostics": [{}], {}}}"#,
            issue.json(),
            crate::trust::Trust::default().report_fields(&[])
        );
    } else {
        issue.emit(false);
    }
    exit
}

pub fn command(args: &[String]) -> i32 {
    let agent = wants_agent_format(args, false);
    let (args, lock) = match spec_lock::take_spec_lock_flag(args) {
        Ok(parsed) => parsed,
        Err(message) => {
            return report_error(
                agent,
                2,
                Issue {
                    code: "E_CLI_USAGE",
                    message: &message,
                    fix_hint: Some(USAGE),
                    ..Issue::default()
                },
            )
        }
    };
    let Some(opts) = options(&args) else {
        return report_error(
            agent,
            2,
            Issue {
                code: "E_CLI_USAGE",
                message: "invalid arguments for fix",
                fix_hint: Some(USAGE),
                ..Issue::default()
            },
        );
    };
    match run(&opts, agent, lock) {
        Ok(exit) => exit,
        Err(error) => {
            let invalid = matches!(
                error.kind(),
                io::ErrorKind::InvalidInput | io::ErrorKind::InvalidData
            );
            report_error(
                agent,
                if invalid { 2 } else { 4 },
                Issue {
                    code: if invalid { "E_INVALID_INPUT" } else { "E_IO" },
                    file: Some(opts.req.file),
                    message: &error.to_string(),
                    ..Issue::default()
                },
            )
        }
    }
}

fn report(
    agent: bool,
    status: &str,
    exit: i32,
    review: &Review,
    edits: &[word_ast::EditCandidate],
) -> i32 {
    if agent {
        let diagnostics = review
            .problems
            .iter()
            .map(|p| p.json.as_str())
            .collect::<Vec<_>>();
        println!(
            r#"{{"ok": {}, "status": "{status}", "edits": {}, "diagnostics": [{}], {}}}"#,
            exit == 0,
            word_ast::edits_json(edits),
            diagnostics.join(", "),
            review.trust.report_fields(&review.unverified)
        );
    } else {
        for problem in &review.problems {
            eprintln!(
                "[{}] {}:{}:{}: {}",
                problem.code, problem.file, problem.line, problem.col, problem.message
            );
            for edit in &problem.edits {
                eprintln!(
                    "  {} {}..{} -> {:?}",
                    edit.applicability.as_str(),
                    edit.start_byte,
                    edit.end_byte,
                    edit.replacement
                );
            }
        }
        println!("wordc fix: {status}");
    }
    exit
}

fn review_text(
    opts: &Options,
    snapshot: &Snapshot,
    text: &str,
    lock: Option<&Path>,
    previous: Option<&str>,
) -> io::Result<Review> {
    let mut review = review_source(opts, snapshot, text, lock, previous)?;
    for problem in &mut review.problems {
        if plan::effect_code(&problem.code)
            && !problem.edits.is_empty()
            && problem
                .edits
                .iter()
                .all(|edit| plan::effect(edit).is_none())
        {
            for edit in &mut problem.edits {
                edit.applicability = Applicability::Suggested;
            }
            problem.json = problem.json.replace(
                r#""applicability":"certain""#,
                r#""applicability":"suggested""#,
            );
        }
    }
    Ok(review)
}

fn review_source(
    opts: &Options,
    snapshot: &Snapshot,
    text: &str,
    lock: Option<&Path>,
    previous: Option<&str>,
) -> io::Result<Review> {
    let req = &opts.req;
    let allow_safe_effects = match lock {
        Some(_) => opts.flags.allow_safe_effects,
        None => previous.is_some(),
    };
    if !allow_safe_effects {
        return replay::verify(req, snapshot, text, lock, previous);
    }
    let Ok(program) = spec_lock::parse(text) else {
        return replay::verify(req, snapshot, text, lock, previous);
    };
    let issues = spec_lock::check_repair(lock, previous, &program, req)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    if issues.is_empty() {
        return replay::verify_source(req, snapshot, text, lock.is_some());
    }
    Ok(Review::rejected(issues))
}

struct Plan {
    status: &'static str,
    review: Review,
    change: Option<(Snapshot, String)>,
    edits: Vec<word_ast::EditCandidate>,
}

impl Plan {
    fn unchanged(status: &'static str, review: Review) -> Self {
        Self {
            status,
            review,
            change: None,
            edits: Vec::new(),
        }
    }
}

fn run(opts: &Options, agent: bool, lock: Option<PathBuf>) -> io::Result<i32> {
    let start = Instant::now();
    let flags = opts.flags;
    let file = opts.req.file.to_owned();
    let target = opts.req.target.to_owned();
    let std_dir = opts.req.std_dir.map(Path::to_owned);
    let (tx, rx) = mpsc::channel();
    let worker = crate::stack::compiler_thread().spawn(move || {
        let opts = flags.bind(&file, &target, std_dir.as_deref());
        plan(&opts, lock.as_deref(), &tx)
    })?;
    let timeout = |mut best: Review| {
        best.problems.push(replay::Problem::issue(Issue {
            code: "E_FIX_BUDGET",
            file: Some(opts.req.file),
            message: "repair time budget exhausted",
            fix_hint: Some("increase --budget-ms or simplify the proof"),
            ..Issue::default()
        }));
        Ok(report(agent, "unresolved", 1, &best, &[]))
    };
    let mut best = Review::default();
    loop {
        match rx.recv_timeout(flags.budget.saturating_sub(start.elapsed())) {
            Ok(review) => best = review,
            Err(mpsc::RecvTimeoutError::Timeout) => return timeout(best),
            Err(mpsc::RecvTimeoutError::Disconnected) => break,
        }
    }
    let plan = worker
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))?;
    if start.elapsed() >= flags.budget {
        return timeout(best);
    }
    if let Some((snapshot, candidate)) = plan.change {
        snapshot.publish(&opts.req, &candidate)?;
    }
    Ok(report(
        agent,
        plan.status,
        plan.review.exit,
        &plan.review,
        &plan.edits,
    ))
}

fn plan(opts: &Options, lock: Option<&Path>, progress: &mpsc::Sender<Review>) -> io::Result<Plan> {
    let req = &opts.req;
    let mut snapshot = Snapshot::read(req)?;
    let mut steps = Vec::new();
    let mut text = snapshot.text.clone();
    let mut original = review_text(opts, &snapshot, &text, lock, None)?;
    if original.exit == 0 {
        return Ok(Plan::unchanged("clean", original));
    }
    if original.weakened() || original.exit != 1 {
        return Ok(Plan::unchanged("rejected", original));
    }
    let mut history = History::new(&text);
    let mut needs_format = false;
    let mut current = &original;
    let mut verified = None;
    let mut next;
    'round: for _ in 0..plan::LIMIT {
        if progress.send(current.summary()).is_err() {
            break;
        }
        let proposals = history.proposals(&text, current, req.file, &snapshot);
        for plan::Proposal {
            text: candidate,
            changes,
            insertions,
            repair,
        } in proposals
        {
            let importing = repair == plan::Repair::Import;
            if importing {
                snapshot = snapshot.with_imports(req, &candidate)?;
            }
            let verify = || {
                review_text(
                    opts,
                    &snapshot,
                    &candidate,
                    lock,
                    current.parsed().then_some(&text),
                )
            };
            let review = verify()?;
            if review.exit >= 3 || review.weakened() {
                return Ok(Plan::unchanged("rejected", review));
            }
            if lock.is_some() && !review.parsed() && spec_lock::parse(&candidate).is_err() {
                return Ok(Plan::unchanged("unresolved", original));
            }
            let repaired_syntax = repair != plan::Repair::Insertion && review.exit <= 1;
            let propagating = (lock.is_none() || opts.flags.allow_safe_effects)
                && review.propagates_effects(current);
            if !repaired_syntax && !propagating && !review.reduces(current, &insertions) {
                continue;
            }
            needs_format |=
                repaired_syntax && (review.exit == 0 || repair != plan::Repair::ReturnKeyword);
            steps.extend(changes);
            let partial = !propagating && current.has_certain_edits();
            if repaired_syntax && lock.is_none() {
                if review.exit == 0 {
                    verified = Some((candidate, review, steps.len()));
                    break 'round;
                }
                verified = Some((candidate.clone(), review.summary(), steps.len()));
            } else if review.exit == 0 || partial || repaired_syntax {
                let replay = verify()?;
                if replay.weakened() {
                    return Ok(Plan::unchanged("rejected", replay));
                }
                if replay != review {
                    return Ok(Plan::unchanged("unresolved", original));
                }
                verified = Some((candidate.clone(), replay, steps.len()));
                if review.exit == 0 {
                    break 'round;
                }
            }
            text = candidate;
            next = review;
            current = &next;
            continue 'round;
        }
        break;
    }
    if let Some((mut candidate, mut review, count)) = verified {
        steps.truncate(count);
        let unresolved_constructor = review
            .problems
            .iter()
            .any(|p| p.code == "E_UNKNOWN_FN" && p.message.contains("Vec::new"));
        if needs_format && !unresolved_constructor {
            let formatted = match crate::fmt::format_source(&candidate) {
                Ok(text) => Some(text),
                Err(_) if review.exit != 0 => None,
                Err(error) => return Err(io::Error::other(error)),
            };
            if let Some(formatted) = formatted.filter(|text| text != &candidate) {
                let replay = review_text(opts, &snapshot, &formatted, lock, Some(&candidate))?;
                if replay.exit > review.exit || replay.weakened() {
                    return Ok(Plan::unchanged("rejected", replay));
                }
                steps.push(plan::format_changes(&candidate, &formatted).map_err(io::Error::other)?);
                candidate = formatted;
                review = replay;
            }
        }
        snapshot.validate(req, &candidate)?;
        let edits = plan::planned_edits(req.file, &snapshot.text, &candidate, &steps)
            .ok_or_else(|| io::Error::other("cannot map repair to original source"))?;
        if opts.flags.check || !cfg!(any(unix, windows)) {
            original.trust = review.trust;
            return Ok(Plan {
                edits,
                ..Plan::unchanged("planned", original)
            });
        }
        return Ok(Plan {
            status: if review.exit == 0 { "fixed" } else { "partial" },
            review,
            change: Some((snapshot, candidate)),
            edits,
        });
    }
    let mut edits: Vec<_> = original
        .problems
        .iter()
        .filter(|p| plan::effect_code(&p.code) && snapshot.matches(&p.file))
        .flat_map(|p| &p.edits)
        .filter(|e| e.applicability == Applicability::Suggested)
        .map(|e| word_ast::EditCandidate {
            file: req.file.to_owned(),
            ..e.clone()
        })
        .collect();
    edits.sort_by_key(|e| e.start_byte);
    edits.dedup();
    Ok(Plan {
        edits,
        ..Plan::unchanged("unresolved", original)
    })
}

#[cfg(test)]
mod tests;
