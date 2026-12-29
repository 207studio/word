mod plan;
mod replay;
mod snapshot;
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
use std::path::Path;

pub const USAGE: &str = "<file.word> [--check] [--spec-lock=<baseline.word> [--allow-safe-effects]] [--format=agent|human] [--target=<t>] [--std=DIR]";

struct Options<'a> {
    req: single::Request<'a>,
    check: bool,
    allow_safe_effects: bool,
}

fn options(args: &[String]) -> Option<Options<'_>> {
    let mut file = None;
    let mut check = false;
    let mut allow_safe_effects = false;
    let mut target = None;
    let mut std_dir = None;
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "--check" => check = true,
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
    Some(Options {
        req: single::Request {
            proof: Default::default(),
            file: file?,
            target,
            std_dir: std_dir.map(Path::new),
            use_cache: false,
            jobs: crate::ws::default_jobs(),
            artifact: crate::pipeline::ArtifactKind::CheckOnly,
        },
        check,
        allow_safe_effects,
    })
}

fn report_error(agent: bool, exit: i32, issue: Issue) -> i32 {
    if agent {
        println!(
            r#"{{"ok": false, "status": "rejected", "diagnostics": [{}], "trust_assumptions": []}}"#,
            issue.json()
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
    let Some(opts) = options(&args).filter(|o| !o.allow_safe_effects || lock.is_some()) else {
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
    match run(&opts, agent, lock.as_deref()) {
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

fn report(agent: bool, status: &str, exit: i32, review: &Review) -> i32 {
    if agent {
        let diagnostics = review
            .problems
            .iter()
            .map(|p| p.json.as_str())
            .collect::<Vec<_>>();
        println!(
            r#"{{"ok": {}, "status": "{status}", "diagnostics": [{}], {}}}"#,
            exit == 0,
            diagnostics.join(", "),
            review.trust.json_field()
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
    let req = &opts.req;
    let allow_safe_effects = match lock {
        Some(_) => opts.allow_safe_effects,
        None => previous.is_some(),
    };
    if !allow_safe_effects {
        return replay::verify(req, snapshot, text, lock, previous);
    }
    let Ok(program) = spec_lock::parse(text) else {
        return replay::verify(req, snapshot, text, lock, previous);
    };
    let issues = spec_lock::check_repair(lock, previous, &program, req.file)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    if issues.is_empty() {
        return replay::verify(req, snapshot, text, None, None);
    }
    let mut review = Review::default();
    review.exit = 1;
    review.problems = issues
        .into_iter()
        .map(|d| replay::Problem {
            json: crate::json::diag_to_json(&d),
            code: d.code.into(),
            function: d.function,
            file: d.file,
            line: d.line,
            col: d.col,
            message: d.message,
            edits: d.edits,
        })
        .collect();
    Ok(review)
}

fn run(opts: &Options, agent: bool, lock: Option<&Path>) -> io::Result<i32> {
    let req = &opts.req;
    let snapshot = Snapshot::read(req)?;
    let mut text = snapshot.text.clone();
    let mut original = review_text(opts, &snapshot, &text, lock, None)?;
    if original.weakened() {
        return Ok(report(agent, "rejected", 1, &original));
    }
    if original.exit == 0 {
        return Ok(report(agent, "clean", 0, &original));
    }
    if original.exit != 1 {
        return Ok(report(agent, "rejected", original.exit, &original));
    }
    let mut history = History::new(&text);
    let mut current = &original;
    let mut next;
    for _ in 0..3 {
        let Some(candidate) =
            history.apply(&text, &current.problems, |file| snapshot.matches(file))
        else {
            break;
        };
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
            return Ok(report(agent, "rejected", review.exit, &review));
        }
        if !review.reduces(current) {
            break;
        }
        if review.exit == 0 {
            let replay = verify()?;
            if replay.weakened() {
                return Ok(report(agent, "rejected", 1, &replay));
            }
            if replay != review {
                break;
            }
            snapshot.validate(req)?;
            if opts.check || !cfg!(any(unix, windows)) {
                original.trust = replay.trust;
                return Ok(report(agent, "planned", 1, &original));
            }
            snapshot.publish(req, &candidate)?;
            return Ok(report(agent, "fixed", 0, &replay));
        }
        text = candidate;
        next = review;
        current = &next;
    }
    Ok(report(agent, "unresolved", 1, &original))
}

#[cfg(test)]
mod tests;
