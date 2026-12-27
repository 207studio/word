use std::io::{self, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};
use word_smt::ProveErr;

#[derive(Clone, Debug, Default)]
pub struct ProofOptions {
    pub runtime_checks: bool,
    z3: Option<Arc<Z3>>,
}

#[derive(Debug, Default)]
struct Z3 {
    stats: Mutex<SolverStats>,
    version: OnceLock<Option<String>>,
    reused: AtomicBool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SolverStats {
    pub unsat: usize,
    pub sat: usize,
    pub unknown: usize,
    pub errors: usize,
}

impl ProofOptions {
    pub fn enable_z3(&mut self) {
        self.z3.get_or_insert_with(Default::default);
    }

    pub fn solver_stats(&self) -> Option<SolverStats> {
        self.z3.as_ref().map(|s| *s.stats.lock().unwrap())
    }

    pub fn solver_identity(&self) -> Option<&str> {
        let Some(z3) = &self.z3 else {
            return Some("word-smt");
        };
        z3.version
            .get_or_init(|| {
                let version = String::from_utf8(run_z3(&["--version"], None).ok()?).ok()?;
                let version = version.trim();
                let number = version
                    .strip_prefix("Z3 version ")?
                    .split_whitespace()
                    .next()?;
                let mut pieces = number.split('.');
                for _ in 0..3 {
                    pieces.next()?.parse::<u32>().ok()?;
                }
                (version.lines().count() == 1).then(|| version.to_owned())
            })
            .as_deref()
    }

    pub fn used_z3(&self) -> bool {
        self.z3.as_ref().is_some_and(|z3| {
            z3.reused.load(Ordering::Relaxed) || z3.stats.lock().unwrap().unsat != 0
        })
    }

    pub fn reuse_z3_proof(&self) {
        if let Some(z3) = &self.z3 {
            z3.reused.store(true, Ordering::Relaxed);
        }
    }

    pub fn is_default(&self) -> bool {
        self.z3.is_none() && !self.runtime_checks
    }

    pub(crate) fn z3_enabled(&self) -> bool {
        self.z3.is_some()
    }

    pub(crate) fn fallback(
        &self,
        reason: String,
        fresh_queries: &std::cell::Cell<usize>,
        script: impl FnOnce() -> Option<String>,
    ) -> Result<(), ProveErr> {
        let Some(z3) = &self.z3 else {
            return Err(ProveErr::Unknown(reason));
        };
        let Some(query) = script() else {
            return Err(ProveErr::Unknown(format!(
                "{reason}, unsupported SMT-LIB expression"
            )));
        };
        fresh_queries.set(fresh_queries.get() + 1);
        let response = solve(query);
        let mut stats = z3.stats.lock().unwrap();
        let detail = match response {
            Ok(Answer::Unsat) => {
                stats.unsat += 1;
                return Ok(());
            }
            Ok(Answer::Sat) => {
                stats.sat += 1;
                "sat, counterexample unconfirmed".to_owned()
            }
            Ok(Answer::Unknown) => {
                stats.unknown += 1;
                "unknown".to_owned()
            }
            Err(error) => {
                stats.errors += 1;
                error.to_string()
            }
        };
        Err(ProveErr::Unknown(format!(
            "{reason}, z3 fallback: {detail}"
        )))
    }
}

enum Answer {
    Unsat,
    Sat,
    Unknown,
}

fn run_z3(args: &[&str], query: Option<String>) -> io::Result<Vec<u8>> {
    let mut child = Command::new("z3")
        .args(args)
        .stdin(if query.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let writer = query
        .map(|query| {
            let mut input = child.stdin.take().unwrap();
            std::thread::Builder::new().spawn(move || input.write_all(query.as_bytes()))
        })
        .transpose();
    let start = Instant::now();
    while child.try_wait()?.is_none() {
        if writer.is_err() || start.elapsed() >= Duration::from_secs(6) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(io::ErrorKind::TimedOut.into());
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let output = child.wait_with_output()?;
    if let Some(writer) = writer? {
        writer
            .join()
            .map_err(|_| io::Error::other("z3 input failed"))??;
    }
    if !output.status.success() || !output.stderr.is_empty() {
        return Err(io::Error::other("z3 process failed"));
    }
    Ok(output.stdout)
}

fn solve(query: String) -> io::Result<Answer> {
    match run_z3(&["-in", "-smt2", "-T:5"], Some(query))?.trim_ascii() {
        b"unsat" => Ok(Answer::Unsat),
        b"sat" => Ok(Answer::Sat),
        b"unknown" | b"timeout" => Ok(Answer::Unknown),
        _ => Err(io::Error::other("invalid z3 response")),
    }
}
