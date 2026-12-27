use std::io::{self, Write};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use word_smt::{smtlib2, Formula, ProveErr};
use word_verify_logic::{facts::Facts, prove::referenced_definitions, Definitions};

#[derive(Clone, Debug, Default)]
pub struct ProofOptions {
    pub runtime_checks: bool,
    z3: Option<Arc<Mutex<SolverStats>>>,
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
        self.z3.as_ref().map(|s| *s.lock().unwrap())
    }

    pub fn is_default(&self) -> bool {
        self.z3.is_none() && !self.runtime_checks
    }

    pub(crate) fn fallback(
        &self,
        facts: &Facts,
        definitions: &Definitions,
        goal: &Formula,
        reason: String,
    ) -> Result<(), ProveErr> {
        let Some(stats) = &self.z3 else {
            return Err(ProveErr::Unknown(reason));
        };
        let mut assumptions = facts.to_vec();
        assumptions.extend(referenced_definitions(facts, definitions, goal));
        let Some(query) = smtlib2::implication_script(&assumptions, goal) else {
            return Err(ProveErr::Unknown(format!(
                "{reason}, unsupported SMT-LIB expression"
            )));
        };
        let response = solve(query);
        let mut stats = stats.lock().unwrap();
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

fn solve(query: String) -> io::Result<Answer> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut input = child.stdin.take().unwrap();
    let writer = std::thread::Builder::new().spawn(move || input.write_all(query.as_bytes()));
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
    writer?
        .join()
        .map_err(|_| io::Error::other("z3 input failed"))??;
    if !output.status.success() || !output.stderr.is_empty() {
        return Err(io::Error::other("z3 process failed"));
    }
    match output.stdout.trim_ascii() {
        b"unsat" => Ok(Answer::Unsat),
        b"sat" => Ok(Answer::Sat),
        b"unknown" | b"timeout" => Ok(Answer::Unknown),
        _ => Err(io::Error::other("invalid z3 response")),
    }
}
