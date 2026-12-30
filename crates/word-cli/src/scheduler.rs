use std::collections::BTreeMap;
use std::sync::Mutex;
use word_verify::UnitScheduler;

const MIB: usize = 1 << 20;

#[cfg(all(target_os = "macos", target_pointer_width = "64"))]
fn resident_peak() -> usize {
    #[repr(C)]
    #[derive(Default)]
    struct Usage {
        times: [i64; 4],
        max_rss: i64,
        counters: [i64; 13],
    }
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut Usage) -> i32;
    }
    let mut usage = Usage::default();
    if unsafe { getrusage(0, &mut usage) } == 0 {
        usage.max_rss as usize
    } else {
        usize::MAX
    }
}

#[cfg(target_os = "linux")]
fn resident_peak() -> usize {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines().find_map(|line| {
                line.strip_prefix("VmHWM:")?
                    .split_whitespace()
                    .next()?
                    .parse::<usize>()
                    .ok()
            })
        })
        .and_then(|kb| kb.checked_mul(1024))
        .unwrap_or(usize::MAX)
}

#[cfg(windows)]
fn resident_peak() -> usize {
    use std::os::windows::io::RawHandle;
    #[repr(C)]
    #[derive(Default)]
    struct Counters {
        size: u32,
        page_faults: u32,
        peak_working_set: usize,
        rest: [usize; 7],
    }
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> RawHandle;
        fn K32GetProcessMemoryInfo(process: RawHandle, counters: *mut Counters, size: u32) -> i32;
    }
    let mut counters = Counters::default();
    let size = std::mem::size_of::<Counters>() as u32;
    if unsafe { K32GetProcessMemoryInfo(GetCurrentProcess(), &mut counters, size) } != 0 {
        counters.peak_working_set
    } else {
        usize::MAX
    }
}

#[cfg(not(any(
    windows,
    target_os = "linux",
    all(target_os = "macos", target_pointer_width = "64")
)))]
fn resident_peak() -> usize {
    usize::MAX
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    Prepare,
    Assemble,
    Crate,
    Scc,
}

pub struct Scheduler {
    pub proof: word_verify::ProofOptions,
    jobs: usize,
    budget: usize,
    samples: Mutex<BTreeMap<(Phase, u32), usize>>,
}

impl Scheduler {
    pub fn new(jobs: usize) -> Self {
        let mb = std::env::var("WORD_MEMORY_BUDGET_MB")
            .map(|raw| raw.parse::<usize>().unwrap_or(0))
            .unwrap_or(1024);
        Self {
            proof: Default::default(),
            jobs,
            budget: mb.saturating_mul(MIB),
            samples: Mutex::default(),
        }
    }

    pub fn with_proof(&self, proof: &word_verify::ProofOptions) -> Self {
        Self {
            proof: proof.clone(),
            jobs: self.jobs,
            budget: self.budget,
            samples: Mutex::default(),
        }
    }

    pub fn batch<T: Send>(
        &self,
        phase: Phase,
        weights: &[usize],
        run: impl Fn(usize, &Scheduler) -> T + Sync,
    ) -> Vec<T> {
        if weights.len() == 1 {
            return vec![run(0, self)];
        }
        let serial = Self {
            proof: self.proof.clone(),
            jobs: 1,
            budget: self.budget,
            samples: Mutex::default(),
        };
        self.schedule(phase, weights, |i| run(i, &serial))
    }

    fn schedule<T: Send>(
        &self,
        kind: Phase,
        weights: &[usize],
        run: impl Fn(usize) -> T + Sync,
    ) -> Vec<T> {
        if self.jobs <= 1 || weights.is_empty() {
            return (0..weights.len()).map(run).collect();
        }
        let mut samples = self.samples.lock().expect("memory samples");
        let mut results: Vec<_> = (0..weights.len()).map(|_| None).collect();
        let mut pending = Vec::new();
        let mut peak = resident_peak();
        for (i, &weight) in weights.iter().enumerate() {
            let key = (kind, weight.max(1).ilog2());
            if let Some(&cost) = samples.get(&key) {
                pending.push((i, cost));
            } else {
                results[i] = Some(run(i));
                let after = resident_peak();
                let cost = after.saturating_sub(peak).saturating_mul(2).max(8 * MIB);
                samples.insert(key, cost);
                peak = after;
            }
        }
        drop(samples);
        let available = self.budget.saturating_sub(peak);
        let min_cost = pending.iter().map(|&(_, cost)| cost).min().unwrap_or(1);
        let width = self.jobs.min(pending.len()).min(available / min_cost);
        if width <= 1 {
            for (i, _) in pending {
                results[i] = Some(run(i));
            }
        } else {
            let queue = Mutex::new((pending.into_iter().peekable(), 0usize, peak));
            let worker = || {
                let mut done = Vec::new();
                loop {
                    let (index, cost) = {
                        let mut state = queue.lock().expect("pending units");
                        let (next, reserved, high) = &mut *state;
                        let Some(&(index, cost)) = next.peek() else {
                            break;
                        };
                        if *reserved > 0
                            && cost > self.budget.saturating_sub(*high).saturating_sub(*reserved)
                        {
                            break;
                        }
                        *reserved += cost;
                        next.next();
                        (index, cost)
                    };
                    done.push((index, run(index)));
                    let after = resident_peak();
                    let mut state = queue.lock().expect("pending units");
                    state.1 -= cost;
                    state.2 = state.2.max(after);
                }
                done
            };
            std::thread::scope(|scope| {
                let threads: Vec<_> = (1..width)
                    .map_while(|_| {
                        crate::stack::compiler_thread()
                            .spawn_scoped(scope, worker)
                            .ok()
                    })
                    .collect();
                for (i, value) in worker()
                    .into_iter()
                    .chain(threads.into_iter().flat_map(|t| {
                        t.join()
                            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                    }))
                {
                    results[i] = Some(value);
                }
            });
        }
        results
            .into_iter()
            .map(|r| r.expect("scheduled result"))
            .collect()
    }
}

impl UnitScheduler for Scheduler {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T> {
        self.schedule(Phase::Scc, weights, run)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::time::Duration;

    #[test]
    fn bounded_admission_preserves_order_without_nested_pools() {
        for (jobs, budget, expected) in [
            (1, usize::MAX, 1),
            (2, MIB, 1),
            (8, MIB, 1),
            (2, usize::MAX, 2),
        ] {
            let scheduler = Scheduler {
                budget,
                ..Scheduler::new(jobs)
            };
            let active = AtomicUsize::new(0);
            let high = AtomicUsize::new(0);
            let result = scheduler.batch(Phase::Crate, &[4, 4, 8, 16, 4, 8, 4, 16], |i, worker| {
                worker.map(&[1; 3], |j| {
                    let count = active.fetch_add(1, SeqCst) + 1;
                    high.fetch_max(count, SeqCst);
                    if matches!(i, 0 | 2 | 3) {
                        assert_eq!(count, 1);
                    }
                    std::thread::sleep(Duration::from_millis(if i == 1 { 4 } else { 1 }));
                    active.fetch_sub(1, SeqCst);
                    3 * i + j
                })
            });
            assert_eq!(
                result.into_iter().flatten().collect::<Vec<_>>(),
                (0..24).collect::<Vec<_>>()
            );
            assert_eq!(
                high.load(SeqCst),
                if resident_peak() == usize::MAX {
                    1
                } else {
                    expected
                }
            );
        }
    }
}
