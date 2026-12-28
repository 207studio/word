use std::cell::RefCell;
use std::collections::BTreeSet;

use crate::{FuncId, Inst, IrFunc, IrModule, StrId};

#[derive(Clone, Debug, Default)]
pub struct RuntimePlan {
    pub planned: BTreeSet<String>,
    pub stdio_sites: BTreeSet<usize>,
    pub roots: BTreeSet<String>,
    pub spans: Vec<ByteSpan>,
    pub imports: BTreeSet<String>,
    pub exports: BTreeSet<String>,
}

#[derive(Clone, Debug, Default)]
pub struct ByteSpan {
    pub section: String,
    pub start: usize,
    pub end: usize,
    pub owner: String,
    pub kind: SpanKind,
    pub relocations: Vec<Relocation>,
}

#[derive(Clone, Debug, Default)]
pub struct Relocation {
    pub offset: usize,
    pub target: String,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub enum SpanKind {
    Function,
    CallTable,
    Helper,
    Startup,
    Data,
    Padding,
    Import,
    #[default]
    Metadata,
    External,
}

impl RuntimePlan {
    pub fn span(&mut self, section: &str, start: usize, end: usize, owner: &str, kind: SpanKind) {
        self.spans.push(ByteSpan {
            section: section.into(),
            start,
            end,
            owner: owner.into(),
            kind,
            relocations: Vec::new(),
        });
    }

    pub fn edge(&mut self, offset: usize, target: &str) {
        let span = self
            .spans
            .iter_mut()
            .rev()
            .find(|span| (span.start..span.end).contains(&offset))
            .expect("relocation outside recorded spans");
        span.relocations.push(Relocation {
            offset,
            target: target.into(),
        });
    }
}

#[derive(Default)]
struct Capture {
    enabled: bool,
    plan: Option<RuntimePlan>,
}

thread_local! {
    static CAPTURE: RefCell<Capture> = const { RefCell::new(Capture { enabled: false, plan: None }) };
}

pub fn recording() -> bool {
    CAPTURE.with_borrow(|slot| slot.enabled)
}

pub fn publish(plan: RuntimePlan) {
    CAPTURE.with_borrow_mut(|slot| {
        if slot.enabled {
            slot.plan = Some(plan);
        }
    });
}

pub fn capture<T>(enabled: bool, emit: impl FnOnce() -> T) -> (T, Option<RuntimePlan>) {
    struct Restore(Capture);

    impl Drop for Restore {
        fn drop(&mut self) {
            CAPTURE.set(std::mem::take(&mut self.0));
        }
    }

    let _restore = Restore(CAPTURE.replace(Capture {
        enabled,
        plan: None,
    }));
    let output = emit();
    (output, CAPTURE.take().plan)
}

pub fn targets(func: &IrFunc) -> impl Iterator<Item = FuncId> + '_ {
    func.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .flat_map(|inst| match inst {
            Inst::FuncAddr { func, .. } => std::slice::from_ref(func),
            _ => inst.callees(),
        })
        .copied()
}

pub fn compact(module: &mut IrModule, excluded: &BTreeSet<String>) -> Result<(), String> {
    let mut live = vec![false; module.functions.len()];
    if module
        .functions
        .iter()
        .enumerate()
        .any(|(i, f)| f.id.0 as usize != i)
    {
        return Err("non-contiguous function IDs before compaction".into());
    }
    let mut queue: Vec<_> = module
        .functions
        .iter()
        .filter(|f| {
            Some(f.id) == module.entry || (f.is_pub || f.is_extern_c) && !excluded.contains(&f.name)
        })
        .map(|f| f.id)
        .collect();
    while let Some(id) = queue.pop() {
        let i = id.0 as usize;
        let marked = live
            .get_mut(i)
            .ok_or_else(|| format!("missing target {id:?}"))?;
        if !std::mem::replace(marked, true) {
            queue.extend(targets(&module.functions[i]));
        }
    }
    module.functions.retain(|f| live[f.id.0 as usize]);
    reindex(module)
}

pub fn reindex(module: &mut IrModule) -> Result<(), String> {
    let mut ids = vec![None; module.fn_index.len()];
    module.fn_index.clear();
    for (idx, f) in module.functions.iter_mut().enumerate() {
        let id = FuncId(idx as u32);
        let old = ids
            .get_mut(f.id.0 as usize)
            .ok_or_else(|| format!("invalid function ID {:?}", f.id))?;
        if old.replace(id).is_some() || module.fn_index.insert(f.name.clone(), id).is_some() {
            return Err(format!("ambiguous function identity '{}'", f.name));
        }
        f.id = id;
    }
    let resolve = |id: FuncId| {
        ids.get(id.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(|| format!("missing target {id:?}"))
    };
    module.entry = module.entry.map(resolve).transpose()?;
    let mut literals = vec![false; module.strings.len()];
    let mut imports = BTreeSet::new();
    module.used_intrinsics.clear();
    for inst in module
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.blocks)
        .flat_map(|b| &mut b.insts)
    {
        for callee in inst.callees_mut() {
            *callee = resolve(*callee)?;
        }
        match inst {
            Inst::FuncAddr { func, .. } => *func = resolve(*func)?,
            Inst::StrPtr { str_id, .. } => {
                *literals
                    .get_mut(str_id.0 as usize)
                    .ok_or_else(|| format!("missing literal {str_id:?}"))? = true;
            }
            Inst::ExternCall { name, .. } => {
                imports.insert(name.as_str());
            }
            Inst::Intrinsic { kind, .. } => {
                module.used_intrinsics.insert(*kind);
            }
            _ => {}
        }
    }
    module.externs.retain(|e| imports.contains(e.name.as_str()));
    if literals.contains(&false) {
        let mut remap = Vec::with_capacity(literals.len());
        let mut next = 0;
        module.strings.retain(|_| {
            let keep = literals[remap.len()];
            remap.push(StrId(next));
            next += u32::from(keep);
            keep
        });
        for inst in module
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.blocks)
            .flat_map(|b| &mut b.insts)
        {
            if let Inst::StrPtr { str_id, .. } = inst {
                *str_id = remap[str_id.0 as usize];
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_is_scoped_across_disabled_nested_panics_and_threads() {
        assert!(!recording());
        publish(RuntimePlan::default());
        let (output, plan) = capture(true, || {
            assert!(recording());
            let mut plan = RuntimePlan::default();
            plan.span(".text", 12, 16, "main", SpanKind::Function);
            plan.span(".text", 16, 24, "print", SpanKind::Helper);
            plan.edge(15, "print");
            plan.edge(16, "write");
            publish(plan);
            let (_, disabled) = capture(false, || {
                assert!(!recording());
                publish(RuntimePlan::default());
            });
            assert!(disabled.is_none());
            assert!(std::panic::catch_unwind(|| capture(true, || {
                publish(RuntimePlan::default());
                panic!("emitter failed");
            }))
            .is_err());
            std::thread::spawn(|| {
                assert!(!recording());
                assert!(capture(true, || publish(RuntimePlan::default()))
                    .1
                    .is_some());
            })
            .join()
            .unwrap();
            assert!(recording());
            42
        });
        assert_eq!(output, 42);
        let spans = plan.unwrap().spans;
        assert_eq!(spans[0].relocations[0].target, "print");
        assert_eq!(spans[1].relocations[0].target, "write");
        assert!(!recording());
        assert!(capture(true, || ()).1.is_none());
    }
}
