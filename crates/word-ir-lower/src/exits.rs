use std::collections::BTreeMap;

use word_ast::{DropDecl, FnDecl, NodeKey, Ownership, Param, Program, Span, Type};
use word_ir::cfg::ControlFlow;
use word_ir::ir::{BlockId, IrFunc, SlotId};
use word_own::{BodyPlan, ExitIndex, ExitKind, ExitPlan, ExitPlans, TypeTable};

fn key(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() {
        name.to_owned()
    } else {
        format!("{crate_name}::{name}")
    }
}

pub(crate) fn drop_name(crate_name: &str, name: &str) -> String {
    word_own::drop_node_name(&word_hir::canonical_key(crate_name, name))
}

fn checked_moves(report: word_own::OwnReport) -> Result<BodyPlan, String> {
    if let Some(d) = report.diags.iter().find(|d| {
        matches!(
            d.code,
            "E_USE_AFTER_MOVE" | "E_PARTIAL_MOVE" | "E_ALIAS_CONFLICT"
        )
    }) {
        return Err(format!("lower: {}: {}", d.code, d.message));
    }
    Ok(report.exits)
}

pub(crate) fn analyze(program: &Program) -> Result<ExitPlans, String> {
    let table = TypeTable::new(program);
    let mut plans = ExitPlans::new();
    for f in &program.functions {
        plans.insert(
            key(&f.crate_name, &f.name),
            checked_moves(word_own::analyze(&table, f, None))?,
        );
    }
    for d in &program.drops {
        let (owner, ty) = if let Some(s) = table.struct_decl(&d.crate_name, &d.type_name) {
            (&s.crate_name, Type::Struct(s.name.clone()))
        } else if let Some(e) = table.enum_decl(&d.crate_name, &d.type_name) {
            (&e.crate_name, Type::Enum(e.name.clone()))
        } else {
            continue;
        };
        let f = FnDecl {
            name: drop_name(owner, &d.type_name),
            crate_name: owner.clone(),
            is_pub: true,
            params: vec![Param {
                name: d.self_name.clone(),
                ownership: Ownership::Own,
                ty,
                refinement: None,
                span: d.span,
            }],
            ret_ty: Type::Unit,
            ret_ownership: Ownership::Copy,
            ret_refinement: None,
            effects: d.effects.clone(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            body: d.body.clone(),
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_lemma: false,
            is_ghost: false,
            is_extern_c: false,
            span: d.span,
        };
        let report = word_own::analyze(&table, &f, Some(&d.self_name));
        plans.insert(key(owner, &f.name), checked_moves(report)?);
    }
    Ok(plans)
}

pub(crate) struct BodyExits<'a> {
    pub(crate) index: ExitIndex,
    pub(crate) plan: &'a BodyPlan,
    writebacks: Vec<String>,
    transfer: Option<Vec<NodeKey>>,
    writes: BTreeMap<(SlotId, usize), bool>,
    checks: Vec<(SlotId, usize, bool, Span)>,
}

impl<'a> BodyExits<'a> {
    pub(crate) fn glue() -> Self {
        static EMPTY: BodyPlan = BodyPlan::new();
        Self {
            index: ExitIndex::for_body(Span::new(0, 0), &[]),
            plan: &EMPTY,
            writebacks: Vec::new(),
            transfer: None,
            writes: BTreeMap::new(),
            checks: Vec::new(),
        }
    }

    fn lookup(plans: &'a ExitPlans, name: String) -> Result<&'a BodyPlan, String> {
        plans
            .get(&name)
            .ok_or_else(|| format!("lower: E_EXIT_PLAN: missing body '{name}'"))
    }

    pub(crate) fn function(plans: &'a ExitPlans, f: &FnDecl) -> Result<Self, String> {
        Ok(Self {
            plan: Self::lookup(plans, key(&f.crate_name, &f.name))?,
            index: ExitIndex::new(f),
            writebacks: f
                .params
                .iter()
                .filter(|p| p.ownership == Ownership::Inout)
                .map(|p| p.name.clone())
                .collect(),
            ..Self::glue()
        })
    }

    pub(crate) fn destructor(
        plans: &'a ExitPlans,
        owner: &str,
        d: &DropDecl,
    ) -> Result<Self, String> {
        Ok(Self {
            plan: Self::lookup(plans, key(owner, &drop_name(owner, &d.type_name)))?,
            index: ExitIndex::for_body(d.span, &d.body),
            ..Self::glue()
        })
    }

    pub(crate) fn begin_transfer(&mut self) {
        self.transfer = Some(Vec::new());
    }

    pub(crate) fn moved(&mut self, binding: &NodeKey) {
        if let Some(moved) = &mut self.transfer {
            moved.push(binding.clone());
        }
    }

    pub(crate) fn store_flag(&mut self, bb: BlockId, slot: SlotId, live: bool) {
        self.writes.insert((slot, bb.0 as usize), live);
    }

    pub(crate) fn expect_flag(&mut self, bb: BlockId, slot: SlotId, cleanup: bool, span: Span) {
        self.checks.push((slot, bb.0 as usize, cleanup, span));
    }

    pub(crate) fn verify(&self, func: &IrFunc) -> Result<(), String> {
        let graph = std::cell::OnceCell::new();
        let mut seen = vec![usize::MAX; func.blocks.len()];
        let mut stack = Vec::new();
        for (i, &(slot, start, cleanup, span)) in self.checks.iter().enumerate() {
            stack.clear();
            stack.push(start);
            let mut possibly_live = false;
            while let Some(bb) = stack.pop() {
                if seen[bb] == i {
                    continue;
                }
                seen[bb] = i;
                match self.writes.get(&(slot, bb)) {
                    Some(true) => {
                        possibly_live = true;
                        break;
                    }
                    Some(false) => {}
                    None => {
                        let cfg = graph.get_or_init(|| ControlFlow::new(func));
                        stack.extend(&cfg.preds[bb]);
                    }
                }
            }
            if possibly_live != cleanup {
                return Err(format!(
                    "lower: E_EXIT_PLAN: inconsistent drop flag in '{}' at {span:?}",
                    func.name
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn edge(
        &mut self,
        key: NodeKey,
        kind: ExitKind,
        span: Span,
    ) -> Result<&'a ExitPlan, String> {
        let at = (key, kind);
        let plan = self
            .plan
            .get(&at)
            .ok_or_else(|| format!("lower: E_EXIT_PLAN: missing {kind:?} at {span:?}"))?;
        let writes = if matches!(kind, ExitKind::Return | ExitKind::Fallthrough) {
            self.writebacks.as_slice()
        } else {
            &[]
        };
        if plan.edge != at.0
            || plan.kind != kind
            || plan.span != span
            || plan.writebacks != writes
            || plan.transfer != self.transfer.take().unwrap_or_default()
        {
            return Err(format!(
                "lower: E_EXIT_PLAN: inconsistent {kind:?} at {span:?}"
            ));
        }
        Ok(plan)
    }
}
