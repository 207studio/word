use super::{BTreeMap, FuncId, Inst, IrFunc, Program};

pub(super) struct Dispatch(BTreeMap<FuncId, Vec<FuncId>>);

impl Dispatch {
    pub(super) fn resolve(
        program: &Program,
        ids: &BTreeMap<String, FuncId>,
    ) -> Result<Self, String> {
        let mut tables = BTreeMap::new();
        for (name, targets) in &program.dispatch_tables {
            let Some(&dispatcher) = ids.get(name) else {
                continue;
            };
            let members = targets
                .iter()
                .map(|target| {
                    ids.get(target).copied().ok_or_else(|| {
                        format!("lower: unknown stored function '{target}' in '{name}'")
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            tables.insert(dispatcher, members);
        }
        Ok(Self(tables))
    }

    pub(super) fn link(&self, function: &mut IrFunc) -> Result<(), String> {
        if self.0.is_empty() {
            return Ok(());
        }
        if self.0.get(&function.id).is_some_and(Vec::is_empty) {
            return Err(format!(
                "lower: unresolved stored function '{}'",
                function.name
            ));
        }
        for inst in function.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            let Inst::Call {
                callee,
                dst,
                dst_len,
                args,
                sret,
            } = inst
            else {
                continue;
            };
            let Some(callees) = self.0.get(callee) else {
                continue;
            };
            if callees.is_empty() {
                return Err(format!(
                    "lower: no matching stored function target in '{}'",
                    function.name
                ));
            }
            let Some((&index, values)) = args.split_first() else {
                return Err(format!(
                    "lower: missing function selector in '{}'",
                    function.name
                ));
            };
            *inst = Inst::CallTable {
                dst: *dst,
                dst_len: *dst_len,
                index,
                callees: callees.clone(),
                args: values.to_vec(),
                sret: *sret,
            };
        }
        Ok(())
    }
}
