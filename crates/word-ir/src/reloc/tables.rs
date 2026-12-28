use std::collections::BTreeMap;

use crate::live::{RuntimePlan, SpanKind};
use crate::FuncId;

#[derive(Default)]
pub struct CallTables(BTreeMap<Vec<FuncId>, Table>);

struct Table {
    sites: Vec<usize>,
    start: usize,
}

impl CallTables {
    pub fn reference(&mut self, targets: &[FuncId], site: usize) {
        if let Some(table) = self.0.get_mut(targets) {
            table.sites.push(site);
        } else {
            self.0.insert(
                targets.to_vec(),
                Table {
                    sites: vec![site],
                    start: 0,
                },
            );
        }
    }

    pub fn emit(
        &mut self,
        code: &mut Vec<u8>,
        resolve: impl Fn(FuncId) -> Option<usize>,
        patch: impl Fn(&mut [u8], usize, usize) -> Result<(), String>,
    ) -> Result<(), String> {
        for (targets, table) in &mut self.0 {
            if targets.is_empty() {
                return Err("empty call table".into());
            }
            table.start = code.len();
            for &site in &table.sites {
                patch(code, site, table.start)?;
            }
            for &id in targets {
                let address =
                    resolve(id).ok_or_else(|| format!("unresolved call table target {id:?}"))?;
                let delta = i32::try_from(address as i64 - table.start as i64)
                    .map_err(|_| "call table target out of range")?;
                code.extend_from_slice(&delta.to_le_bytes());
            }
        }
        Ok(())
    }

    pub fn text_end(&self, end: usize) -> usize {
        self.0.values().next().map_or(end, |t| t.start)
    }

    pub fn record(
        &self,
        plan: &mut RuntimePlan,
        section: &str,
        base: usize,
        name: impl Fn(FuncId) -> String,
    ) {
        for (targets, table) in &self.0 {
            let owner = format!("$call_table.{}", table.start);
            for &site in &table.sites {
                plan.edge(base + site, &owner);
            }
            let start = base + table.start;
            plan.span(
                section,
                start,
                start + targets.len() * 4,
                &owner,
                SpanKind::CallTable,
            );
            for (i, &id) in targets.iter().enumerate() {
                plan.edge(start + i * 4, &name(id));
            }
        }
    }
}
