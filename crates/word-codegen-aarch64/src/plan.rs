use super::*;
use word_ir::live::{recording, Relocation, RuntimePlan, SpanKind};

impl CodegenAArch64 {
    pub(super) fn runtime_plan(&self, module: &IrModule, base: usize) -> Option<RuntimePlan> {
        if !recording() {
            return None;
        }
        let mut plan = RuntimePlan::default();
        plan.planned
            .extend(self.runtime_needed.iter().map(|s| s.to_string()));
        let (text, data) = if self.apple_abi {
            ("__text", "__const")
        } else {
            (".text", ".rodata")
        };
        let imports: BTreeSet<_> = self
            .extern_relocs
            .iter()
            .map(|r| r.symbol.as_str())
            .collect();
        let local = |name: &str| {
            if imports.contains(name) {
                format!("$local.{name}")
            } else {
                name.to_owned()
            }
        };
        let mut starts = BTreeMap::new();
        if !self.apple_abi {
            starts.insert(0, ("$start", SpanKind::Startup));
            plan.roots.insert("$start".into());
        }
        for (name, &offset) in &self.fn_offsets {
            starts.insert(offset, (name.as_str(), SpanKind::Helper));
        }
        for f in &module.functions {
            let kind = if word_ir::stdio::is_helper(&f.name) {
                plan.planned.insert(f.name.clone());
                SpanKind::Helper
            } else {
                SpanKind::Function
            };
            starts.insert(self.fn_offsets[&f.name], (&f.name, kind));
            if f.is_extern_c || (self.apple_abi && (f.is_pub || f.name == "main")) {
                plan.roots.insert(local(&f.name));
            }
        }
        let mut spans = starts.into_iter().peekable();
        while let Some((start, (owner, kind))) = spans.next() {
            let end = spans.peek().map_or(
                self.call_tables.text_end(self.code.len()),
                |&(offset, _)| offset,
            );
            plan.span(text, base + start, base + end, &local(owner), kind);
        }
        if self.apple_abi {
            plan.stdio_sites
                .extend(self.bss_relocs.iter().map(|(pos, _)| base + pos));
        }
        let mut edge = |pos: usize, target: &str| {
            let offset = base + pos;
            let idx = plan.spans.partition_point(|span| span.end <= offset);
            plan.spans[idx].relocations.push(Relocation {
                offset,
                target: target.into(),
            });
        };
        for (pos, name) in &self.call_fixups {
            edge(*pos, &local(name));
        }
        for (pos, _, name) in &self.addr_fixups {
            edge(*pos, &local(name));
        }
        for fixup in &self.extern_relocs {
            edge(fixup.code_offset, &fixup.symbol);
            plan.imports.insert(fixup.symbol.clone());
        }
        for fixup in &self.rodata_relocs {
            edge(
                fixup.code_offset,
                &format!("L_.const.{}", fixup.rodata_offset),
            );
        }
        self.call_tables.record(&mut plan, text, base, |id| {
            local(&module.functions[id.0 as usize].name)
        });
        for span in &mut plan.spans {
            span.relocations.sort_unstable_by_key(|r| r.offset);
        }
        let end = base + self.code.len();
        let data_base = if self.apple_abi && !self.rodata.is_empty() {
            end.next_multiple_of(8)
        } else {
            end
        };
        if data_base > end {
            plan.span("padding", end, data_base, "$align", SpanKind::Padding);
        }
        for (&id, &offset) in &self.string_offsets {
            let start = data_base + offset;
            let end = start + module.strings[id as usize].as_bytes().len() + 1;
            plan.span(
                data,
                start,
                end,
                &format!("L_.const.{offset}"),
                SpanKind::Data,
            );
        }
        Some(plan)
    }
}
