mod image;
mod references;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use word_ir::live::{ByteSpan, RuntimePlan, SpanKind};

use image::{Image, Role};

pub fn report(
    plan: &RuntimePlan,
    target: &str,
    artifact_kind: &str,
    bytes: &[u8],
    object: Option<&[u8]>,
) -> Result<String, String> {
    report_with_format(plan, target, artifact_kind, bytes, object, true)
}

pub fn report_with_format(
    plan: &RuntimePlan,
    target: &str,
    artifact_kind: &str,
    bytes: &[u8],
    object: Option<&[u8]>,
    agent: bool,
) -> Result<String, String> {
    let image = Image::read(bytes, target, plan)?;
    if image.kind() != artifact_kind || image.linked != object.is_some() {
        return Err(format!("artifact kind does not match {target} output"));
    }
    if let Some(object) = object {
        let before = Image::read(object, target, plan)?;
        let object_report = ledger(plan, target, "object", object, &before, None, agent)?;
        let mapped = before.linked(plan, &image)?;
        let removed = before
            .code_bytes()
            .checked_sub(image.code_bytes())
            .ok_or("unexpected code inserted in WORD text")?;
        ledger(
            &mapped,
            target,
            artifact_kind,
            bytes,
            &image,
            Some((object_report, removed)),
            agent,
        )
    } else {
        ledger(plan, target, artifact_kind, bytes, &image, None, agent)
    }
}

fn quote(s: &str) -> String {
    format!("\"{}\"", word_ast::json_escape(s))
}

fn array(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(","))
}

fn names(values: &BTreeSet<String>) -> String {
    array(values.iter().map(|value| quote(value)))
}

fn span_json(span: &ByteSpan) -> String {
    let owner = quote(&span.owner);
    let kind = match span.kind {
        SpanKind::Function => "function",
        SpanKind::CallTable => "call_table",
        SpanKind::Helper => "helper",
        SpanKind::Startup => "startup",
        SpanKind::Data => "data",
        SpanKind::Import => "import",
        SpanKind::Padding => "padding",
        SpanKind::Metadata => "metadata",
        SpanKind::External => "external",
    };
    let relocations = array(
        span.relocations
            .iter()
            .map(|r| format!(r#"{{"offset":{},"target":{}}}"#, r.offset, quote(&r.target))),
    );
    format!(
        r#"{{"name":{owner},"owner":{owner},"kind":"{kind}","section":{},"start":{},"end":{},"bytes":{},"relocations":{relocations}}}"#,
        quote(&span.section),
        span.start,
        span.end,
        span.end - span.start
    )
}

fn code(kind: SpanKind) -> bool {
    matches!(
        kind,
        SpanKind::Function | SpanKind::Startup | SpanKind::Helper | SpanKind::CallTable
    )
}

struct Reachability {
    emitted: BTreeSet<String>,
    reachable: BTreeSet<String>,
    paths: Vec<String>,
    runtime: usize,
    dead: usize,
}

fn trace(plan: &RuntimePlan, bytes: &[u8], image: &Image) -> Result<Reachability, String> {
    let mut owners = BTreeMap::new();
    let mut emitted = BTreeSet::new();
    let mut runtime = 0;
    for span in &plan.spans {
        if span.owner.is_empty() || span.section.is_empty() {
            return Err("missing WORD byte owner or section".into());
        }
        if owners.insert(span.owner.as_str(), span).is_some() {
            return Err(format!("duplicate WORD byte owner '{}'", span.owner));
        }
        if span.kind == SpanKind::Helper {
            emitted.insert(span.owner.clone());
            runtime += span.end - span.start;
        }
    }
    let mut predecessor = BTreeMap::new();
    let mut queue = VecDeque::new();
    for root in &plan.roots {
        let Some(span) = owners.get(root.as_str()) else {
            return Err(format!("missing emission root '{root}'"));
        };
        if !matches!(span.kind, SpanKind::Startup | SpanKind::Function) {
            return Err(format!("invalid emission root '{root}'"));
        }
        predecessor.insert(root.as_str(), None);
        queue.push_back(root.as_str());
    }
    if let Some(entry) = image.entry {
        if !plan
            .roots
            .iter()
            .any(|root| owners[root.as_str()].start == entry)
        {
            return Err(format!("unrooted entry point at file offset {entry}"));
        }
    }
    references::validate(bytes, image, plan, &owners)?;
    while let Some(owner) = queue.pop_front() {
        let Some(span) = owners.get(owner) else {
            continue;
        };
        for relocation in &span.relocations {
            let target = relocation.target.as_str();
            if let std::collections::btree_map::Entry::Vacant(e) = predecessor.entry(target) {
                e.insert(Some(owner));
                queue.push_back(target);
            }
        }
    }
    let reachable: BTreeSet<_> = emitted
        .iter()
        .filter(|name| predecessor.contains_key(name.as_str()))
        .cloned()
        .collect();
    let dead = emitted
        .difference(&reachable)
        .map(|name| {
            let span = owners[name.as_str()];
            span.end - span.start
        })
        .sum();
    if emitted != plan.planned || emitted != reachable {
        return Err(format!(
            "runtime mismatch: missing {:?}, extra {:?}, unreachable {:?} ({dead} dead runtime bytes)",
            plan.planned.difference(&emitted).collect::<Vec<_>>(),
            emitted.difference(&plan.planned).collect::<Vec<_>>(),
            emitted.difference(&reachable).collect::<Vec<_>>()
        ));
    }
    for span in &plan.spans {
        if code(span.kind) && !predecessor.contains_key(span.owner.as_str()) {
            return Err(format!("unreachable emitted code '{}'", span.owner));
        }
    }
    for name in &plan.imports {
        if !predecessor.contains_key(name.as_str()) {
            return Err(format!("unreachable import '{name}'"));
        }
    }
    let paths = predecessor
        .keys()
        .map(|name| {
            let mut path = Vec::new();
            let mut cursor = Some(*name);
            while let Some(node) = cursor {
                path.push(quote(node));
                cursor = predecessor[node];
            }
            array(path.into_iter().rev())
        })
        .collect();
    Ok(Reachability {
        emitted,
        reachable,
        paths,
        runtime,
        dead,
    })
}

fn ledger(
    plan: &RuntimePlan,
    target: &str,
    kind: &str,
    bytes: &[u8],
    image: &Image,
    object: Option<(String, usize)>,
    agent: bool,
) -> Result<String, String> {
    let mut spans: Vec<_> = plan.spans.iter().collect();
    spans.sort_unstable_by_key(|s| s.start);
    let unattributed = image.unattributed(&spans)?;
    if unattributed != 0 {
        return Err(format!("{unattributed} unattributed WORD bytes"));
    }
    let reach = trace(plan, bytes, image)?;
    let section_bytes = |role| {
        image
            .sections
            .iter()
            .filter(|s| s.role == role)
            .map(|s| s.end - s.start)
            .sum::<usize>()
    };
    let padding = section_bytes(Role::Padding);
    let external = section_bytes(Role::External);
    if !agent {
        let mut summary = format!(
            "SIZE [{target}] {kind} ({}) file_bytes={} code_bytes={} runtime_bytes={} dead_runtime_bytes={} unattributed_word_bytes={unattributed} padding_bytes={padding} external_bytes={external} virtual_bytes={}",
            image.format, bytes.len(), image.code_bytes(), reach.runtime, reach.dead, image.virtual_bytes);
        for span in spans.iter().filter(|s| code(s.kind)) {
            summary.push_str(&format!(
                "\n    {} {}..{} {} ({} B)",
                span.section,
                span.start,
                span.end,
                span.owner,
                span.end - span.start
            ));
        }
        if let Some((before, removed)) = object {
            summary.push_str(&format!("\n  linker_removed_bytes={removed}\n  {before}"));
        }
        return Ok(summary);
    }
    let sections = array(image.sections.iter().map(|s| {
        format!(
            r#"{{"name":{},"kind":"{}","start":{},"end":{},"bytes":{}}}"#,
            quote(&s.name),
            s.role.name(),
            s.start,
            s.end,
            s.end - s.start
        )
    }));
    let selected = |kind| {
        array(
            spans
                .iter()
                .filter(|s| s.kind == kind)
                .map(|s| span_json(s)),
        )
    };
    let ratio = if reach.runtime == 0 {
        "null".to_string()
    } else {
        (reach.dead as f64 / reach.runtime as f64).to_string()
    };
    let object = object.map_or_else(String::new, |(report, removed)| {
        format!(r#","object":{report},"linker_removed_bytes":{removed}"#)
    });
    Ok(format!(
        concat!(
            r#"{{"format":"{}","target":{},"artifact_kind":{},"file_bytes":{},"sections":{},"spans":{},"#,
            r#""functions":{},"helpers":{},"startup":{},"data":{},"imports":{},"exports":{},"roots":{},"root_paths":{},"#,
            r#""planned":{},"emitted":{},"reachable":{},"padding_bytes":{},"external_bytes":{},"virtual_bytes":{},"#,
            r#""runtime_bytes":{},"dead_runtime_bytes":{},"dead_runtime_ratio":{},"unattributed_word_bytes":{}{} }}"#
        ),
        image.format,
        quote(target),
        quote(kind),
        bytes.len(),
        sections,
        array(spans.iter().map(|s| span_json(s))),
        selected(SpanKind::Function),
        selected(SpanKind::Helper),
        selected(SpanKind::Startup),
        selected(SpanKind::Data),
        names(&plan.imports),
        names(&plan.exports),
        names(&plan.roots),
        array(reach.paths),
        names(&plan.planned),
        names(&reach.emitted),
        names(&reach.reachable),
        padding,
        external,
        image.virtual_bytes,
        reach.runtime,
        reach.dead,
        ratio,
        unattributed,
        object
    ))
}

#[cfg(test)]
mod tests;
