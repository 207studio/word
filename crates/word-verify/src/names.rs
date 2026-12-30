use std::collections::BTreeMap;

const RESERVED: &str = "__";
const PAYLOAD: &str = "word_local_payload_";

pub(crate) fn capture_names(
    program: &word_ast::Program,
    owner: &str,
    name: &str,
) -> BTreeMap<String, String> {
    let mut names = BTreeMap::new();
    if !word_ast::is_closure_body_name(name) {
        return names;
    }
    let Some(body) = program
        .functions
        .iter()
        .find(|f| f.name == name && f.crate_name == owner)
    else {
        return names;
    };
    let mut sources: std::collections::HashMap<_, std::collections::BTreeSet<_>> = body
        .params
        .iter()
        .filter(|p| p.name.starts_with("__capture_"))
        .map(|p| (p.span, Default::default()))
        .collect();
    if sources.is_empty() {
        return names;
    }
    for f in program
        .functions
        .iter()
        .filter(|f| f.crate_name == owner && !word_ast::is_closure_body_name(&f.name))
    {
        let mut pending = Vec::new();
        word_verify_contracts::contract_stmt_exprs(&f.body, &mut pending);
        while let Some(e) = pending.pop() {
            if let Some(paths) = sources.get_mut(&e.span) {
                if let Some(path) = crate::summary::field_path(e) {
                    if !path.starts_with(RESERVED) {
                        paths.insert(path);
                    }
                    continue;
                }
            }
            pending.extend(crate::own::children(e));
        }
    }
    for p in body
        .params
        .iter()
        .filter(|p| p.name.starts_with("__capture_"))
    {
        if let Some(paths) = sources.get(&p.span).filter(|set| set.len() == 1) {
            if let Some(path) = paths.first() {
                names.insert(p.name.clone(), path.clone());
            }
        }
    }
    names
}

pub(crate) fn in_source_terms(text: String, captures: &BTreeMap<String, String>) -> String {
    if !text.contains(RESERVED) && !text.contains(PAYLOAD) {
        return text;
    }
    let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(first) = rest.chars().next() {
        let end = rest
            .find(|c| is_name(c) != is_name(first))
            .unwrap_or(rest.len());
        let (token, tail) = rest.split_at(end);
        rest = tail;
        if token.starts_with(PAYLOAD) {
            out.push_str("<payload>");
        } else if !token.starts_with(RESERVED) {
            out.push_str(token);
        } else if let Some(source) = captures.get(token) {
            out.push_str(source);
        } else if let Some(i) = token
            .strip_prefix("__capture_")
            .or_else(|| token.strip_prefix("__env_"))
        {
            out.push_str("capture ");
            out.push_str(i);
        } else if token == "__iface" {
            rest = tail.strip_prefix("::").unwrap_or(tail);
        } else if token.starts_with("__for_lo_") {
            out.push_str("<loop start>");
        } else if token.starts_with("__for_hi_") {
            out.push_str("<loop end>");
        } else {
            out.push_str("<value>");
        }
    }
    out
}

pub(crate) fn in_source_witness(witness: BTreeMap<String, i128>) -> BTreeMap<String, i128> {
    let mut values = witness;
    values.retain(|name, _| {
        !name.starts_with('$') && !name.starts_with(RESERVED) && !name.contains(PAYLOAD)
    });
    let visible = |name: &str| {
        !name.contains('#')
            && !name.ends_with(".buf.cap")
            && !name.ends_with(".buf.ptr")
            && !name.contains(".table.")
            && !name.starts_with("old(__")
    };
    if values.keys().any(|name| visible(name)) {
        values.retain(|name, _| visible(name));
    }
    values
}

fn distance(a: &str, b: &str) -> usize {
    if a.len().abs_diff(b.len()) > 2 {
        return 3;
    }
    let mut row: Vec<_> = (0..=b.len()).collect();
    for (i, x) in a.bytes().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, y) in b.bytes().enumerate() {
            let cost = (diagonal + usize::from(x != y)).min(1 + row[j].min(row[j + 1]));
            diagonal = row[j + 1];
            row[j + 1] = cost;
        }
        if row.iter().all(|&cost| cost > 2) {
            return 3;
        }
    }
    row[b.len()]
}

pub(crate) fn suggest<'a>(
    mut hint: String,
    name: &str,
    choices: impl Iterator<Item = &'a str>,
) -> String {
    let query = name.to_ascii_lowercase();
    let best = choices
        .filter(|&s| s != name && !s.contains(RESERVED))
        .filter_map(|s| {
            let candidate = s.to_ascii_lowercase();
            let cost = distance(&query, &candidate);
            (cost <= 2
                || (candidate.len().min(query.len()) >= 3
                    && (query.contains(&candidate) || candidate.contains(&query))))
            .then_some((cost, query.len().abs_diff(candidate.len()), s))
        })
        .min();
    if let Some((_, _, best)) = best {
        hint.push_str(&format!("; did you mean `{best}`?"));
    }
    hint
}

impl crate::UnitCx<'_, '_> {
    fn visible_name<'a>(
        &self,
        f: &word_ast::FnDecl,
        owner: &str,
        public: bool,
        name: &'a str,
    ) -> Option<&'a str> {
        if owner != f.crate_name && !public {
            return None;
        }
        if let Some((prefix, short)) = name.split_once(RESERVED) {
            if prefix != owner.replace('-', "_")
                || owner != f.crate_name
                    && !self.program.uses.iter().any(|u| {
                        u.crate_name == prefix && u.symbols.iter().any(|s| s == "*" || s == short)
                    })
            {
                return None;
            }
            return Some(short);
        }
        Some(name)
    }

    pub(crate) fn suggest_method(
        &self,
        f: &word_ast::FnDecl,
        ty: Option<&word_ast::Type>,
        name: &str,
    ) -> String {
        let methods = self.program.functions.iter().filter_map(|decl| {
            let ty = ty?;
            let owner = decl.method_of.as_deref()?;
            let short = decl.method_name.as_deref()?;
            if decl.is_proof() || (decl.crate_name != f.crate_name && !decl.is_pub) {
                return None;
            }
            let matches = owner == ty.display()
                || matches!(ty, word_ast::Type::Generic {name, ..} if name == owner);
            matches.then_some(short)
        });
        suggest(
            "check the receiver type and method spelling".into(),
            name,
            methods,
        )
    }

    pub(crate) fn suggest_function(&self, f: &word_ast::FnDecl, name: &str) -> String {
        let functions = self
            .program
            .functions
            .iter()
            .filter(|decl| decl.mono_origin.is_none() && !decl.is_proof())
            .filter_map(|decl| self.visible_name(f, &decl.crate_name, decl.is_pub, &decl.name));
        let externs = self
            .program
            .extern_fns
            .iter()
            .filter_map(|decl| self.visible_name(f, &decl.crate_name, decl.is_pub, &decl.name));
        suggest(
            format!("define `fn {name}` or check spelling"),
            name,
            functions
                .chain(externs)
                .filter(|s| self.view.program.defs.lookup_fn(&f.crate_name, s).is_some()),
        )
    }

    pub(crate) fn suggest_struct(&self, f: &word_ast::FnDecl, name: &str, hint: String) -> String {
        let structs = self
            .program
            .structs
            .iter()
            .filter(|s| s.mono_origin.is_none())
            .filter_map(|s| self.visible_name(f, &s.crate_name, s.is_pub, &s.name))
            .filter(|s| {
                self.view
                    .program
                    .defs
                    .lookup(word_hir::DefKind::Struct, &f.crate_name, s)
                    .is_some()
            });
        suggest(hint, name, structs)
    }

    pub(crate) fn suggest_field(
        &self,
        f: &word_ast::FnDecl,
        owner: &str,
        field: &str,
        hint: String,
    ) -> String {
        suggest(
            hint,
            field,
            self.types
                .struct_decl(&f.crate_name, owner)
                .filter(|s| !s.is_opaque || s.crate_name == f.crate_name)
                .into_iter()
                .flat_map(|s| s.fields.iter().map(|(name, _)| name.as_str())),
        )
    }
}
