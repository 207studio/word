use std::collections::BTreeMap;

const RESERVED: &str = "__";

pub(crate) fn in_source_terms(text: String) -> String {
    if !text.contains(RESERVED) {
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
        if !token.starts_with(RESERVED) {
            out.push_str(token);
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
    witness
        .into_iter()
        .filter(|(name, _)| !name.starts_with(RESERVED))
        .collect()
}
