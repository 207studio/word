use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::*;

use crate::{PkgError, PkgErrorCode};

pub(crate) fn extern_signature(f: &ExternFnDecl) -> String {
    let mut effects = f.effects.clone();
    effects.sort();
    effects.dedup();
    let mut signature = format!(
        "({}) -> {} eff {{{}}}",
        param_signature(&f.params),
        f.ret_ty.display(),
        effects.join(", ")
    );
    if !f.requires.is_empty() || !f.ensures.is_empty() {
        let names = f.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>();
        signature.push_str(&format!(" ({})", names.join(", ")));
        for (kind, clauses) in [("req", &f.requires), ("ens", &f.ensures)] {
            for clause in clauses {
                signature.push_str(&format!(" {kind} {}", clause.to_source()));
            }
        }
    }
    signature
}

fn param_signature(params: &[Param]) -> String {
    params
        .iter()
        .map(|p| {
            format!(
                "{:?} {} {}",
                p.ownership,
                p.ty.display(),
                p.refinement
                    .as_ref()
                    .map(Expr::to_source)
                    .unwrap_or_default()
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn import_matches_export(import: &ExternFnDecl, export: &FnDecl) -> bool {
    param_signature(&import.params) == param_signature(&export.params)
        && import.ret_ty == export.ret_ty
        && export.requires.is_empty()
        && (import.ensures.is_empty()
            || (import
                .params
                .iter()
                .map(|p| &p.name)
                .eq(export.params.iter().map(|p| &p.name))
                && import
                    .ensures
                    .iter()
                    .map(Expr::to_source)
                    .eq(export.ensures.iter().map(Expr::to_source))))
        && export.effects.iter().all(|e| import.effects.contains(e))
}

fn conflict(name: &str, crate_name: &str, message: String) -> PkgError {
    PkgError::new(PkgErrorCode::DuplicateSymbol, message)
        .with_crate(crate_name)
        .with_hint(format!(
            "give C symbol '{}' one definition and identical `extern \"C\"` declarations",
            name
        ))
}

pub(crate) fn unify_foreign_symbols(
    prog: &mut Program,
    prefer_import: &BTreeSet<String>,
) -> Result<(), PkgError> {
    let mut exports: BTreeMap<&str, &FnDecl> = BTreeMap::new();
    for f in prog.functions.iter().filter(|f| f.is_extern_c) {
        if let Some(prev) = exports.insert(&f.name, f) {
            return Err(conflict(
                &f.name,
                &f.crate_name,
                format!(
                    "C symbol '{}' is exported by both crate '{}' and crate '{}'",
                    f.name, prev.crate_name, f.crate_name
                ),
            ));
        }
    }

    let mut imports: BTreeMap<&str, &ExternFnDecl> = BTreeMap::new();
    let mut kept: Vec<ExternFnDecl> = Vec::new();
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    for d in &prog.extern_fns {
        if let Some(prev) = imports.get(d.name.as_str()) {
            if extern_signature(prev) != extern_signature(d) {
                return Err(conflict(
                    &d.name,
                    &d.crate_name,
                    format!(
                        "conflicting extern declarations of '{}': crate '{}' declares {} but crate '{}' declares {}",
                        d.name,
                        prev.crate_name,
                        extern_signature(prev),
                        d.crate_name,
                        extern_signature(d)
                    ),
                ));
            }
            continue;
        }
        imports.insert(&d.name, d);
        if let Some(export) = exports.get(d.name.as_str()) {
            if !import_matches_export(d, export) {
                return Err(conflict(
                    &d.name,
                    &d.crate_name,
                    format!(
                        "extern declaration of '{}' in crate '{}' does not match its export in crate '{}' (parameters, return type, refinements and any declared postconditions must match, the export must have no `req` and no effect missing from the declaration)",
                        d.name, d.crate_name, export.crate_name
                    ),
                ));
            }
            if !prefer_import.contains(&d.name) {
                continue;
            }
            shadowed.insert(d.name.clone());
        }
        kept.push(d.clone());
    }

    prog.functions
        .retain(|f| !(f.is_extern_c && shadowed.contains(&f.name)));
    prog.extern_fns = kept;
    Ok(())
}
