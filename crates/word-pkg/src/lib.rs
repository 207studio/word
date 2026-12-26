mod builtins;
pub mod dce;
mod ffi;
mod opaque;
pub mod resolve;

#[cfg(test)]
mod test_support;
#[cfg(test)]
mod tests_cross_crate;
#[cfg(test)]
mod tests_gate;
#[cfg(test)]
mod tests_gate_v12;
#[cfg(test)]
mod tests_language;
#[cfg(test)]
mod tests_p3;
#[cfg(test)]
mod tests_regressions;
#[cfg(test)]
mod tests_visibility;
#[cfg(test)]
mod tests_workspace;

pub use builtins::reject_builtin_names;
pub use dce::{eliminate_dead_code, DceStats};
pub use resolve::{ResolvedCrate, ResolvedWorkspace};
pub use word_manifest::{
    find_std_root, graph, is_valid_crate_name, manifest, normalize_crate_ident, CrateKind,
    CrateSpec, DepSpec, KitRoots, ManifestFile, PackageManifest, PalManifest, PkgErrorCode,
    WorkspaceGraph, WorkspaceManifest,
};

pub type PkgError = word_manifest::PackageError<Vec<word_ast::EditCandidate>>;

fn with_parse_issue(mut error: PkgError, issue: word_parse::ParseIssue) -> PkgError {
    error.line = Some(issue.span.line);
    error.col = Some(issue.span.col);
    error.edits = issue.edits;
    error
}

pub fn diagnostic_edits(error: &PkgError) -> Vec<word_ast::EditCandidate> {
    error.edits.clone()
}
