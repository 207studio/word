mod builtins;
pub mod dce;
mod ffi;
mod opaque;
pub mod resolve;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_gate;
#[cfg(test)]
mod tests_gate_v12;
#[cfg(test)]
mod tests_p3;

pub use builtins::reject_builtin_names;
pub use dce::{eliminate_dead_code, DceStats};
pub use resolve::{ResolvedCrate, ResolvedWorkspace};
pub use word_manifest::{
    find_std_root, graph, is_valid_crate_name, manifest, normalize_crate_ident, CrateKind,
    CrateSpec, DepSpec, ManifestFile, PackageManifest, PkgError, PkgErrorCode, WorkspaceGraph,
    WorkspaceManifest,
};
