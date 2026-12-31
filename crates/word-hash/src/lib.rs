pub mod record;
pub mod sha256;
pub use sha256::{sha256_bytes, sha256_hex, Sha256};

mod abi;
mod builtins;
mod cache;
mod canon;
mod contract;
mod decls;
mod expand;
mod expr;
mod hasher;
mod index;
mod parametric;
pub use parametric::ProofTypes;
pub const RULES_VERSION: &str = "word-spec-v26";
mod proof;
mod refs;
mod sealed;
mod semantic;
mod stmt;

pub use abi::{cap_policy_hash, crate_abi_hash, WorkspaceAbi};
pub use builtins::is_builtin_callee;
pub use cache::{CrateProofCache, ProofCache, DOMAIN_PROOF};
pub use contract::{contract_hash, extern_contract_hash};
pub use expr::collect_fn_callees;
pub use hasher::DomainHasher;
pub use index::ProgramIndex;
pub use proof::{proof_unit_hash, proof_unit_hash_v2, target_data_model, ProofUnitContext};
pub use semantic::{proof_name, proof_summary, DependencyKind, ProofBody, ProofInputs};

/// Schema / verifier version baked into every v2 Merkle digest so soundness upgrades
/// cleanly invalidate stale proof certificates.
pub const SCHEMA_VERSION: &str = "word-v4.2";
/// Domain separation tag for public ABI / contract digests.
pub const DOMAIN_ABI_V2: &str = "WORD_ABI_V2";
/// Domain separation tag for full proof-unit digests.
pub const DOMAIN_PROOF_V2: &str = "WORD_PROOF_V2_SCOPED_BORROWS";

#[cfg(test)]
mod phase2_tests;

#[cfg(test)]
mod tests;
