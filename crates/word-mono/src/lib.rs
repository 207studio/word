mod closure;
mod elaborate;
mod infer;
mod mangle;
mod mono;
mod receivers;
mod refs;
mod subst;
mod walk;

#[cfg(test)]
mod tests;

pub use elaborate::{
    diagnose_program, elaborate_program, elaborate_program_with, elaborate_templates, plan,
    plan_with, public_instances,
};
pub use mono::{monomorphize_program, MonoPlan, MonoSeeds, PlanMode};
pub use word_hir::canonical_key;
