mod closure;
mod elaborate;
mod infer;
mod mangle;
mod mono;
mod refs;
mod subst;
mod walk;

#[cfg(test)]
mod tests;

pub use elaborate::{elaborate_program, elaborate_program_with, elaborate_templates};
pub use mono::monomorphize_program;
