mod defaults;
pub mod proof;
pub mod surface;

pub use surface::{
    desugar_control_exprs, desugar_with_try, program_has_control_exprs, resolve_names_and_defaults,
    resolve_surface,
};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_gate_v12;
