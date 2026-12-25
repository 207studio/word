mod defaults;
pub mod surface;

pub use surface::{desugar_control_exprs, program_has_control_exprs, resolve_surface};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_gate_v12;
