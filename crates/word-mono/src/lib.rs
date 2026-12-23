mod infer;
mod mangle;
mod mono;
mod refs;
mod subst;
mod walk;

#[cfg(test)]
mod tests;

pub use mono::monomorphize_program;
