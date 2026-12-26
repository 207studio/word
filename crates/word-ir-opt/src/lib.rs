pub mod opt;

pub use opt::{optimize_cached, optimize_module, OptReport};

#[cfg(test)]
mod testkit;
#[cfg(test)]
mod tests_cfg;
#[cfg(test)]
mod tests_dce;
#[cfg(test)]
mod tests_float;
#[cfg(test)]
mod tests_fold;
#[cfg(test)]
mod tests_inline;
#[cfg(test)]
mod tests_loops;
#[cfg(test)]
mod tests_mem;
#[cfg(test)]
mod tests_programs;
#[cfg(test)]
mod tests_promote;
#[cfg(test)]
mod tests_scalar;
