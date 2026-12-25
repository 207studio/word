use std::thread::Builder;

const DEEPEST_ACCEPTED_INPUT_BYTES: usize = 10 << 20;
const MARGIN: usize = 6;

pub fn compiler_thread() -> Builder {
    Builder::new().stack_size(DEEPEST_ACCEPTED_INPUT_BYTES * MARGIN)
}
