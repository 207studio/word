pub mod interp;

pub use interp::{
    interpret_entry, interpret_entry_with_hosts, interpret_fn, interpret_fn_with_hosts, HostCtx,
    HostFn, HostRegistry, InterpResult, InterpVal,
};
