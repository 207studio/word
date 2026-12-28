use crate::hir::IntrinsicKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResultRule {
    Word,
    UnsignedWord,
    Float64,
    Byte,
    Unit,
    Bytes,
    ThreadRunning,
    OsResult(&'static str),
    SameAsFirst,
    ElemOfFirst,
    SliceOfFirstElem,
    TypeArg,
    SliceOfTypeArg,
    Numeric,
    Old,
}

#[derive(Clone, Copy)]
pub(crate) struct Intrinsic {
    pub kind: IntrinsicKind,
    pub result: ResultRule,
}

const fn row(
    name: &'static str,
    kind: IntrinsicKind,
    result: ResultRule,
) -> (&'static str, Intrinsic) {
    (name, Intrinsic { kind, result })
}

use IntrinsicKind as K;
use ResultRule as R;

const TABLE: &[(&str, Intrinsic)] = &[
    row("io.write_str", K::Io, R::Word),
    row("io.write_slice", K::Io, R::Word),
    row("io.write", K::Io, R::Word),
    row("fmt.float_byte", K::FloatByte, R::Word),
    row("math.sqrt_f64", K::SqrtF64, R::Float64),
    row("bits.popcount", K::BitCount, R::Word),
    row("bits.clz", K::BitCount, R::Word),
    row("bits.ctz", K::BitCount, R::Word),
    row("io.print", K::Io, R::Word),
    row("io.println", K::Io, R::Word),
    row("io.print_i64", K::Io, R::Word),
    row("io.stdin", K::Io, R::Word),
    row("io.read", K::Io, R::Word),
    row("io.read_line", K::Io, R::Word),
    row("clock.now_ns", K::Clock, R::Word),
    row("time.sleep_ms", K::Clock, R::Word),
    row("hw.in", K::Hw, R::Word),
    row("hw.mmio_read64", K::Hw, R::Word),
    row("hw.rdtsc", K::Hw, R::Word),
    row("hw.out", K::Hw, R::Unit),
    row("hw.mmio_write64", K::Hw, R::Unit),
    row("slice.len", K::SliceLen, R::Word),
    row("slice.ptr", K::SlicePtr, R::Word),
    row("slice.load_i64", K::SliceLoad, R::Word),
    row("slice.load_u8", K::SliceLoad, R::Byte),
    row("slice.set", K::SliceSet, R::Unit),
    row("slice.store_u8", K::SliceSet, R::Unit),
    row("slice.store_i64", K::SliceStore, R::Unit),
    row("slice.from_buf", K::SliceFromBuf, R::Bytes),
    row("slice.from_str", K::SliceFromStr, R::Bytes),
    row("slice.sub", K::SliceSub, R::SameAsFirst),
    row("slice.subslice", K::SliceSub, R::SameAsFirst),
    row("slice.get", K::SliceGet, R::ElemOfFirst),
    row("slice.from_array", K::SliceFromArray, R::SliceOfFirstElem),
    row("str.ptr", K::StrPtr, R::Word),
    row("str.len", K::SliceLen, R::Word),
    row("mem.alloc", K::MemAlloc, R::Word),
    row("mem.try_alloc", K::MemAlloc, R::Word),
    row("mem.realloc", K::MemRealloc, R::Word),
    row("mem.free", K::MemFree, R::Unit),
    row("mem.load_i64", K::MemLoad, R::Word),
    row("mem.load_u64", K::MemLoad, R::Word),
    row("mem.load_u8", K::MemLoad, R::Byte),
    row("mem.store_u8", K::MemStore, R::Unit),
    row("mem.store_i64", K::MemStore, R::Unit),
    row("mem.store_u64", K::MemStore, R::Unit),
    row("mem.size_of", K::MemSizeOf, R::Word),
    row("mem.put", K::MemPut, R::Unit),
    row("mem.move_bytes", K::MemMove, R::Unit),
    row("mem.take", K::MemTake, R::TypeArg),
    row("mem.copy", K::MemCopy, R::TypeArg),
    row("mem.place", K::MemPlace, R::TypeArg),
    row("mem.slice", K::MemSlice, R::SliceOfTypeArg),
    row("rt.trap", K::Trap, R::Unit),
    row("atomic.load", K::Atomic, R::Word),
    row("atomic.cas", K::Atomic, R::Word),
    row("atomic.fetch_add", K::Atomic, R::Word),
    row("atomic.store", K::Atomic, R::Unit),
    row("sync.wait", K::Atomic, R::Unit),
    row("sync.wake_one", K::Atomic, R::Unit),
    row("thread.spawn", K::Thread, R::ThreadRunning),
    row("thread.join", K::Thread, R::Word),
    row("thread.wait", K::Thread, R::Word),
    row("os.argc", K::Os, R::Word),
    row("os.cwd", K::Os, R::Word),
    row("os.argv", K::Os, R::Bytes),
    row("os.env", K::Os, R::Bytes),
    row("os.env_len", K::Os, R::Word),
    row("os.exec_sh", K::Os, R::Word),
    row("os.syscall6", K::Os, R::Word),
    row("os.exit", K::Os, R::Unit),
    row("fs.open", K::Fs, R::OsResult("FileResult")),
    row("fs.read", K::Fs, R::Word),
    row("fs.write", K::Fs, R::Word),
    row("fs.close", K::Fs, R::Word),
    row("fs.seek", K::Fs, R::Word),
    row("fs.remove_file", K::Fs, R::Word),
    row("fs.stat", K::Fs, R::Word),
    row("fs.read_dir", K::Fs, R::Word),
    row("net.tcp_listen", K::Net, R::OsResult("TcpListenerResult")),
    row("net.tcp_accept", K::Net, R::OsResult("TcpStreamResult")),
    row("net.tcp_connect", K::Net, R::OsResult("TcpStreamResult")),
    row("net.send", K::Net, R::Word),
    row("net.recv", K::Net, R::Word),
    row("net.close", K::Net, R::Word),
    row("net.set_read_timeout", K::Net, R::Word),
    row("net.set_write_timeout", K::Net, R::Word),
    row("net.poll_readable", K::Net, R::Word),
    row("bits_i64_to_u64", K::Other, R::UnsignedWord),
    row("bits_u64_to_i64", K::Other, R::Word),
    row("min", K::Min, R::Numeric),
    row("max", K::Max, R::Numeric),
    row("sat_sub", K::SatSub, R::Numeric),
    row("wrapping_add", K::Wrapping, R::Numeric),
    row("wrapping_sub", K::Wrapping, R::Numeric),
    row("wrapping_mul", K::Wrapping, R::Numeric),
    row("old", K::Old, R::Old),
];

pub(crate) fn lookup(name: &str) -> Option<Intrinsic> {
    TABLE.iter().find(|(n, _)| *n == name).map(|(_, i)| *i)
}

impl IntrinsicKind {
    pub fn from_name(name: &str) -> Self {
        lookup(name).map_or(Self::Other, |i| i.kind)
    }
}
