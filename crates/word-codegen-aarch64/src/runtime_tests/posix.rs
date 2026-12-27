use super::*;

pub(super) fn clock_and_heap() -> IrModule {
    let (mut f, _) = F::new(0, "main", None);
    for ms in [-1, 1 << 31] {
        let ms = f.int(ms);
        let result = f.intr(K::TimeSleepMs, &[ms]);
        f.check_negative(result, 1);
    }
    let start = f.intr(K::ClockNowNs, &[]);
    let delay = f.int(5);
    let result = f.intr(K::TimeSleepMs, &[delay]);
    f.check_eq(result, 0, 2);
    let end = f.intr(K::ClockNowNs, &[]);
    let elapsed = f.bin(IrBinOp::Sub, end, start);
    f.check_ge(elapsed, 4_000_000, 3);
    for size in [-1, 0, 268435457] {
        let size = f.int(size);
        let ptr = f.intr(K::MemTryAlloc, &[size]);
        f.check_eq(ptr, 0, 4);
    }
    for size in [8, 65536, 268435456] {
        let size = f.int(size);
        let ptr = f.intr(K::MemTryAlloc, &[size]);
        f.check_ge(ptr, 1, 5);
        let init = f.load(ptr, 0, MemWidth::I64);
        f.check_eq(init, 0, 6);
        f.store(ptr, 0, size);
        f.unit(K::MemFree, &[ptr, size]);
    }
    f.ret(0);
    M::default().module(vec![f])
}

#[test]
fn sleep_and_fallible_allocation() {
    both(
        |_| clock_and_heap(),
        &[],
        &[],
        |os, out| assert_code(os, &out, 0),
    );
}

pub(super) fn files() -> IrModule {
    let mut m = M::default();
    let (mut f, _) = F::new(0, "main", None);
    let zero = f.int(0);
    let one = f.int(1);
    let two = f.int(2);
    let three = f.int(3);
    let neg = f.int(-1);
    let cap = f.int(8192);
    let buf = f.slot(8192);
    let n = f.intr(K::FsRead, &[zero, buf, cap]);
    f.check_eq(n, 3, 1);
    let ch = f.load(buf, 2, MemWidth::U8);
    f.check_eq(ch, 10, 2);
    let eof = f.intr(K::FsRead, &[zero, buf, cap]);
    f.check_eq(eof, 0, 3);
    let small = f.intr(K::OsCwd, &[buf, one]);
    f.check_negative(small, 4);
    let n = f.intr(K::OsCwd, &[buf, cap]);
    f.check_ge(n, 1, 5);
    let exact = f.intr(K::OsCwd, &[buf, n]);
    let fits = f.bin(IrBinOp::Eq, exact, n);
    f.check(fits, 31);
    f.intr(K::IoPrintln, &[buf, n]);
    let (file, len) = m.str(&mut f, "sample");
    let (dir, dl) = m.str(&mut f, "entries");
    let fd = f.intr(K::FsOpen, &[file, len, zero, zero]);
    f.check_ge(fd, 0, 6);
    for (offset, whence, want) in [(one, zero, 1), (two, one, 3), (neg, two, 4)] {
        let pos = f.intr(K::FsSeek, &[fd, offset, whence]);
        f.check_eq(pos, want, 7);
    }
    let bad = f.intr(K::FsSeek, &[fd, zero, three]);
    f.check_negative(bad, 8);
    f.intr(K::FsClose, &[fd]);
    f.store(buf, 0, neg);
    let small = f.intr(K::FsStat, &[file, len, buf, two]);
    f.check_negative(small, 9);
    let untouched = f.load(buf, 0, MemWidth::I64);
    f.check_eq(untouched, -1, 10);
    let stat = f.intr(K::FsStat, &[file, len, buf, three]);
    f.check_eq(stat, 0, 11);
    let size = f.load(buf, 0, MemWidth::I64);
    f.check_eq(size, 5, 12);
    let kind = f.load(buf, 8, MemWidth::I64);
    f.check_eq(kind, 1, 13);
    let mtime = f.load(buf, 16, MemWidth::I64);
    f.intr(K::IoPrintln, &[mtime]);
    let stat = f.intr(K::FsStat, &[dir, dl, buf, three]);
    f.check_eq(stat, 0, 14);
    let kind = f.load(buf, 8, MemWidth::I64);
    f.check_eq(kind, 2, 15);
    let (nul, nl) = m.str(&mut f, "sample\0x");
    let huge = f.int(4096);
    for (p, l) in [(nul, nl), (file, huge)] {
        let bad = f.intr(K::FsStat, &[p, l, buf, three]);
        f.check_negative(bad, 16);
        let bad = f.intr(K::FsRemoveFile, &[p, l]);
        f.check_negative(bad, 17);
    }
    let (nul_dir, nul_len) = m.str(&mut f, "entries\0x");
    for (path, length) in [(nul_dir, nul_len), (dir, huge)] {
        let bad = f.intr(K::FsReadDir, &[path, length, buf, cap]);
        f.check_negative(bad, 26);
    }
    let bad = f.intr(K::FsReadDir, &[file, len, buf, cap]);
    f.check_negative(bad, 18);
    let bad = f.intr(K::FsRemoveFile, &[dir, dl]);
    f.check_negative(bad, 19);
    let ok = f.intr(K::FsRemoveFile, &[file, len]);
    f.check_eq(ok, 0, 20);
    let missing = f.intr(K::FsStat, &[file, len, buf, three]);
    f.check_negative(missing, 21);
    let small = f.intr(K::FsReadDir, &[dir, dl, buf, one]);
    f.check_eq(small, -75, 22);
    let n = f.intr(K::FsReadDir, &[dir, dl, buf, cap]);
    f.check_ge(n, 1, 23);
    let short = f.bin(IrBinOp::Sub, n, one);
    let small = f.intr(K::FsReadDir, &[dir, dl, buf, short]);
    f.check_eq(small, -75, 24);
    let exact = f.intr(K::FsReadDir, &[dir, dl, buf, n]);
    let same = f.bin(IrBinOp::Eq, exact, n);
    f.check(same, 25);
    let reopened = f.intr(K::FsOpen, &[dir, dl, zero, zero]);
    let reused_fd = f.bin(IrBinOp::Eq, reopened, fd);
    f.check(reused_fd, 27);
    f.intr(K::FsClose, &[reopened]);
    f.intr(K::IoWriteStr, &[buf, n]);
    f.ret(0);
    m.module(vec![f])
}

#[test]
fn stdin_cwd_seek_metadata_unlink_and_directory_retry() {
    let module = files();
    elf_from_module(&module).expect("Linux and Android ELF");
    let Some((dir, bin)) = link_macos(&module, None) else {
        return;
    };
    let sample = dir.join("sample");
    std::fs::write(&sample, b"hello").unwrap();
    let seconds = sample
        .metadata()
        .unwrap()
        .modified()
        .unwrap()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let entries = dir.join("entries");
    std::fs::create_dir(&entries).unwrap();
    let expected: BTreeSet<_> = (0..200).map(|i| format!("entry {i:03}")).collect();
    for name in &expected {
        std::fs::write(entries.join(name), []).unwrap();
    }
    let mut cmd = Command::new(bin);
    cmd.current_dir(&dir).stdin(Stdio::piped());
    let out = finish(cmd, Some(b"hi\n"));
    assert_code(Os::Mac, &out, 0);
    assert!(!sample.exists());
    let prefix = format!("{}\n{seconds}\n", dir.display());
    let names = std::str::from_utf8(&out.stdout)
        .unwrap()
        .strip_prefix(&prefix)
        .unwrap();
    assert!(names.ends_with('\0'));
    let mut actual: Vec<_> = names
        .split_terminator('\0')
        .filter(|s| !matches!(*s, "." | ".."))
        .collect();
    actual.sort_unstable();
    assert_eq!(actual, expected.into_iter().collect::<Vec<_>>());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn exhausted_calloc_and_mmap_return_null() {
    let (mut f, _) = F::new(0, "main", None);
    for size in [8, 65536] {
        let size = f.int(size);
        let ptr = f.intr(K::MemTryAlloc, &[size]);
        f.check_eq(ptr, 0, 1);
    }
    f.ret(0);
    let module = M::default().module(vec![f]);
    let shim = r#"
#include <stdlib.h>
#include <sys/mman.h>
void *calloc(size_t count, size_t size) { return NULL; }
void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t offset) { return MAP_FAILED; }
"#;
    if let Some((dir, bin)) = link_macos(&module, Some(shim)) {
        let out = run_native(dir, bin, &[], &[]);
        assert_code(Os::Mac, &out, 0);
    }
}

#[test]
fn seek_only_links_seek_and_errno() {
    use word_ir::live::{capture, SpanKind};
    let (mut f, _) = F::new(0, "main", None);
    let z = f.int(0);
    let result = f.intr(K::FsSeek, &[z, z, z]);
    f.ret_val(result);
    let module = M::default().module(vec![f]);
    for apple in [false, true] {
        let (output, plan) = capture(true, || {
            if apple {
                crate::macho64::compile_ir_to_macho_arm64_bytes(&module, ApplePlatform::MacOS)
            } else {
                elf_from_module(&module)
            }
        });
        output.unwrap();
        let plan = plan.unwrap();
        let emitted: BTreeSet<_> = plan
            .spans
            .iter()
            .filter(|s| s.kind == SpanKind::Helper)
            .map(|s| s.owner.clone())
            .collect();
        assert_eq!(plan.planned, emitted);
        if apple {
            assert_eq!(
                plan.imports,
                BTreeSet::from(["__error".into(), "lseek".into()])
            );
            assert_eq!(emitted.len(), 2);
        } else {
            assert!(plan.imports.is_empty());
            assert_eq!(emitted.len(), 1);
        }
    }
}
