#![cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "x86_64")
))]

mod support;

use std::fs;
use std::process::Command;
use support::Scratch;

fn run(cmd: &mut Command) {
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "{cmd:?}: {out:?}");
}

fn verify_and_run(dir: &Scratch, source: &str, library: &str) {
    fs::write(dir.0.join("main.word"), source).unwrap();
    run(&mut dir.wordc(&["verify", "main.word", "--no-cache", "--jobs=1"]));
    run(&mut dir.wordc(&[
        "build",
        "main.word",
        "--release",
        "--no-cache",
        "--jobs=1",
        "--linker=system",
        "--link-search=.",
        &format!("--link-lib={library}"),
        "-o",
        "app",
    ]));
    run(&mut Command::new(dir.0.join("app")));
}

fn with_c_helper(c: &str, source: &str) {
    let dir = Scratch::new();
    fs::write(dir.0.join("probe.c"), c).unwrap();
    run(Command::new("cc")
        .current_dir(&dir.0)
        .args(["-c", "probe.c", "-o", "probe.o"]));
    run(Command::new("ar")
        .current_dir(&dir.0)
        .args(["rcs", "libprobe.a", "probe.o"]));
    verify_and_run(&dir, source, "probe");
}

#[test]
fn opaque_handle_round_trips_with_c_string_and_slice() {
    with_c_helper(
        r#"
#include <stdint.h>
#include <string.h>
typedef struct { void *ptr; } Handle;
static int token;
void acquire(Handle *out) { out->ptr = &token; }
void *inspect(const Handle *handle, void *raw, const char *label,
              const uint8_t *bytes, size_t len, int64_t marker) {
    if (handle->ptr != &token || raw != &token || strcmp(label, "db") != 0)
        return NULL;
    if (len != 3 || memcmp(bytes, "abc", len) != 0 || marker != 42)
        return NULL;
    return raw;
}
"#,
        r#"
struct Handle { ptr: i64 }
struct Label { data: [u8; 3] }
extern "C" {
    fn acquire(inout handle: Handle) req handle.ptr == 0 ens handle.ptr != 0;
    fn inspect(view handle: Handle, raw: i64, view label: Label, view bytes: Slice<u8>, marker: i64) -> i64
        req handle.ptr != 0 && raw == handle.ptr;
}
fn main() -> i64 eff { ffi } {
    let handle = Handle { ptr: 0 };
    acquire(handle);
    let label = Label { data: [100, 98, 0] };
    let raw = inspect(handle, handle.ptr, label, "abc", 42);
    if raw == 0 || raw != handle.ptr { ret 1; }
    ret 0;
}
"#,
    );
}

#[test]
fn c_writes_both_fields_of_inout_struct() {
    with_c_helper(
        r#"
#include <stdint.h>
typedef struct { int64_t x, y; } CPoint;
void fill_point(CPoint *p) {
    p->x = 4294967297;
    p->y = -17;
}
"#,
        r#"
struct CPoint { x: i64, y: i64 }
extern "C" fn fill_point(inout p: CPoint) ens p.x == 4294967297 && p.y == -17;
fn main() -> i64 eff { ffi } {
    let point = CPoint { x: 0, y: 0 };
    fill_point(point);
    assert(point.x == 4294967297 && point.y == -17);
    if point.x != 4294967297 || point.y != -17 { ret 1; }
    ret 0;
}
"#,
    );
}

#[test]
fn sqlite_in_memory_insert_changes_two_rows() {
    verify_and_run(
        &Scratch::new(),
        include_str!("../../../examples/ffi_sqlite3/src/main.word"),
        "sqlite3",
    );
}

#[test]
fn sqlite_exec_returns_an_owned_error_message() {
    verify_and_run(
        &Scratch::new(),
        r#"
struct SqliteDb { ptr: i64 }
struct OutErr { ptr: i64 }
extern "C" {
    fn sqlite3_open(view path: [u8; 9], inout db: SqliteDb) -> i32;
    fn sqlite3_exec(db: i64, view sql: [u8; 8], callback: i64, arg: i64, inout err: OutErr) -> i32
        req db != 0 && callback == 0 && arg == 0 && err.ptr == 0;
    fn sqlite3_free(ptr: i64);
    fn sqlite3_close(db: i64) -> i32 req db != 0;
}
fn main() -> i64 eff { ffi } {
    let path: [u8; 9] = [58, 109, 101, 109, 111, 114, 121, 58, 0];
    let db = SqliteDb { ptr: 0 };
    let opened = sqlite3_open(path, db);
    if db.ptr == 0 { ret 1; }
    if opened != 0 { sqlite3_close(db.ptr); ret 2; }
    let err = OutErr { ptr: 0 };
    let invalid: [u8; 8] = [66, 65, 68, 59, 0, 0, 0, 0];
    let rc = sqlite3_exec(db.ptr, invalid, 0, 0, err);
    let message = err.ptr;
    sqlite3_free(message);
    let closed = sqlite3_close(db.ptr);
    if rc == 0 || message == 0 || closed != 0 { ret 3; }
    ret 0;
}
"#,
        "sqlite3",
    );
}

#[test]
fn ws_run_honors_manifest_link_libs() {
    let dir = Scratch::new();
    fs::create_dir_all(dir.0.join("src")).unwrap();
    fs::write(
        dir.0.join("Word.toml"),
        include_str!("../../../examples/ffi_sqlite3/Word.toml"),
    )
    .unwrap();
    fs::write(
        dir.0.join("src/main.word"),
        include_str!("../../../examples/ffi_sqlite3/src/main.word"),
    )
    .unwrap();
    run(&mut dir.wordc(&["ws", "run", ".", "--no-cache", "--jobs=1"]));
}
