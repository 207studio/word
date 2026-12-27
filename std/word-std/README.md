# WORD standard library

Use `--std=std/word-std` from the repository root. The examples below use the source import names, such as `use std_collections::*;`.

## Reading a pipe

```word
fn main() -> i64 eff { io } {
    let data: [u8; 256] = [0; 256];
    let buf = slice.from_array(data, 0, 256);
    let n = io.read_line(io.stdin(), buf);
    if n > 0 { io.write_slice(slice.sub(buf, 0, n)); }
    ret 0;
}
```

`io.read(buf)` reads a chunk. `io.read_line(buf)` stops at LF, capacity or EOF and includes LF when present. Both accept an optional first argument of `io.stdin()`. They return an `i64` byte count or a negative error. With nonempty storage, zero means EOF. Read again if a line filled the buffer before LF. A final partial line still counts. These calls require a writable slice and the `io` effect. The WASM32 target rejects them during verification.

## Files and processes

Use a native hosted target for file and socket operations. The pure interpreter does not run these OS calls. Import `std_fs` and use byte slices for paths. The file operations below return `Result<T, i64>` with a positive error code. A `File` closes when dropped.

| Call | Success value |
|---|---|
| `read_dir(path)` | A `Vec<String>` of entry names excluding `.` and `..` |
| `stat(path)` | A `FileStat` containing `is_file`, `is_dir`, `size` in bytes and `mtime` in whole seconds since the Unix epoch |
| `file_seek(f, offset)` | The new absolute byte position |
| `file_seek_from(f, offset, origin)` | The new position relative to start (0), current position (1) or end (2) |
| `remove_file(path)` | Zero on successful removal |

`std_os` exposes `args()`, `env(key)` and `cwd()` on Windows as well as the supported Unix targets. The program name is the first argument. Keys must contain 1 through 255 bytes. A present empty variable returns `Some` with an empty string. A missing variable or a key outside the length limit returns `None`. Windows and iOS return `Err(78)` for `exec(cmd)`. See the [file and process example](../../crates/word-cli/tests/fixtures/host_files.word).

## JSON scalars

Import `std_json`, parse the input with `parse(bytes, default_limits())` and start at `root(doc)`. Use `get(doc, parent, key)` for objects or `at(doc, parent, index)` for arrays. Both return `Option<i64>` node indices.

Pass `(doc, node)` to `string_value`, `bool_value`, `i64_value` or `f64_value`. Each returns `None` on a type mismatch or invalid index. Integer extraction also rejects fractions, exponent notation and signed overflow. Floating-point overflow yields `None`. Underflow can round to signed zero. See the [JSON examples](../../examples/json_test.word).

## Reusing a TCP buffer

`std_net` provides `stream_read_into(s, buf)` for a mutable stream and writable byte slice. Only the first `n` bytes of an `Ok(n)` read contain new data. With a nonempty buffer, `Ok(0)` means EOF. Reuse the slice across calls. For an append operation use `stream_read(s, out, max)` with a `Vec<u8>`.

`set_read_timeout(s, ms)`, `set_write_timeout(s, ms)` and `poll_readable(s, ms)` accept 0 through 2147483647 milliseconds. Zero disables a socket timeout and makes a poll immediate. `Ok(false)` means the poll timed out. Readiness can also signal EOF. See the [loopback client](../../crates/word-cli/tests/fixtures/reuse_stream.word).

## Recoverable growth and scoped workers

`xs.try_reserve(need)` requests total element capacity. `xs.try_push(value)` consumes its argument, including on failure. Both return `Result<(), AllocError>`. On `CapacityOverflow` or `OutOfMemory`, length, capacity and initialized elements remain unchanged. See the [allocation examples](../../examples/alloc_test.word).

The verifier rejects raw `Thread@Running` handles in vectors and arrays. Keep workers in a `Vec<ScopedThread>` by calling `workers.push(scoped_thread(thread.spawn(worker, job)))`. Calling `scoped_join` consumes one popped owner. Dropping the vector joins every remaining worker, including on early return. Both paths discard worker results. Use `thread.join` directly on a single raw handle when its return value is needed. The [scoped worker example](../../examples/scoped_workers.word) shares an atomic total across jobs.

## Numbers and time

- `std_core` supplies deterministic SplitMix64 sequences. Initialize with `let rng = rng_new(42);` and draw with `rng.next_u64()`. See the [seeded examples](../../examples/rng_test.word).
- `math.sqrt_f64(x)` takes and returns `f64`. For `i64` and `u64`, `bits.popcount`, `bits.clz` and `bits.ctz` count set bits, leading zeros and trailing zeros. Both zero counts return 64 for input zero.
- `time.sleep_ms(ms)` requires the `clock` effect and accepts 0 through 2147483647 milliseconds. It returns zero on success. Hosted native targets wait for the requested duration. The interpreter advances its simulated clock. WASM32 rejects the call during verification.
