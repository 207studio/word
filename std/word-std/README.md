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

## Values and collections

`std_core` exports `replace(slot, next)`, which returns the old value and transfers `next` into the slot, and `swap(left, right)`, which requires two disjoint writable places. Both work with move-only values. `option_is_some(o)` and `option_is_none(o)` borrow their argument. `option_unwrap_or(o, fallback)` consumes both arguments and drops the unused fallback when the payload is present. The equivalent methods are `o.is_some()`, `o.is_none()` and `o.unwrap_or(fallback)`.

Integer `sort()` and generic `sort_by(compare)` check for ordered or reversed runs before partitioning. Sparse disorder can be repaired by sorting a subset and checking the entire result. `Vec<String>.sort()` uses byte order, including embedded zero bytes, and moves owned strings during swaps. You can implement `Ord.compare` for another type and call `sort_ordered(xs)`. Sorting is unstable. Supply a consistent ordering to `sort_by`.

## JSON scalars

Import `std_json`, parse the input with `parse(bytes, default_limits())` and start at `root(doc)`. Use `get(doc, parent, key)` for objects or `at(doc, parent, index)` for arrays. Both return `Option<i64>` node indices.

Pass `(doc, node)` to `string_value`, `bool_value`, `i64_value` or `f64_value`. Each returns `None` on a type mismatch or invalid index. Integer extraction also rejects fractions, exponent notation and signed overflow. Floating-point overflow yields `None`. Underflow can round to signed zero. See the [JSON examples](../../examples/json_test.word).

## Reusing a JSON cursor

For JSON Lines, create `let cursor = json_cursor();` once and call `parse_into(cursor, line, limits)` for each byte slice. `Ok(root)` contains the root index. The cursor retains node and edge capacity across calls. Each parse invalidates all previous indices, including when parsing fails.

Use `cursor_get(cursor, line, root, key)` for object members and `cursor_at(cursor, parent, i)` for array entries. Pass the same unchanged input slice to `cursor_i64_value`, `cursor_bool_value`, `cursor_f64_value` or `cursor_string_into(cursor, line, index, output)`. The cursor stores offsets and holds no reference to the line. Length checks cannot distinguish two inputs of the same size. Finish all reads before refilling the buffer. Use `parse` to keep an independent document. See the [reuse and error cases](../../examples/json_stream_test.word) and the [streaming reader](../../bench/wave_b2/cursor.word).

## Reusing a TCP buffer

`std_net` provides `stream_read_into(s, buf)` for a mutable stream and writable byte slice. Only the first `n` bytes of an `Ok(n)` read contain new data. With a nonempty buffer, `Ok(0)` means EOF. Reuse the slice across calls. For an append operation use `stream_read(s, out, max)` with a `Vec<u8>`.

`set_read_timeout(s, ms)`, `set_write_timeout(s, ms)` and `poll_readable(s, ms)` accept 0 through 2147483647 milliseconds. Zero disables a socket timeout and makes a poll immediate. `Ok(false)` means the poll timed out. Readiness can also signal EOF. See the [loopback client](../../crates/word-cli/tests/fixtures/reuse_stream.word).

## Recoverable growth and scoped workers

`xs.try_reserve(need)` requests total element capacity. `xs.try_push(value)` consumes its argument, including on failure. Both return `Result<(), AllocError>`. On `CapacityOverflow` or `OutOfMemory`, length, capacity and initialized elements remain unchanged. See the [allocation examples](../../examples/alloc_test.word).

The verifier rejects raw `Thread@Running` handles in vectors and arrays. Keep workers in a `Vec<ScopedWorker>` by calling `workers.push(scoped_thread(thread.spawn(worker, job)))`. Use `scoped_join_value(worker)` to consume a popped owner and return its `i64` result. Use `scoped_join(worker)` to discard the result. Dropping the vector joins all remaining workers, including on early return. The [scoped worker example](../../examples/scoped_workers.word) shares an atomic total across jobs.

For a raw handle, `thread.wait(t)` waits for completion and caches the result. It borrows a named handle or field. The owner must still call `thread.join(t)` to release the handle. Only the first wait or join performs the native join.

### Typed thread results

Import `std_scoped::*` for `ScopedThread<T>`. Use `ScopedWorker` for a plain join handle. The alias `std_sync::ScopedThread` remains available for existing code. With both wildcard imports, use `std_scoped::ScopedThread<T>` to spell the result type explicitly in a workspace. Create a completion pair, move the sender into the worker and bind the matching handle to the return slot.

```word
fn message(own output: Completion<String>) -> i64 eff { mem, sync, diverge } {
    output.send(string_from_str("ready"));
    ret 0;
}

fn launch() -> Option<String> eff { mem, sync, thread, diverge } {
    let (sender, slot) = completion::<String>();
    let worker: ScopedThread<String> = slot.bind(thread.spawn(message, sender));
    ret worker.join();
}
```

`send` consumes the sender. Joining consumes the handle and yields `None` if the worker returned without sending. Dropping the handle joins the worker and releases any unclaimed value. A slot and its handle must belong to the same job. See the [owned result example](../../crates/word-cli/tests/fixtures/scoped_return.word).

### Bounded worker pool

Create the pool before spawning workers. Pass a fresh receiver to each worker and register the new thread immediately. The pool owns the queue and all registered workers, including during setup.

```word
let pool: WorkerPool<TcpStream> = worker_pool(8);
for i in 0..4 {
    let receiver = worker_receiver(pool);
    pool_add(pool, thread.spawn(serve, receiver));
}
```

Keep each worker in its receive loop until `worker_recv(receiver)` returns `Option::None`. Register at least one worker before the first submission. Use `pool_size(pool)` to read the count and `pool.worker_count` in contracts and loop invariants.

`pool_submit(pool, job)` transfers ownership to the FIFO and blocks while it holds `capacity` waiting jobs. Each worker can hold one additional job. Dropping the pool closes submissions, signals the workers to drain the queue and joins them. Workers must be able to finish independently of the submitting thread. The interpreter switches tasks at spawn, blocking waits, joins and completion.

The [HTTP example](../../examples/http_worker_pool.word) accepts a loopback port and request count. It uses four workers and eight queue slots. Run `python3 bench/wave_b2/thread_stress.py --wordc /path/to/wordc --requests 4096` on macOS or Linux to check every response and sample server thread count and resident memory. The test expects five threads, at most 64 MiB sampled RSS and at most 8 MiB growth after the first response.

## Numbers and time

- `std_core` supplies deterministic SplitMix64 sequences. Initialize with `let rng = rng_new(42);` and draw with `rng.next_u64()`. See the [seeded examples](../../examples/rng_test.word).
- `math.sqrt_f64(x)` takes and returns `f64`. For `i64` and `u64`, `bits.popcount`, `bits.clz` and `bits.ctz` count set bits, leading zeros and trailing zeros. Both zero counts return 64 for input zero.
- `time.sleep_ms(ms)` requires the `clock` effect and accepts 0 through 2147483647 milliseconds. It returns zero on success. Hosted native targets wait for the requested duration. The interpreter advances its simulated clock. WASM32 rejects the call during verification.
