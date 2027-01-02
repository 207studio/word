# WORD agent reference

Use the [cheatsheet](STD_CHEATSHEET.md) for examples and [docs/STD_API.md](STD_API.md) for all public std signatures.

## 1. CLI edit–verify–fix loop

```text
wordc verify <file> --format=agent [--std=std/word-std] [--spec-lock=<base.word>]
wordc fix <file> --format=agent [--spec-lock=<base.word>] [--budget-ms=N] [--no-cache]
wordc test <file> [--solver=z3] [--runtime-checks] [--no-cache]
wordc run <file> [-- args...]  |  wordc run --interp <file>
wordc build <file> --linker=system [--link-lib=<lib>] [--link-search=<dir>]
wordc ws verify <dir> --format=agent [--spec-lock=<base_dir> [--lock-tests]]
wordc ws build <dir> --crate=<name> [--linker=none]
wordc ws audit <dir> --format=agent
```

Save the baseline. Keep the target and imports fixed. A `--target` that differs from the seeded stdlib target triggers `W_TARGET_SEED_MISS`. A stale stdlib seed adds `W_STD_SEED_MISMATCH` to agent JSON `"warnings"`. Both seed warnings are advisory even under `--deny-warnings`. Require exit 0 and `"ok": true`.

- 0 means success. Native `run` and `ws run` forward program status (Unix signal N gives 128 + N).
- 1 covers verification rejection (including type, ownership, effect, mono and proof errors), lock failure, merge conflicts, failed tests and changes needed by `fmt --check`.
- 2 covers CLI usage, parsing, package resolution and target errors. `fmt` also uses 2 for I/O failures.
- 3 means a capability budget was exceeded. 4 covers direct I/O, codegen, linking, launch and interpreter errors.
- `test` reports input and harness failures as 1. `fix` reports repairable parse errors as 1. `fix --check` with a plan and timeouts (12 s default) exit 1 without writing. `partial` writes and exits 1.
- `--interp` returns the low byte of the scalar result (unit gives 0). `--leak-check` reports leaks with 97. It provides console I/O, environment, cwd and a synthetic argv[0]. Use native runs for files, sockets and args.

With `--spec-lock`, `--allow-safe-effects` permits only `mem` and `io` additions in `verify` and `fix`.
Use `--lock-tests` with `verify --spec-lock`, `ws verify --spec-lock`, `parallel-merge` or `ws parallel-merge` to protect baseline `fn test_*` bodies against edits or removal. Reached pure helpers with deterministic `ens ret == ...` remain refactorable. Float results require `ens same_value(ret, ...)` to count as deterministic. All other reached functions, including `pub fn` helpers, `impl` methods and `drop` bodies, are locked. `--spec-lock` requires equivalent struct `inv` predicates.
`--lock-asserts` rejects fewer, deleted or weakened baseline assertions in locked functions. Both report `E_SPEC_WEAKENED`.
Empty `.word` files emit `W_EMPTY_INPUT`. `--deny-warnings` rejects it along with `W_STACK_BOUND` and `W_EXTERN_ENS_UNKNOWN`.
Preserve contract imports and guards on direct and transitive `rt.trap()` calls. You can revise loop invariants.
`wordc parallel-check base.word a.word b.word` checks conflicts and contracts without writing. Replace `parallel-check` with `parallel-merge` and append `-o out.word` to verify before writing. Both accept `--std=DIR` or `WORD_STD`.
- `ws audit` checks capabilities, PAL and the trust surface (`proofs_checked: false`). Use `ws verify --spec-lock` or `ws audit --verify` as the proof gate.
- `wordc ws verify <dir> --spec-lock=<base_dir>` protects baseline contracts. Use `--allow-safe-effects` for `mem` and `io` additions only or `--allow-contract-weakening` to permit weakening.
- `wordc ws parallel-merge base/ a/ b/ -o out/` rejects weakening by default with `E_SPEC_WEAKENED` before writing. Only `--allow-contract-weakening` overrides this check. The merge preserves non-source assets such as native libraries and rejects conflicting edits to the same asset.
  Use `--format=agent` to inspect `contract_weakenings` and `contract_strengthenings`, `--target=<t>` to override the host target and `--std=DIR` to select the std workspace.
- `wordc test` discovers top-level, non-generic `fn test_*()` functions. Return unit or `i64` zero to pass. With warm proofs and unchanged inputs, it reuses the executable and reruns every selected case. `--no-cache` bypasses proof and binary caches. `--no-user-cache` keeps only seeded stdlib proofs.

### `Word.toml` checks under `ws verify --spec-lock` and `ws parallel-merge`

- Root `[workspace]` lists member paths in `members` and trusted crate names in `trusted_seals`. The lock rejects member removals and new trusted crates.
- Crate `[package]` sets `name`, `kind` (`"bin"` or `"lib"`), entry path `entry`, direct dependencies `deps` and supported `targets`. The lock compares exports across an `entry` rename. It permits preserved or stronger contracts and rejects missing or weakened exports, kind changes and target removals.
- In `[package]`, `sealed_effects` must be a subset of `allowed_effects`. Only crates listed in the root `trusted_seals` can seal effects. The lock rejects widening or removing `allowed_effects` and adding sealed effects.
- Native FFI `[link]` lists library names in `libs` and package-relative directories in `search`. Any change to either list requires `--allow-contract-weakening`.

## 2. Core syntax and types

- `fn id(x: i64) -> i64 { ret x; }` returns a scalar. Omit the result for unit. Bare `{ ... }` blocks outside control flow are invalid.
- `pub fn` signatures cannot refer to private structs or enums (`E_PRIVATE_IN_PUBLIC`).
- `let n = 0;` infers the type. `let n: i64 = 0;` fixes it. Reassign with `n = 1;`. `consume` is reserved and cannot name a variable or function.
- Scalars include `i64`, `u64`, `bool` and `f64`. For `x as u8`, prove `0 <= x <= 255` or expect `E_CAST_RANGE`. Integer narrowing never truncates. Float intervals use exact IEEE-754 bounds at the operand precision. Float-to-int casts require finite, in-range values and propagate `[lo.trunc(), hi.trunc()]` for guarded inputs in `[lo, hi]`.
- `slice.from_array(arr, off, len)` takes (offset, length). `slice.sub(s, lo, hi)` takes half-open indices `[lo, hi)` with `0 <= lo <= hi <= s.len`.
- `"abc"` supplies a `Slice<u8>`. Fixed arrays use `[T; N]`, e.g. `let xs: [i64; 3] = [0; 3];`.
- Struct fields take no `pub` keyword. Construct named fields with `Ticket { id: 9 }`. Read `t.id`. Use bare field names in invariants, e.g. `struct Span { lo: i64, hi: i64 } inv lo <= hi`. Nonlinear struct invariants can use `inv data.len == rows * cols`. Nonlinear loop invariants remain available after normal `for` exit. Enum constructors use `Reading::Value(7)`.
- `match` tries arms in order. Cover guard failure with `_`. An in-scope local matches by value equality. Use `.Ok(56)` for a literal payload and `.Err(.BadChar(i))` to bind a nested payload in `match`.
- Use `if let .Some(x) = opt { ... }` for one pattern and `let (a, b) = (1, 2);` to unpack a tuple. Tuples and multi-payload enum variants check each element against its declared type in order.
- Type local closure parameters explicitly, e.g. `let f = |x: i64| x +% 1;`. Closure parameter ranges require literal bounds like `|x: i64{0..=100}|`. Runtime bounds like `0..n` are invalid here.
  `F: Fn(i64{0..=100}) -> i64{0..=1005}` bounds callback inputs and results. Put `eff` on the bound or function.
- `for i in 0..n` excludes n. `for x in vec` borrows elements and `for (k, v) in map` borrows pairs.
- Bitwise `&` binds more loosely than `==`. Write `(x & m) == 0`. Wrapping operators are `+%`, `-%`, `*%`. Their assignment forms are `+%=`, `-%=`, `*%=`.
- With `use std_core::*;`, `let x = r?;` unwraps `Ok` or returns `Err` with a compatible error type. For `Option`, it unwraps `Some` or returns `None`. Propagation stops at the nearest function or closure.
- With `use std_collections::*;` and `eff { mem }`, `f"rows={rows}"` builds a String. Double braces `{{` and `}}` emit literal braces. Core examples below need no std imports.

### Interfaces and standard library

- Define a method with `impl Span { fn start(view self) -> i64 { ret self.lo; } }`. Call it with `span.start()`.
- Declare `iface Count { fn count(view self) -> i64; }`. Supply the method in `impl Count for Batch { ... }`.
  Call it through a bound like `fn size<T: Count>(view item: T) -> i64 { ret item.count(); }`.
  Implementations must accept the interface's inputs and preserve its guarantees.
- In a member's `Word.toml`, set `deps = ["std-core", "std-collections"]` under `[package]`.
  Import `use std_core::*;` and `use std_collections::*;`. With `eff { mem }` create a `Vec<T>` with
  `vec_new::<T>()`, a `HashMap<K, V>` with `map_new::<K, V>()` (`K: Hash + Eq`), or a String with `string_new()`. Both `xs.clone()` and map reads by value support Copy types (including user structs), `String` and vectors of these types. For `HashMap<String, Vec<i64>>`, `get_str` returns an independent vector on a hit.
  `String::as_slice()` borrows a `Slice<u8>`. In `eff { mem, io }`, `io.print(x)`, `io.println(x)` and `f"{x}"` accept scalars, `String` and `Slice<u8>` inside up to four nested `Option` or `Result` layers. They preserve every tag, e.g. `Some(Some(42))` or `Err(None)`.
- `Vec::sort_by` requires `F: Fn(view T, view T) -> Ordering eff { mem }`. An `i64` comparator is invalid.
  Block comparator: `xs.sort_by(|a, b| { if a < b { ret Ordering::Less; } if a == b { ret Ordering::Equal; } ret Ordering::Greater; });`
- With `use std_fs::*;`, `read_to_string(path)` gives `Result<String, i64>` (`fs, mem`).
  Use `write_all(path, s.as_slice())` to write text and handle its `Result<i64, i64>` (`fs` plus `mem` for the slice).
  Paths are `Slice<u8>`. With `use std_os::*;`, `args()` returns `Vec<String>` and needs `os, mem`.

## 3. Ownership and borrowing

| Closure capture | Behavior |
| --- | --- |
| Read-only scalars and fixed arrays | Snapshot by value at closure creation. |
| Writes to outer scalars and fixed arrays without `move` | The `FnMut` closure mutates the outer variable through an `inout` reference. |
| `view` references | Stay read-only. Known `.len` bounds on immutable `view Vec` captures propagate into closures. |
| `move` | Copies scalars and fixed arrays so writes leave outer values unchanged. Transfers owned `Vec`, `String` and `Box` values into the closure. |

- `own t: Ticket` takes ownership. Passing a non-Copy value consumes it. Scalars copy.
- `view xs: [i64; 4]` shares read access. `inout n: i64` grants exclusive read/write access.
  Pass the place directly as in `drain(left)`. Local borrows use `let view a = xs;` or `let inout b = xs;`.
- Keep the owner alive. Never return a view into a local or mutate an owner while a shared view is live.
- With std collections and `mem`, use `let ys = vec_new::<String>();` and `ys.push(f"ok");`.
  Read Copy elements by index. Borrow move-only elements with `let label = ys.at(0);`.
  Finish using the borrow before `ys.set(0, f"new");`. Prove each index in bounds.
- Define `drop T(self)` for automatic cleanup. Include cleanup effects in the enclosing function.
- With `use std_alloc::*;` and `mem`, borrow a box via `let view x = box_at(b);` before consuming it with `box_into(b)`.

## 4. Contracts and termination

- Place clauses after the result and before the body. Integer arithmetic in `req`, `ens` and `inv` uses unbounded mathematical integers. Each `req` must hold at every call.
  Each `ens` must hold on every return. In it, `ret` denotes the result and `old(n)` the entry value.
- `i64{0..n}` requires 0 ≤ value < n. Use `0..=n` to include n. Parameter bounds use entry values.
- `forall j in 0..n => xs[j] >= 0` covers the prefix. Establish `n` within the array length first.
- Range `for` loops infer index bounds. Simple counting `while` loops can infer bounds and progress.
  `inv` is a reserved keyword. Put it after the range or condition. Prove the invariant initially and after each iteration.
  Pick a nonnegative `dec` that strictly decreases on each back edge or recursive call.
- Write implication as `a ==> b` (right-associative, lower precedence than `||`, equivalent to `!a || b`).
- Contracts unfold pure single-return helpers, including `ghost fn` with `ret if` or `ret match`. Recursive `ghost fn` calls are never unfolded in contracts. For loops or multiple statements, supply `ens`.
- `ens match ret` supports scalars, tuples, direct structs (`ens match ret { Pair { a, b } => a <= b }`) and nested payloads (`ens match ret { .Ok(Pair { a, b }) => a <= b, .Err(.Worse(p, q)) => p < q, _ => true }`). With a known concrete layout, `mem.size_of::<T>()` is a pure constant in contracts, e.g. `ens ret == mem.size_of::<i64>()`. An unresolved type parameter has no known layout.
- A nonlinear `extern "C"` postcondition (`ens`) triggers `W_EXTERN_ENS_UNKNOWN` if realizability is undecided.
- `ghost let before: Seq<i64> = seq_view(xs);` snapshots contents for proofs only.
  `seq_get(before, i)` requires a valid index. Use `same_value(a, b)` for identical stored values,
  including floating-point NaNs. `assert(...);` introduces a proof obligation.

## 5. Effects and honest trust boundaries

Omit `eff` for pure functions. Declare only the checked effects you need, including callees and drops.
`eff { mem, io, fs, net, os, sync, thread }` covers allocation, console, files, networking,
OS services, synchronization and threads. These permissions alone add no trust assumptions. Without `raw_mem`, free or transfer each `mem.alloc` on every path to avoid `E_MEMORY_LEAK`.

Review `raw_mem` (raw memory), `ffi` (foreign code) and `diverge` (termination exemption).
Also inspect `rt.trap` (explicit abort) and `trusted_model` (assumed model facts).

- `W_STACK_BOUND` flags static stack use over 64 KiB or recursion with an uncertain stack bound (`stack_bound`). The portable 7 MiB limit (`E_STACK_FRAME_LIMIT`) covers static call chains and estimated direct or mutual recursion. A constant upper bound K on `dec` from `req` or a parameter range counts K + 1 steps.
  `wordc run --interp --call-depth=N <file>` sets the recursion limit (default 512). `--steps=N` caps steps.
- `user_trust_assumptions` includes `rt.trap` even in uncalled user functions.
- `std_trust_assumptions` lists library markers. For binaries it includes only reachable std `rt.trap` calls.
- `trust_assumptions` combines assumptions. A safe collection call can rely on std raw memory.
- `ffi_calls` records foreign call sites with caller, callee, symbol, file, line and column (`col`).
  Unused declarations produce no call site. Check each symbol against the linked implementation.

## 6. Reading `--format=agent` diagnostics

Locate `diagnostics[]` by `file`, `line`, `col` and `fn`. Read `code`, `message`, then `classification`.

- `"counterexample"` indicates a real violation. Replay the witness in `counterexample` (e.g. `{"a":0,"b":0}`
  for unchecked division). If the witness is null, inspect `violated` and the failing path.
- `"solver_incomplete"` means proof is missing. Compare `known` with `missing`, add an inductive
  `inv`, state a justified `req` if the interface permits it, or split out a contracted helper.
- `"semantic"` covers syntax, type, ownership and effect errors. Fix the earliest cause first.
- `"budget_exceeded"` means verification exhausted its budget. Reduce the proof scope.
- Inspect `warnings[]` even on success. For `W_SOLVER_UNAVAILABLE`, set `WORD_Z3` to the Z3
  executable and retry with `--solver=z3`. Default verification uses the built-in solver.
- Read `fix_hint` and `edits[].applicability`. `fix` tries `certain` edits first, then can infer
  missing recursive `dec` or accumulator `inv` clauses when no certain edit exists. Review
  `suggested` manually. Match `source_sha256` and apply a whole group at UTF-8 offsets `[start_byte, end_byte)`.

## 7. Contracted C FFI and native linking

An `extern "C"` parameter of type `Slice<T>` passes two arguments `(ptr, usize)`. Length counts elements.

```word-example
extern "C" fn next(n: i64) -> i64
    req 0 <= n && n < 100
    ens ret == n + 1
    eff { ffi };
fn main() -> i64 eff { ffi } {
    ret next(41) - 42;
}
```

Prove `req` at each call. WORD assumes `ens` for the foreign result. Audit that promise and the ABI against the C implementation using `ffi_calls`. The interpreter cannot validate the linked C body.
On a supported native host, use `wordc build app.word --linker=system --link-lib=steps --link-search=lib`.
In the package manifest, use `[link]` with `libs = ["steps"]` and `search = ["lib"]` on separate lines.

## 8. Working verified examples

Save each block separately. Success returns 0.

**Bounded prefix sum**

```word
fn sum(view xs: [i64; 4], n: i64{0..=4}) -> i64
    req forall j in 0..n => 0 <= xs[j] && xs[j] <= 10
    ens 0 <= ret && ret <= 40
{
    let total = 0;
    for i in 0..n inv 0 <= total && total <= i * 10 { total += xs[i]; }
    ret total;
}
fn main() -> i64 {
    let xs = [2, 3, 5, 7];
    if sum(xs, 3) != 10 { ret 1; }
    ret 0;
}
```

**Countdown with entry-state postcondition**

```word
fn drain(inout n: i64) -> i64 req n >= 0 ens n == 0 && ret == old(n) {
    let start = n;
    while n > 0 inv n >= 0 dec n { n -= 1; }
    ret start;
}
fn main() -> i64 {
    let left = 4;
    let done = drain(left);
    if done != 4 || left != 0 { ret 1; }
    ret 0;
}
```

**Guarded payload and local equality pattern**

```word
enum Reading { Value(i64), Missing }
fn positive(r: Reading) -> i64 {
    ret match r { .Value(x) if x > 0 => x, _ => 0 };
}
fn main() -> i64 {
    let expected = 7;
    let n = positive(Reading::Value(7));
    if positive(Reading::Value(-1)) != 0 { ret 2; }
    ret match n { expected => 0, _ => 1 };
}
```

**Pure closure and console output**

```word
fn apply<F: Fn(i64{0..=100}) -> i64{0..=1005}>(f: F, x: i64{0..=100}) -> i64 {
    ret f(x);
}
fn main() -> i64 eff { io } {
    let n = apply(|x| x + 1, 41);
    io.println(n);
    if n != 42 { ret 1; }
    ret 0;
}
```

**Automatic cleanup after ownership transfer**

```word
struct Ticket { id: i64 }
drop Ticket(self) eff { io } { io.println(self.id); }
fn close(own t: Ticket) eff { io } {}
fn main() -> i64 eff { io } { close(Ticket { id: 9 }); ret 0; }
```

## 9. Top six pitfalls

1. Return values with `ret`. An expression statement alone does not return a function result.
2. For Vec, call `ys.len()` at runtime and use `ys.len` in contracts. `Vec::swap(i, j)` accepts any `0 <= i, j < len`. It exchanges the elements even when `i > j` and does nothing when `i == j`.
3. Construct with `vec_new::<T>()`. Avoid Rust's `Vec::new()`.
4. Prove ordinary integer arithmetic cannot overflow. Like other narrow integers (`i8` through `u32`), `u8` checks `+`, `-`, `*` against its range (`0..=255`). Use `+%`, `-%`, `*%` to wrap modulo 256. On narrow types such as `u8`, `u16` and `u32`, `<<` discards high bits beyond the operand width.
5. For `u64` division `a / b`, establish `req b > 0` or guard the operation.
6. Under `--spec-lock`, preserve baseline guarantees. Never remove `ens` or add caller obligations to hide a failure. Restore the contract and repair the implementation or proof.
