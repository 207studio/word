# WORD standard library and syntax

See [docs/STD_API.md](STD_API.md) for the generated catalog of all 428 public functions across 11 std crates.
Pass `--std=std/word-std` from the repository root or set `WORD_STD` to the std workspace. Both `parallel-check` and `parallel-merge` accept these options. `W_TARGET_SEED_MISS` means `--target` differs from the seeded stdlib target. A stale stdlib seed adds `W_STD_SEED_MISMATCH` to agent JSON `"warnings"`. Both seed warnings remain advisory under `--deny-warnings`. See [AGENT_SPEC.md](AGENT_SPEC.md) for commands.
- `ws audit` checks capabilities, PAL and the trust surface (`proofs_checked: false`). Use `ws verify --spec-lock` or `ws audit --verify` as the proof gate.
- `wordc ws verify <dir> --spec-lock=<base_dir>` protects contracts and requires equivalent struct `inv` predicates. Add `--lock-tests` here or to `parallel-merge` or `ws parallel-merge` to protect baseline `fn test_*` bodies and all transitively reached helpers, `impl` methods and `drop` bodies. Use `--allow-safe-effects` for `mem` and `io` additions only or `--allow-contract-weakening` to permit weakening.
- `wordc ws parallel-merge base/ a/ b/ -o out/` rejects weakening by default with `E_SPEC_WEAKENED` before writing. Only `--allow-contract-weakening` overrides this check. The merge preserves non-source assets such as native libraries and rejects conflicting edits to the same asset.
  Use `--format=agent` to inspect `contract_weakenings` and `contract_strengthenings`, `--target=<t>` to override the host target and `--std=DIR` to select the std workspace.

## `Word.toml` checks under `ws verify --spec-lock` and `ws parallel-merge`

- Root `[workspace]` lists member paths in `members` and trusted crate names in `trusted_seals`. The lock rejects member removals and new trusted crates.
- Crate `[package]` sets `name`, `kind` (`"bin"` or `"lib"`), entry path `entry`, direct dependencies `deps` and supported `targets`. The lock compares exports across an `entry` rename. It permits preserved or stronger contracts and rejects missing or weakened exports, kind changes and target removals.
- In `[package]`, `sealed_effects` must be a subset of `allowed_effects`. Only crates listed in the root `trusted_seals` can seal effects. The lock rejects widening or removing `allowed_effects` and adding sealed effects.
- Native FFI `[link]` lists library names in `libs` and package-relative directories in `search`. Any change to either list requires `--allow-contract-weakening`.

`wordc fix` recognizes inline variables in `println!("total={total}")`. With `use std_collections::*;`, it can rewrite `String::new()` to `string_new()` and `Vec::new()` to `vec_new()` when an annotation or the first `push` determines the element type.

Use hyphens in package names and underscores in imports. For example, put these lines in the member manifest.

```toml
[package]
name = "app"
kind = "bin"
entry = "main.word"
deps = ["std-core", "std-collections"]
```

In `main.word`, write `use std_core::*;` and `use std_collections::*;`. Add other direct dependencies such as `"std-alloc"` to `deps`.

`wordc ws build` produces a runnable host binary for `kind = "bin"` on macOS ARM64 and Linux x64, even without `[link]`. Use `--linker=none` for a macOS object. Both `ws build` and `ws run` use libraries from `[link]` by default.

## Imports and signatures
Nonlinear struct invariants can use `inv data.len == rows * cols`. Nonlinear loop invariants remain available after normal `for` exit. Without `raw_mem`, leaking a `mem.alloc` on any return path triggers `E_MEMORY_LEAK`.
Use the imports you need. Signatures below omit contracts and visibility. Declare the listed effects in the caller. Pass arguments directly. `view` borrows, `inout` mutates exclusively and `own` consumes. Scalar-only structs are implicitly Copy. Structs with `String`, `Vec` or a `drop` implementation move on `own`.

`slice.from_array(arr, off, len)` takes (offset, length). `slice.sub(s, lo, hi)` takes half-open indices `[lo, hi)` with `0 <= lo <= hi <= s.len`. The pure `slice.from_array` returns a `Slice<T>` over `[T; N]`. Require `off >= 0`, `len >= 0` and `off + len <= N`.
An `extern "C"` slice parameter uses the two-argument ABI `(ptr, usize)`. For `view bytes: Slice<u8>`, the C parameters are `const uint8_t *ptr, size_t len`. Pass the element count.

### `use std_alloc::*;`

With `eff { mem }`, `let b: Box<i64> = box_new(7);` puts one value on the heap. Write `let view x = box_at(b);` to borrow the value. Use `box_at_mut(b)` for exclusive access. After the borrow ends, `box_into(b)` consumes the box and returns its value.

### `use std_core::*;`

- `Option<T>` has `Option::Some(x)` and `Option::None`. `Result<T, E>` has `Result::Ok(x)` and `Result::Err(e)`. Tuples and multi-payload enum variants require the declared type at each position.
- `fn checked_add_i64(a: i64, b: i64) -> Option<i64>` and `fn min_i64(a: i64, b: i64) -> i64` are pure. `min` and `max` are builtins. For `clamp_i64(x, lo, hi)`, import `use std_core::*;` and prove `lo <= hi`.
- `fn parse_i64(view s: Slice<u8>) -> Option<i64>` is pure. For a `String`, call `parse_i64(s.as_slice())` with `eff { mem }`.
- Use `let x = r?;` to propagate an error or missing value from a compatible function. Use `if let .Some(x) = opt { ... }` to handle just the successful pattern. An `else` block is optional.
- Use `.Ok(56)` for a literal payload and `.Err(.BadChar(i))` to bind a nested payload in `match`.
- Group two values with `let pair = (1, 2);` and unpack them with `let (a, b) = pair;`.
- A comparator returns `Ordering::Less`, `Ordering::Equal` or `Ordering::Greater`. Returning `i64` fails.

### `use std_collections::*;`

| Owner | Signature | Effects |
| --- | --- | --- |
| Free | `fn vec_new<T>() -> Vec<T>` | mem |
| Free | `fn map_new<K: Hash + Eq, V>() -> HashMap<K, V>` | mem |
| Free | `fn string_new() -> String` | mem |
| Vec | `fn clone(view self) -> Vec<T>` | mem |
| Vec | `fn len(view self) -> i64` | pure |
| Vec | `fn push(inout self, own x: T)` | mem |
| Vec | `fn get(view self, i: i64{0..self.len}) -> T` | mem |
| Vec | `fn at(view self, i: i64{0..self.len}) -> view T` | mem |
| Vec | `fn swap(inout self, i: i64, j: i64)` | mem |
| Vec | `fn fold<A, F: Fn(own A, view T) -> A eff { mem }>(view self, own seed: A, f: F) -> A` | mem |
| Vec | `fn sort_by<F: Fn(view T, view T) -> Ordering eff { mem }>(inout self, compare: F)` | mem |
| HashMap | `fn insert(inout self, own k: K, own val: V) -> Option<V>` | mem |
| HashMap | `fn get(view self, view k: K) -> Option<V>` | mem |
| `HashMap<String, i64>` | `fn add_str(inout self, view key: Slice<u8>, delta: i64)` | mem |
| String | `fn push_str(inout self, view data: Slice<u8>)` | mem |
| String | `fn as_slice(view self) -> Slice<u8>` | mem |
| String | `fn split(view self, view delimiter: Slice<u8>) -> Result<Vec<String>, i64>` | mem |
| String | `fn trim(view self) -> Result<String, i64>` | mem |

Block comparator: `xs.sort_by(|a, b| { if a < b { ret Ordering::Less; } if a == b { ret Ordering::Equal; } ret Ordering::Greater; });`
Use `xs.len()` in code and `xs.len` in contracts. A `for x in vec { ... }` loop borrows the vector until the loop ends.
`xs.clone()` and map reads by value support Copy types (including user structs), `String` and vectors of these types. For `groups: HashMap<String, Vec<i64>>`, `let group: Option<Vec<i64>> = groups.get_str("blue");` returns an independent vector on a hit.
For `String::as_slice()`, keep the owner alive while using the slice.
Compare two `Slice<u8>` values with `std_core::bytes_eq(a, b)`. For a `String`, use `s.eq_bytes("dep")` or `s.eq_bytes(other.as_slice())` with `eff { mem }`.
With `eff { io }`, `io.print("name> ")` writes without a newline and `let n: i64 = io.read(buf);` reads stdin into a writable `Slice<u8>`. Use the returned byte count, which can be shorter than the buffer. Zero indicates EOF for a nonempty buffer.

In `eff { mem, io }`, `io.print(x)`, `io.println(x)` and `f"{x}"` accept scalars, `String` and `Slice<u8>`, including up to four nested `Option` or `Result` layers. For example, `io.println(Option::Some(Option::Some(42)))` prints `Some(Some(42))`.

### Common calls by module

Import each module with `use module_name::*;`. These fragments assume compatible return types for `?`.

| Module | Example | Effects |
| --- | --- | --- |
| std_json | `let limits = default_limits(); let doc = parse("42", limits)?; let n = i64_value(doc, root(doc));` | mem |
| std_net | `let socket = stream_connect(ipv4(127, 0, 0, 1), 8080)?; let sent = stream_write_all(socket, "hi")?;` | net, mem |
| std_fs | `let s = read_to_string("in.txt")?; let written = write_all("out.txt", s.as_slice())?;` | fs, mem |
| std_os | `let argv = args(); let home = env("HOME"); let dir = cwd()?;` Use `exit(code)` to terminate. | os, mem |
| std_path | `let base = normalize("src", Flavor::Posix)?; let path = join(base, "lib.word")?;` | mem |
| std_sync | `let counter = atomic_new(0); let n = atomic_load(counter);` | mem, sync |
| std_scoped | Given an owned `Thread@Running` handle, `let (sender, slot) = completion::<i64>(); sender.send(42); let worker = slot.bind(handle); let result = worker.join();` | mem, sync, thread, diverge |

For `Vec::map`, `Vec::retain` and `Vec::pop` with `mem`, use `let ys: Vec<i64> = xs.map(|x| x +% 1); ys.retain(|x| x > 0); let last = ys.pop();` (`Option<i64>`).
Create a `std_core::Rng` with `let rng = rng_new(1);`. Advance it with `let bits = rng.next_u64();` (`Rng::next_u64`).

Use native `wordc run app.word -- arg1 arg2` for files, sockets or linked C calls. It forwards every argument after `--`, including flags.
`wordc run --interp app.word` supports console streams, environment and cwd, with only a synthetic argv[0].

### Collection & PRNG helpers (v3.9.0)

- `Rng::next_bounded` requires a positive bound. Try `let roll = rng.next_bounded(6); let heads = rng.next_bool();` (`Rng::next_bool`).
- `Vec::swap(i, j)` accepts any `0 <= i, j < len`. It exchanges the elements even when `i > j` and does nothing when `i == j`.
- For `Vec` membership (`contains*`), call `xs.contains(needle)` (when `T: Eq`), `xs.contains_i64(7)`, `ids.contains_u64(9)`, or `bytes.contains_u8(65)`.
- `String::starts_with` and `String::ends_with` take byte slices, e.g. `s.starts_with("a") && s.ends_with("z")`.
- `String::cmp` returns `Ordering` in `s.cmp(other)`. `String::index_of_byte` returns `Option<i64>` in `s.index_of_byte(65)`.
- `HashMap::contains_key` aliases `contains`, e.g. `m.contains_key(k)`. `HashMap::contains_key_i64`, `HashMap::contains_key_u64` and `HashMap::contains_key_str` follow `contains_i64`, `contains_u64` and `contains_str`, e.g. `names.contains_key_str("key")`.

## Language and verification tips
- `as` checks the target range. For `x as u8`, prove `0 <= x <= 255` or expect `E_CAST_RANGE`. Integer narrowing never truncates. Float intervals use exact IEEE-754 bounds for `f32` and `f64`. Float-to-int casts require finite, in-range values and propagate `[lo.trunc(), hi.trunc()]` for guarded inputs in `[lo, hi]`.
- `ens match ret` supports scalars, tuples, direct structs (`ens match ret { Pair { a, b } => a <= b }`) and nested payloads (`ens match ret { .Ok(Pair { a, b }) => a <= b, .Err(.Worse(p, q)) => p < q, _ => true }`). With a known concrete layout, `mem.size_of::<T>()` is a pure constant in contracts, e.g. `ens ret == mem.size_of::<i64>()`. An unresolved type parameter has no known layout.
- Declare both operands explicitly, e.g. `let x: u8 = 255; let y: u8 = 1;`. As with `i8` through `u32`, `+`, `-` and `*` check that the result fits in `0..=255`. Use `+%`, `-%` and `*%` to wrap modulo 256, e.g. `x +% y` yields `0`.
- Read-only captures of scalars and fixed arrays snapshot their values at closure creation. Without `move`, a `FnMut` closure that writes to either mutates the outer variable through an `inout` reference. Closures inherit known `.len` bounds for immutable `view Vec` captures.
- `move` copies scalars and fixed arrays so writes leave outer values unchanged. It transfers owned `Vec`, `String` and `Box` values into the closure.
- Put the effect budget on the enclosing function and callable bound. Omit `eff` from the closure header.
- Give local closures explicit parameter types, e.g. `let f = |x: i64| x +% 1;`. Closure parameter ranges require literal bounds like `|x: i64{0..=100}|`. Runtime bounds like `0..n` are invalid here.
  With `F: Fn(i64{0..=100}) -> i64{0..=1005}`, callers prove the input is in 0–100. The callback must return a value in 0–1005 for every such input. An inline `|x| x * 10 + 5` fits this bound.
- Range `for` loops infer index bounds. Simple `while` counters can infer bounds and progress. Add an explicit `inv` for missing facts such as a relation between the accumulator and the processed prefix.
- `consume` and `inv` are reserved keywords. Use other names for variables and functions.

## Standalone examples without std

Save each block separately. Use `wordc verify demo.word` and `wordc run --interp demo.word`.

**Borrow two elements starting at index 1**

```word
fn main() -> i64 {
    let xs: [i64; 3] = [7, 11, 13];
    let tail = slice.from_array(xs, 1, 2);
    if tail[0] != 11 || tail[1] != 13 { ret 1; }
    ret 0;
}
```

**Interface, implementation and generic bound**

```word
iface Count { fn count(view self) -> i64; }
struct Batch { size: i64 }
impl Count for Batch { fn count(view self) -> i64 { ret self.size; } }
fn size<T: Count>(view item: T) -> i64 { ret item.count(); }
fn main() -> i64 {
    let b = Batch { size: 3 };
    if size(b) != 3 { ret 1; }
    ret 0;
}
```

**Ghost predicate and test discovery**

Contracts unfold pure single-return helpers, including non-recursive `ghost fn` with `ret if` or `ret match`. Run `wordc test --no-cache demo.word` for top-level, non-generic `fn test_*()` cases without cached proofs or binaries. `--no-user-cache` keeps only seeded stdlib proofs. Static stack use over 64 KiB triggers `W_STACK_BOUND`. Static calls and bounded direct or mutual recursion exceeding 7 MiB fail with `E_STACK_FRAME_LIMIT`. Empty `.word` files emit `W_EMPTY_INPUT`, rejected by `--deny-warnings`.
A normal unit return or `i64` zero passes. Implication `a ==> b` works in contracts (desugared to `!a || b`).

```word
ghost fn valid(x: i64) -> bool { ret x >= 0 && x < 100; }
fn next(x: i64) -> i64 req valid(x) ens ret == x + 1 { ret x + 1; }
fn test_next() -> i64 {
    if next(41) != 42 { ret 1; }
    ret 0;
}
fn main() -> i64 { ret test_next(); }
```

**Invariant and decreasing measure**

```word
fn count(n: i64) -> i64 req 0 <= n && n <= 20 ens ret == n {
    let i = 0;
    while i < n inv 0 <= i && i <= n dec n - i { i += 1; }
    ret i;
}
fn main() -> i64 { ret if count(7) == 7 { 0 } else { 1 }; }
```
