# WORD standard library and syntax

Pass `--std=std/word-std` from the repository root or set `WORD_STD` to the std workspace.
Both parallel commands accept the same std options. `wordc parallel-check base.word a.word b.word` checks for
conflicts and contract weakening without writing. `wordc parallel-merge base.word a.word b.word -o out.word`
verifies the combined program before writing `out.word`.
For workspace members, list direct dependencies under `[package]` in the member's `Word.toml`.
Use hyphens in package names and underscores in WORD imports.

```toml
[package]
name = "app"
kind = "bin"
entry = "main.word"
deps = ["std-core", "std-collections"]
```

In `main.word`, write `use std_core::*;` and `use std_collections::*;`.
Add any other packages used directly, such as `"std-alloc"`, to the same `deps` array.

`wordc ws build` produces a runnable host binary for `kind = "bin"` on macOS ARM64 and Linux x64, even without `[link]`.
Use `--linker=none` for a macOS object. Both `ws build` and `ws run` use libraries from `[link]` by default.
See [AGENT_SPEC.md](AGENT_SPEC.md) for diagnostics, trust and the repair loop.

## Imports and signatures

Use the imports you need. Signatures below omit contracts and visibility. Declare the listed effects
in the caller. Pass arguments directly. `view` borrows, `inout` mutates exclusively and `own` consumes.
Scalar-only structs are implicitly Copy. Structs with `String`, `Vec` or a `drop` implementation move on `own`.

The pure built-in `slice.from_array(arr, off, len)` returns a `Slice<T>` over an `[T; N]` array.
Use nonnegative offsets and lengths with `off + len <= N`. The third argument counts elements.
An `extern "C"` slice parameter uses the two-argument ABI `(ptr, usize)`.
For `view bytes: Slice<u8>`, the C parameters are `const uint8_t *ptr, size_t len`. Pass the element count.

### `use std_alloc::*;`

With `eff { mem }`, `let b: Box<i64> = box_new(7);` puts one value on the heap.
Write `let view x = box_at(b);` to borrow the value. Use `box_at_mut(b)` for exclusive access.
After the borrow ends, `box_into(b)` consumes the box and returns its value.

### `use std_core::*;`

- `Option<T>` has `Option::Some(x)` and `Option::None`. `Result<T, E>` has `Result::Ok(x)` and `Result::Err(e)`.
- `fn checked_add_i64(a: i64, b: i64) -> Option<i64>` and `fn min_i64(a: i64, b: i64) -> i64` are pure.
- `fn parse_i64(view s: Slice<u8>) -> Option<i64>` is pure. For a `String`, call `parse_i64(s.as_slice())` with `eff { mem }`.
- Use `let x = r?;` to propagate an error or missing value from a compatible function.
- Use `if let .Some(x) = opt { ... }` to handle just the successful pattern. An `else` block is optional.
- Group two values with `let pair = (1, 2);` and unpack them with `let (a, b) = pair;`.
- A comparator returns `Ordering::Less`, `Ordering::Equal` or `Ordering::Greater`. Returning `i64` fails.

### `use std_collections::*;`

Call `vec_new::<T>()`, `map_new::<K, V>()` or `string_new()` with `eff { mem }`.
Call methods on values, e.g. `xs.push(42);`, `m.insert(7, 42);` or `s.push_str("ok");`.

| Owner | Signature | Effects |
| --- | --- | --- |
| Free | `fn vec_new<T>() -> Vec<T>` | mem |
| Free | `fn map_new<K: Hash + Eq, V>() -> HashMap<K, V>` | mem |
| Free | `fn string_new() -> String` | mem |
| Vec | `fn len(view self) -> i64` | pure |
| Vec | `fn push(inout self, own x: T)` | mem |
| Vec | `fn get(view self, i: i64{0..self.len}) -> T` | mem |
| Vec | `fn at(view self, i: i64{0..self.len}) -> view T` | mem |
| Vec | `fn fold<A, F: Fn(own A, view T) -> A eff { mem }>(view self, own seed: A, f: F) -> A` | mem |
| Vec | `fn sort_by<F: Fn(view T, view T) -> Ordering eff { mem }>(inout self, compare: F)` | mem |
| HashMap | `fn insert(inout self, own k: K, own val: V) -> Option<V>` | mem |
| HashMap | `fn get(view self, view k: K) -> Option<V>` | mem |
| `HashMap<String, i64>` | `fn add_str(inout self, view key: Slice<u8>, delta: i64)` | mem |
| String | `fn push_str(inout self, view data: Slice<u8>)` | mem |
| String | `fn as_slice(view self) -> Slice<u8>` | mem |
| String | `fn split(view self, view delimiter: Slice<u8>) -> Result<Vec<String>, i64>` | mem |
| String | `fn trim(view self) -> Result<String, i64>` | mem |

For `Vec::sort_by`, call `xs.sort_by(compare);`. Use `xs.len()` in code and `xs.len` in contracts.
Use `for x in vec { ... }` to visit each element. The loop borrows the vector. Mutate it after the loop.
For `String::as_slice()`, keep the owner alive while using the slice.
Compare two `Slice<u8>` values with `std_core::bytes_eq(a, b)`. For a `String`, use `s.eq_bytes("dep")` or `s.eq_bytes(other.as_slice())` with `eff { mem }`.

### `use std_fs::*;` and `use std_os::*;`

| Module | Signature | Effects |
| --- | --- | --- |
| std_fs | `fn read_to_string(view path: Slice<u8>) -> Result<String, i64>` | fs, mem |
| std_fs | `fn write_all(view path: Slice<u8>, view data: Slice<u8>) -> Result<i64, i64>` | fs |
| std_os | `fn args() -> Vec<String>` | os, mem |
| std_os | `fn env(view key: Slice<u8>) -> Option<String>` | os, mem |
| std_os | `fn cwd() -> Result<String, i64>` | os, mem |
| std_os | `fn exit(code: i64)` | os |

Write text with `write_all("out.txt", s.as_slice())`. The slice conversion needs `mem`. Handle both result variants.

Use native `wordc run app.word -- arg1 arg2` for real arguments, filesystem access, sockets or linked C calls.
Everything after `--` goes to the program, including strings beginning with a dash.
The pure interpreter (`wordc run --interp app.word`) supports console streams, environment and cwd.
It supplies only a synthetic argv[0] and rejects unsupported OS operations such as opening files or sockets.

## Language and verification tips

- Adding two `u8` values produces an `i64`. Check the range before storing the result in a byte.
- Use `move |x: i64| { ret x +% offset; }` to capture by value. Scalars copy and owned non-Copy values move.
  Put the effect budget on the enclosing function and callable bound. Omit `eff` from the closure header.
- Give local closures explicit parameter types, e.g. `let f = |x: i64| x +% 1;`.
  With `F: Fn(i64{0..=100}) -> i64{0..=1005}`, callers prove the input is in 0–100.
  The callback must return a value in 0–1005 for every such input. An inline `|x| x * 10 + 5` fits this bound.
- Range `for` loops infer index bounds. Simple `while` counters can infer bounds and progress.
  Add an explicit `inv` for missing facts such as a relation between the accumulator and the processed prefix.
  `inv` is a reserved keyword. Use another name for variables and functions.
- With `--spec-lock`, `--allow-safe-effects` permits adding only `mem` and `io`.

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
iface Count {
    fn count(view self) -> i64;
}
struct Batch { size: i64 }
impl Count for Batch {
    fn count(view self) -> i64 { ret self.size; }
}
fn size<T: Count>(view item: T) -> i64 { ret item.count(); }
fn main() -> i64 {
    let b = Batch { size: 3 };
    if size(b) != 3 { ret 1; }
    ret 0;
}
```

**Ghost predicate and test discovery**

Use `ghost fn` or pure single-expression `fn` helpers in contracts. Run `wordc test demo.word` for top-level, non-generic `fn test_*()` cases.
A normal unit return or `i64` zero passes. Implication `a ==> b` works in contracts (desugared to `!a || b`).

```word
ghost fn valid(x: i64) -> bool { ret x >= 0 && x < 100; }
fn next(x: i64) -> i64 req valid(x) ens ret == x + 1 {
    ret x + 1;
}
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
fn main() -> i64 {
    if count(7) != 7 { ret 1; }
    ret 0;
}
```
