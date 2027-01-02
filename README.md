# WORD: Witness-Oriented Refined Deterministic Language (v3.22.0)

WORD is a systems programming language and compiler (`wordc`) built for AI coding agents and systems engineers. A built-in solver checks contracts and safety obligations at compile time. Anything left unproven is an explicit trusted boundary. The compiler is a Rust workspace of 27 crates with no external dependencies. It emits native code and WebAssembly itself, without LLVM or C transpilation.

See [docs/AGENT_SPEC.md](docs/AGENT_SPEC.md) for the token-minimal external-agent specification (`<= 250` lines), and [RELEASE_WORD_3_0.md](RELEASE_WORD_3_0.md) for the WORD 3.0 baseline proof ledger and paired WORD vs Blood 0.0.22 measurements.

`wordc --version` and `wordc -V` print `wordc 3.22.0 (WORD v3.22.0)`.

## Verification Scope

The verifier uses a built-in linear integer (QF_LIA) solver with checked `i128` arithmetic. It also handles selected nonlinear products, array reads after writes, bitwise identities and IEEE-754 comparisons. Unsupported obligations can fail verification or return unknown. Async functions and `dyn` dispatch remain unsupported.

Proven statically:

- array and slice bounds
- signed 64-bit overflow freedom
- shift ranges
- division by zero
- `req` / `ens` / `inv` / `dec` contracts expressible in linear arithmetic
- linear resource protocols
- effect and capability budgets
- `view` / `.rodata` immutability

Not proven, and therefore trusted:

- code under the `raw_mem` and `ffi` effects
- the correspondence between raw storage and a declared `trusted_model`
- termination of code declared `diverge`
- available stack space for recursive calls (`stack_bound`)
- runtime traps (`rt.trap`)
- generic templates that are never instantiated (`W_UNVERIFIED_GENERIC`)
- the behavior of the host OS and its system calls
- the Rust implementation of the compiler itself

Functional correctness is only as strong as the contracts you write. Properties that no contract states, and everything behind the trusted boundary, still need testing. The compiler itself is covered by over 1,000 unit and integration tests (`cargo test --workspace`) and a differential fuzzer.

A successful default `verify` prints `PROVEN OK` or lists the assumptions behind the proof. With `--format=agent`, the JSON field `trust_assumptions` can include `raw_mem`, `trusted_model`, `ffi`, `diverge`, `stack_bound`, `rt.trap` and `unverified_generic`. The optional proof settings can add `runtime_check` and `z3`. An empty array still assumes a correct compiler and host environment.

The diagnostic field `cause` distinguishes a replayed input witness (`real_counterexample`) from a value permitted by a callee's contract (`contract_counterexample`). The latter can expose a missing postcondition even when the current implementation always returns a safe value. An `unconfirmed_counterexample` could not be validated.

Witness replay checks the active path, type ranges and invariants. For an `insufficient_invariant` diagnostic, a displayed model satisfies the assumptions at the loop header or exit. Its reachability from the function entry is unconfirmed. If a parameter changes before the loop, the model shows its entry value as `old(i)` and its loop value as `i`. The verifier withholds a candidate that fails replay.

### Optional proof settings

By default, WORD requires static proof and uses only the built-in solver. The following options apply to `verify`, `build`, `run`, `ir` and the workspace commands `ws verify`, `ws build` and `ws run`. Each mode writes its own proof records. A request with either or both options first looks for a complete strict proof. Reusing it adds no Z3 or runtime-check assumptions. Otherwise the compiler consults only the requested mode. Strict verification reads only strict records. Z3 records are specific to the installed solver version. A cached Z3 proof retains its trust assumption and adds no new solver queries.

- `--solver=z3` tries the installed `z3` on `PATH` when the built-in solver returns unknown or exact replay cannot confirm a candidate counterexample. Supported queries preserve arrays, stores, branch choices, bounded quantifiers, integer products, quotients and remainders. An `unsat` answer to the assumptions and negated goal proves the obligation. A `sat` answer supplies a candidate that must pass exact replay before WORD confirms a counterexample. Missing solvers, timeouts, malformed replies and incomplete models leave the obligation unproved. Agent JSON records query counts in `solver_fallback` and includes `z3` in `trust_assumptions` when a proof used Z3.
- `--runtime-checks` permits explicit traps for unproved executable integer addition, subtraction, multiplication, negation, division, remainder, shift counts, narrowing conversions and array, slice or `Vec` indexing, including in closures. A failed check stops execution before the operation. Hosted executables and the interpreter report the source file, line and check kind on stderr. WASM32 and bare metal trap without a stderr dependency. Verification reports `runtime_checked` and adds `runtime_check` to `trust_assumptions` when any checks are needed. The `runtime_checks` field counts check sites in the selected unit. For linked programs, `crate_runtime_checks` also reports sites from the separate crate checks, including code omitted by reachability analysis. Contracts, effects, ownership, ghost code and out-of-range literals still require static validation.

When both options are present, the solver fallback runs first. For `run --format=agent` with proof options, the proof report goes to stderr so the program owns stdout.

To cross-check the solver, build `smt_oracle` and `wordc` in the same directory and run `python3 tools/smt_z3_check.py --oracle /path/to/smt_oracle --queries 1000 --require-z3`. Linear queries exercise the solver directly. For nonlinear integer arithmetic, array reads after writes and bitwise operations, the driver also checks each generated WORD obligation with the verifier. The corpus covers selected identities and counterexamples in these theories.

For an incomplete expression such as `let y = x +` followed by `ret 0`, the parser reports `E_PARSE` at the `ret` token. A postcondition such as `ens ret >= 0` can still refer to the result. Both `if` and `match` can produce values.

### Match alternatives

An unparenthesized `|` separates alternatives in a match pattern. The scrutinee runs once. Each alternative must satisfy the arm's proof and ownership checks. Duplicate alternatives and arms after an unguarded `_` are errors. Use separate arms to bind named enum payloads. Alternatives can discard payloads with `_`.

```word
fn classify(n: i64) -> i64 {
    ret match n { 1 | 2 => 10, 3 | 4 | 5 => 20, _ => 0 };
}
```

`classify(1)` returns 10. In an expression, `|` is still bitwise OR, so `classify(1 | 2)` returns 20.

Use `if let .Some(x) = item { io.println(x); }` for a single pattern. A guard such as `.Some(x) if x > 0 => x` runs once when the arm matches. A false guard continues with the next arm. Provide an unguarded fallback wherever the match must be exhaustive. See the [branch and evaluation-order examples](crates/word-cli/tests/daily_patterns.rs).

`while let .Some(item) = items.pop() inv items.len >= 0 dec items.len { process_item(item); }` evaluates the subject once per iteration and stops on a mismatch. Put `inv` and `dec` between the subject and the opening brace. Normal iteration, `continue`, `break` and `ret` all clean up the payload. [Nested patterns](examples/patterns_test.word) can select an inner variant or unpack a tuple or struct. Write `48..=57` for a closed range and `48..58` for the same integers with an exclusive upper bound.

### Ghost collections and permutation

A `ghost fn` defines a pure expression for contracts and assertions. A struct can declare an `inv` on its representation. WORD checks the invariant when a value is constructed or changed and assumes it for incoming parameters. A `ghost` field records state that only proofs can observe. Neither the field nor its updates occupy runtime storage.

```word
ghost fn valid(n: i64) -> bool { ret n >= 0; }

struct History { n: i64, ghost log: Seq<i64> = seq_empty() }
inv valid(n)

fn main() -> i64 {
    let h = History { n: 0 };
    h.n = 7;
    ghost h.log = seq_push(h.log, h.n);
    assert(valid(seq_get(h.log, 0)));
    ret h.n;
}
```

Use `ghost let before: Seq<i64> = seq_view(xs)` to snapshot the current contents of an array, slice, vector or raw buffer. Pass a second argument to `seq_view` to snapshot only the first `n` elements. In a postcondition, `old(xs[i])` reads the element using both the collection and the index at function entry. The index must be valid at entry.

Each model update produces a new value, so earlier snapshots stay available. A sequence or map can hold scalar values and structs. For example, `seq_get(points, i).x` projects a field from a stored point. Use `same_value(a, b)` for storage identity, including when a stored floating-point value may be NaN.

- `seq_empty()`, `seq_push(s, v)` and `seq_pop(s)` construct sequences. Popping requires a nonempty sequence and returns the shortened sequence. Use `seq_len(s)` for the length. The verifier checks the indices in `seq_get(s, i)`, `seq_set(s, i, v)` and `seq_swap(s, i, j)`.
- Start with `ghost let m: Map<i64, i64> = map_empty()`. Use `map_put(m, k, v)` to insert or replace one binding and `map_del(m, k)` to remove it. Prove membership with `map_has(m, k)` before reading `map_get(m, k)`.
- `perm(a, b)` requires equal multiplicities, including duplicates. Swapping two in-bounds elements preserves this property. A proof can return unknown when the solver cannot relate two symbolic multisets.

The [slice-backed stack](examples/stage98_user_stack.word) connects push, peek and pop to a sequence model and demonstrates independent map snapshots. The [owned stack](examples/stage98_owned_stack.word) uses the same model over `RawBuf<i64>`. The [insertion sort](examples/stage75_insertion_sort.word) and the `Vec<i64>` and `Vec<u64>` implementations of `sort` prove both adjacent order and `perm` against the input. The integer vector sorts sample three elements for small partitions and nine for large ones. Both integer sorts and generic `sort_by` group equal keys around the pivot and skip them on later passes when no key precedes the pivot or the key immediately after it compares equal. The sorts use heapsort at the depth limit and finish with an insertion pass. Generic [`sort_by`](examples/intro_sort_test.word) uses the supplied comparator and finishes small partitions individually. It relies on the caller to provide a consistent ordering.

### Incremental verification and builds

`wordc verify` and `wordc build` reuse successful function checks. Recursive functions share an invalidation group. If a callee changes its contract, effects, or memory behavior, the compiler rechecks the functions that depend on those facts. A successful caller check never excuses a failed callee. Single-file programs using `--std` can reuse a verified dependency summary when the dependency sources, ABI, effects, seals and target match. Summaries follow the same proof-mode rules as functions. The compiler still checks the root and linked program. Builds also reuse relocatable IR and check the assembled module before and after optimization.

Verification counts work per function and per obligation, including recursive ownership analysis and proof retries. If either limit is exceeded, `E_VERIFY_BUDGET` identifies the function, source location and unfinished obligation. The error remains active with `--runtime-checks`. Splitting large functions or simplifying a contract can reduce the work needed for a single check.

The default cache is `~/.cache/word/v3` on Unix and `%LOCALAPPDATA%\word\v3` on Windows. Set `WORD_CACHE_DIR` to a private directory outside a checkout to keep a separate cache. Relative paths resolve from the process working directory. By default, `run --interp` uses the same target and strict proofs as `verify`.

On a miss, the compiler can read matching standard library proofs from `<std_root>/.wordcache`. It writes new records only to the user cache. Old project-local markers are ignored. Only use a cache whose writers you trust. Checksums detect damage, and the saved records must match the compiler build. Pass `--no-cache` to bypass persistent reads and writes for both proofs and IR.

`--jobs=N` sets the process-wide work limit for verification and builds. It defaults to the smaller of two and the available parallelism. `WORD_MEMORY_BUDGET_MB` sets the admission budget in MiB (default 1024). The scheduler samples unfamiliar workloads one at a time and can run a large unit alone. This budget limits concurrency and does not cap the memory required by an individual compilation.

With `--format=agent`, compare `cache_hits` and `fresh_queries` to see verification work. In plain `ws audit`, `cache_hits` counts reused audit coverage. Only `ws audit --verify` checks proofs. Build reports also include `lower_hits`, `lower_runs`, `opt_hits`, and `opt_runs`. Logical obligation counts and trust assumptions carry the same meaning on a hit. Run the regression matrices with a release compiler.

```sh
python3 bench/word3_metrics.py check cache-matrix --wordc /path/to/wordc
python3 bench/word3_metrics.py check ir-equivalence --wordc /path/to/wordc
python3 bench/word3_metrics.py check scheduler --wordc /path/to/wordc
python3 bench/word3_metrics.py cache-bench --wordc /path/to/wordc --baseline-wordc /path/to/previous/wordc
```

### Stored functions and static closures

A value of type `fn(i64) -> i64` can be returned, copied, stored in a field, array or vector and called by index. Each value selects a function with the declared parameter types, ownership modes, result and effects. An indirect call requires the declared effects even when the actual target is selected at runtime. A noncapturing literal can supply a function value. See [stored function examples](examples/stored_fn_test.word).

```word
fn plus_one(n: i64) -> i64 { ret wrapping_add(n, 1); }
fn twice(n: i64) -> i64 { ret wrapping_mul(n, 2); }
fn pick(double: bool) -> fn(i64) -> i64 {
    ret if double { twice } else { plus_one };
}
fn main() -> i64 {
    let update: fn(i64) -> i64 = pick(true);
    ret update(21);
}
```

Library code can invoke a handler field through a `view` parameter even if only the application constructs the handler. The linker must resolve every reachable indirect call to a nonempty table of compatible functions. Nested function results use an explicit empty effect set when necessary. For example, `fn() -> fn() -> i64 eff {} eff { io }` performs I/O and returns a pure function.

Pass a named function or closure to a parameter with a callable bound, or bind a closure to a local and call it in the same scope. When used only as a static callback, a parameter such as `f: fn(i64) -> i64` still introduces a fresh `F: Fn(i64) -> i64` bound. Use an explicit callable bound to express capture and refinement requirements.

```word
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 {
    ret f(x)
}

fn main() -> i64 {
    let mask = 63
    let adjust = |x: i64| x ^ 1
    ret apply(|v| adjust(v & mask), 43)
}
```

Here `apply` supplies the type of `v`. A standalone local such as `adjust` needs enough information at its declaration. Use `||` for zero arguments and `|x: i64| -> i64 { ret x }` for an explicit result. Both `ret` and `?` return from the innermost closure.

`Fn` permits repeated reads. `FnMut` permits sequential writes through an exclusive borrow. `FnOnce` permits at most one call. Copyable reads take a snapshot when the closure is created. Reading a non-copyable owner borrows it. Use `move` to transfer ownership into the closure. Unconsumed values are dropped when their owner leaves scope, even if the closure is never called.

Callable bounds default to pure. Include permitted effects after the result, as in `FnOnce(i64) -> i64 eff { io }`. For `Fn(i64{0..100}) -> i64{1..=100}`, each call must prove its input range and the body can safely compute `|x| x + 1`. An unrestricted `i64` input needs an overflow proof or an explicit operation such as `wrapping_add(x, 1)`.

The compiler specializes static calls and passes captures as ordinary arguments. Capturing closures cannot be returned, stored in containers or globals, sent to threads, or passed as FFI callbacks. See the [release IR and WASM comparisons](bench/word3/README.md#stage-5-checks).

### Tuples and enum payloads

Tuples have at least two elements. Read them with zero-based projections such as `pair.0`, or bind every element in one step. Destructuring evaluates the source once. Each owned binding is then moved or dropped independently.

For a local struct, `let label = item.name;` transfers an owned field. Other fields remain available and are dropped on scope exit. Reinitialize the field before reading it again or using the whole struct. Use `let Pair { a, b } = p;` to bind both fields or `let Pair { a, .. } = p;` to select one. A custom destructor requires the complete value. Use `replace(item.name, incoming)` to take the previous field and leave a valid replacement. See [field moves](examples/field_moves_test.word) and [value exchange](examples/exchange_test.word).

```word
enum Update { Paint(i64, i64, u8), Reset }

fn position(change: Update) -> (i64, i64) {
    match change {
        Update::Paint(x, y, _) => { ret (x, y) }
        Update::Reset => { ret (0, 0) }
    }
}

fn main() -> i64 {
    let (x, y) = position(Update::Paint(20, 22, 255))
    ret wrapping_add(x, y)
}
```

The C header names tuple fields `_0`, `_1` and so on in declaration order. A multi-value variant stores its tuple in the tagged union's payload. See the [owned payload example](crates/word-cli/tests/fixtures/owned_payloads.word).

An untagged parameter of a copyable array, struct or enum type holds a local copy. Writing a field or element changes that copy. Use [`inout`](crates/word-cli/tests/fixtures/aggregate_copy.word) to update the caller's binding. Copying a slice descriptor still refers to the same elements.

### Scoped borrows and in-place updates

Use `let view name = place` to share a value and `let inout name = place` to borrow it exclusively. A call that returns a projection can supply the mode, as in `let path = argv.at(1)`. A shared borrow allows other reads, while an exclusive borrow directs both reads and writes through the new name. A local borrow can end after its [last use](crates/word-cli/tests/last_use.rs). Reborrows, stored slices, closure captures and another loop iteration can keep it live.

Reading `xs[i]` by value requires a copyable vector element. Use `xs.at(i)` to borrow a move-only element. In `grid[i][j]` the outer projection borrows the row. Writing through it requires exclusive access. Each index needs its own bounds proof. For `Vec<String>`, `xs.get(i)` returns an independent copy of the string. Indexed writes and compound updates evaluate each index once before the right-hand side. The same overflow, divisor and range checks apply to `+=`, `-=`, `*=`, `/=` and `%=` as to the expanded arithmetic. See the [grid](examples/grid_test.word) and [operator](examples/operators_test.word) examples.

`String` equality compares UTF-8 bytes and borrows both operands. `a == b` agrees with `string_eq(a, b)` and `a != b` negates it. `Vec<String>.sort()` orders strings lexicographically by byte.

`==` and `!=` compare fields of the same transparent, copyable struct, including nested structs with comparable fields. An `ens` clause can compare an updated struct with its entry value using `state == old(state)`. Numeric, Boolean and payload-free enum fields use their ordinary equality rules. Floating-point fields retain IEEE-754 behavior for NaNs and signed zero.

The [tokenizer](examples/stage97_tokenizer.word) stores a string's bytes in a local `Lexer` and advances its cursor without copying the input. The field stays read-only even when the lexer is passed by `inout`. A value containing a scoped view must stay within its owner's lifetime.

```word
struct Lexer {
    src: view Slice<u8>,
    pos: i64
}
```

Use `match inout tree` to modify the active enum payload in place. The [binary search tree](examples/stage97_bst.word) descends through `Option<Box<Node>>` by borrowing each child. It checks the number and order of the keys after insertion.

The [grouping example](examples/stage97_group_by.word) chains `map` and `filter`, then visits elements with `for value in values`. `HashMap.update` inserts the supplied default for a missing key and calls the static callback on the stored value. The callback can append to a bucket without removing it from the table. Use `map_val_at_mut` for a scoped mutable projection when you already have a valid entry index.

For a `String` named `s`, `io.println(s)` prints the contents. Both `s + other` and `s + "!"` produce an owned string and leave the inputs available.

### Propagating an early return

Use `?` to unpack `Some` or `Ok`. A `None` or `Err` returns from the enclosing function immediately. The success type can change across the function boundary. For `Result`, the error type must match exactly.

```word
use std_core::*;

fn is_seven(input: Result<i64, i64>) -> Result<bool, i64> {
    ret .Ok(input? == 7)
}
```

The verifier checks the early return against the same postconditions, resource obligations and `inout` updates as an explicit `ret`. Arguments run once from left to right. If the second argument fails, the third argument never runs and the first argument's owned temporary is cleaned up before earlier locals. A `while` condition evaluates its `?` on every test, including the final test that exits the loop.

Use the declarations from `std_core` or matching single-file declarations of `Option<T>` and `Result<T, E>`. Keep `?` out of contracts, refinements, constants, defaults, destructors and borrowed-return projections.

For a different error type, convert the error explicitly with `input.map_err(|e| AppErr::Io(e))?`. The static `FnOnce` callback runs only for `Err`. An owned `Ok` payload moves through unchanged. See [the JSON and path pipeline](examples/pipeline_test.word).

### Integer ranges

An expression typed as `u64` accepts integer literals through `18446744073709551615`. Use `bits_i64_to_u64` and `bits_u64_to_i64` to reinterpret the same 64 bits. For example, `bits_i64_to_u64(-1)` has all bits set. The [value examples](examples/stage97_values.word) also show a fixed lookup table declared with `const` and nested writes such as `grid.cells[index].lanes[lane] = LUT[index * 2 + lane]`. Every index requires a bounds proof.

Both [shift operators](crates/word-cli/tests/fixtures/typed_shifts.word) preserve the left operand's integer type. Left shifts discard bits above that width, so for `let a: u8 = 200;`, `a << 1` gives `144`. Signed right shifts extend the sign bit, so `-9 >> 1` gives `-5`. Unsigned right shifts fill with zeros. The shift count must be nonnegative and smaller than the operand's bit width.

`T{lo..hi}` includes the lower endpoint and excludes the upper endpoint. `T{lo..=hi}` includes both. Use a fixed-width integer (`i8` through `i64` or `u8` through `u64`) on a parameter, an explicit local binding, a result, a struct field or a closed type alias.

```word
type Percent = u64{0..=100}

fn read(view xs: Slice<i64>, i: i64{0..xs.len}) -> i64 {
    ret xs[i]
}

fn set(inout value: Percent, next: Percent) {
    value = next
}
```

The verifier checks each assignment and each `inout` writeback against the original range. An unproven write reports `E_RANGE_WRITE`. Ordinary predicates such as `i64{v >= 0}` retain their existing behavior. Ranges preserve the base integer's layout and add no runtime checks.

Field bounds use integer constants. In `struct Pixel { level: i64{0..=255} }`, construction and every write must preserve the range. The verifier can then use the bound on reads. An indexed write such as `pixels[i].level = value` also requires a proof that the index is valid. A [mutable slice projection](crates/word-cli/tests/fixtures/projected_fields.word) supports this operation on a vector.

Parameter and result bounds use the values at function entry. Local bounds use the values just before initialization. If the initializer can change a bound, evaluate it into a temporary first. After a slice shrinks, an index known to fit its original length still needs a proof against its current length.

### Loop contracts

For a counting loop, the verifier can infer inductive bounds and a decreasing integer measure. It checks inferred facts alongside explicit `inv` and `dec` clauses, including those introduced by `for`. Functions declaring `eff { diverge }` still benefit from invariant inference. For example, the following function checks both the zero-iteration case and the countdown to zero.

```word
fn count_down(n: i64) -> i64
    req n >= 0
    ens ret == 0
{
    let remaining = n
    while remaining > 0 {
        remaining = remaining - 1
    }
    ret remaining
}
```

The verifier checks each proposed bound at entry, on every ordinary back-edge and at a `break`. The measure must be nonnegative when the guard admits an iteration and must strictly decrease on every back-edge. The final step can cross below zero if the next guard is false. A `break` can exit while the guard is still true.

For an inclusive loop such as `while m <= n` with a fixed positive stride `p`, the verifier can infer a measure that allows the final step to pass `n`. It can also check selected quadratic invariants such as `2 * acc == i * (i - 1)` across `acc = acc + i` and `i = i + 1`. Bound the inputs so each arithmetic operation fits its type.

Each `continue` runs the current iteration's cleanup in reverse binding order and returns to the innermost loop. Its path must independently preserve the invariant and prove `rank >= 0 && next_rank < rank` when a rank is present. A `for` loop advances its counter before retesting the guard.

If inference cannot prove the loop, supply `inv` clauses and a `dec` expression. Every written clause remains mandatory. A second `dec` on the same loop gives `E_DUPLICATE_DEC`. The `diverge` effect explicitly permits a loop without a termination proof. See the [loop replay checks](bench/word3/README.md#stage-2-checks) for the deletion experiment.

### Recursive values and threads

Use `dec t` on a recursive owned tree parameter to prove that each recursive argument is a strict subterm of its entry value. The [tree example](examples/stage98_tree.word) borrows a node through `Option<Box<Node>>` and recurses on its children to compute the sum, height and membership. Passing the unchanged root fails the decrease check.

For a single borrowed recursive parameter the verifier can infer structural descent. [N-ary traversal](examples/adt_walk_test.word) follows owned fields, active payloads and borrowed elements of owned storage. Matching `node.next` through a shared borrow gives the arm a shared borrow of the payload. The arm cannot move or mutate it. Passing an unrelated tree or rebuilding a parent requires an independent termination argument.

The verifier reports `stack_bound` for direct and mutual recursion in the checked call graph, including implicit drops. A decreasing measure proves termination but leaves the maximum stack depth open. Lowering can turn a [single linked chain](crates/word-cli/tests/fixtures/box_chains.word) through `Option<Box<Node>>` or an enum payload such as `Cons(i64, Box<List>)` into an iterative drop. It preserves the order of member cleanup and uses constant stack space along the chain.

The verifier accepts automatic destruction of [binary trees](crates/word-cli/tests/fixtures/binary_tree.word), [n-ary trees](crates/word-cli/tests/fixtures/nary_tree.word) and [recursive enums](crates/word-cli/tests/fixtures/recursive_ast.word). Member cleanup descends into owned fields and variant payloads. The sealed `Box<T>` and `RawBuf<T>` destructors take their own elements and drop each one in scope. Each such step reduces the remaining depth of a finite owned value. User recursion still needs a decreasing measure or the `diverge` effect. Matching a named `view` parameter borrows a droppable enum payload for the arm. It cannot be moved or mutated through that borrow.

`thread.spawn` requires `thread`, `mem` and the worker's visible effects, including `diverge` when the worker can block. The effect is charged at spawn. A `Thread@Running` handle does not encode the worker's effect set. Join every handle exactly once. See the [four-worker example](crates/word-cli/tests/fixtures/mutex_contention.word).

For a variable number of workers, move each handle into `scoped_thread` and push the resulting owner into a `Vec<ScopedThread>`. The [scoped worker example](examples/scoped_workers.word) joins one popped worker explicitly and the remaining workers when the vector drops. Early returns run the same cleanup. See the [standard library guide](std/word-std/README.md) for the I/O, JSON, allocation and numeric APIs.

`scoped_join_value(worker)` consumes the handle and returns its `i64` result. For owned results, [`std_scoped::ScopedThread<T>`](std/word-std/README.md#typed-thread-results) pairs the worker with a single-use result slot. The [HTTP worker pool](examples/http_worker_pool.word) uses a fixed worker count and a bounded queue. Submission waits for a free slot when the queue is full. Dropping the pool closes the queue and joins its workers.

`mutex_lock` tries a single compare-and-swap from 0 to 1. Contenders mark state 2 and wait in the OS. A woken contender acquires as state 2 so that dropping its guard wakes the next waiter. Dropping an uncontended guard needs no wake call.

The raw intrinsics use an 8-byte aligned atomic slot at `ptr + offset` with a byte offset. `sync.wait(ptr, offset, expected)` compares the low 32 bits, may return spuriously and requires `mem, sync, raw_mem, diverge`. Recheck the condition on return. `sync.wake_one(ptr, offset)` requires `mem, sync, raw_mem` and wakes at most one waiter. Linux uses private futexes, Apple uses libSystem ulocks, and Windows uses the native address wait and wake functions. The interpreter schedules waiting workers cooperatively. On WASM32 a matching wait traps, a mismatch returns immediately and wake has no effect.

## Targets

`linux-x64`, `linux-arm64`, `android-arm64`, `macos-arm64`, `ios-arm64`, `windows-x64`, `wasm32`, `baremetal-x64`. Not every library or intrinsic is available on every target; each `Word.toml` under `std/` lists what its crate supports.

For `fn main() -> i64 { ret 42 }`, the test `test_all_six_minimal_binary_size_budgets` in `crates/word-codegen/src/lib.rs` asserts these upper bounds on the code generators' output: Linux x86-64 ELF 206 B, ARM64 ELF 196 B, WASM32 61 B, bare-metal x86-64 23 B, Windows PE32+ 1,536 B, macOS ARM64 Mach-O object 264 B. These are minimal-program sizes, not typical program sizes. A recorded runtime and size baseline, including where WORD is slower than C, is in [bench/BASELINE_M0.md](bench/BASELINE_M0.md).

The release pipeline includes mem2reg and inlining, with a linear scan register allocator for native code. The [Phase 4 benchmarks](bench/BENCHMARK_PHASE4.md) report median WORD release runtime divided by Apple clang `-O2` runtime on Apple M4 over five runs per variant. The ratios were **1.03x** for `sum`, **1.10x** for `bsearch` and **1.89x** for `collections`. Values above 1 mean WORD took longer.

The [Phase 7 benchmarks](bench/BENCHMARK_PHASE7.md) compare runtime inputs and checksums for WORD, Blood and C on four kernels, including repeated map deletion and reinsertion.

The [Wave A measurements](bench/BENCHMARK_WAVE_A.md) compare public map operations, buffered I/O, sorting, matrix multiplication, proof latency and four kernels against commit `2001660`.

The [Wave B1 measurements](bench/BENCHMARK_WAVE_B1.md) cover five map key distributions, array proofs through 256 elements, and contract verification after changing the standard library implementation.

The [Wave B2 measurements](bench/BENCHMARK_WAVE_B2.md) compare owned and reusable JSON parsing with CPython, report seven integer sort distributions and measure UTF-8 string sorting.

The [Stage 9.9 measurements](bench/BENCHMARK_STAGE99.md) include 400³ matrix multiplication with owned and borrowed vectors, both integer sorting paths on three million elements and the four original kernels.

The [Stage 9.5 measurements](bench/BENCHMARK_STAGE95.md) add a signed i32 array count to those four kernels and compare two WORD compilers, Apple clang and Blood. The release optimizer hoists loop invariants, reduces induction products and selects two or four iterations per batch from the trip count and body cost. Eligible contiguous loops use 128-bit NEON on AArch64 or SSE2 on hosted x86-64. The scalar loop handles the remainder and cases where the address, overlap or accumulator checks fail. Floating-point sums keep their original addition order.

### Reachability and size reports

`wordc build` checks the full verification scope before selecting code for the output. An executable keeps `main`, C ABI definitions and their dependencies. A public WORD declaration alone does not make a function an executable export. Object builds retain the public ABI, including the types and constants used by their C header. WASM host modules keep their public wrappers and required memory. A test harness starts from the selected tests and its dispatcher.

```sh
wordc build bench/word3/reach/println.word --target=linux-x64 --emit=obj --release --size-report --format=agent -o /tmp/print.o
wordc ws build std/word-ui --crate=word-ui-draw --target=wasm32 --release --size-report --format=agent -o /tmp/dashboard.wasm
```

Read `roots` and `size_report` on the build result or on each entry in `artifacts` for a workspace build. The root sets distinguish checked declarations, instantiated bodies, planned emission, surviving functions after inlining, and ABI exports. The report records helper paths, imports and symbol references. On a linked Apple executable, `size_report.object` describes the input object with its own offsets.

For a program with an entry point, `trap_sites` in agent output lists the source locations and paths to `rt.trap` in reachable declarations, including implicit cleanup. Reachability is static. A conditional trap in a reachable function still counts. A size query alone does not run a destructor. Library verification retains the full declaration scope.

Each range uses a file offset in bytes and an exclusive end. Sum `sections[].bytes` once to get `file_bytes`. The `spans` array attributes bytes within sections, and `functions`, `helpers`, `startup` and `data` select subsets of those spans. Virtual memory reservations have a separate count. The dead runtime check measures whole compiler-emitted helper bodies. It excludes host library internals. With no helpers, the dead byte count is zero and `dead_runtime_ratio` is `null`. See the [independent file checks](bench/word3/README.md#stage-9-checks).

### Native debugging

`wordc build --debug` (or `-g`) adds function symbols, DWARF v4 line tables, frame-relative variable locations and inline call sites to Linux x64 executables and macOS ARM64 Mach-O objects. On an Apple Silicon Mac, the default macOS executable link also embeds the debug sections. Without these flags the compiler uses the original compact output format.

```bash
wordc build -g examples/verified_v1_showcase.word --target=linux-x64 -o /tmp/showcase.elf
readelf --debug-dump=decodedline /tmp/showcase.elf
readelf --debug-dump=info /tmp/showcase.elf

wordc build --release --debug examples/verified_v1_showcase.word --target=macos-arm64 -o /tmp/showcase
nm -n /tmp/showcase
dwarfdump --debug-line /tmp/showcase
dwarfdump --debug-info /tmp/showcase
dwarfdump --verify /tmp/showcase
```

Line tables map emitted instructions to declarations and executable statements. Statements that share a machine address can share a row. Debug builds retain stack slots for parameters and named locals. Aggregate types report their name and size. Variable locations describe a function or inline frame, so inspect a local after its initialization. With `--release -g`, an inlined call records the callee, caller file, line and address range. Optimization can remove or reorder statements and functions. Use `--emit=obj` for a relocatable macOS object. Linux x64 debug output requires an executable.

## Self-Hosting

`selfhost/wordc_bootstrap.word` is a compiler written in WORD. CI builds it with `wordc`, uses the result to compile itself twice, and requires the stage 2 and stage 3 binaries to be byte-identical. It covers a core subset of the language, targets `linux-x64` only, and does not reimplement the SMT verifier.

## Quickstart

```bash
RUSTFLAGS="-D warnings" cargo build --release --bin wordc

./target/release/wordc verify examples/v2_1_showcase.word

./target/release/wordc run examples/v2_1_showcase.word
./target/release/wordc run examples/http_loopback_demo.word

./target/release/wordc build selfhost/wordc_bootstrap.word --target=linux-x64 --release -o /tmp/wordc_s1

./target/release/wordc ws verify std/word-std
./target/release/wordc ws audit std/word-std
./target/release/wordc ws audit std/word-ui --format=agent

./target/release/wordc ws build std/word-ui --release \
  --target=linux-x64,wasm32,baremetal-x64,windows-x64,linux-arm64,android-arm64,macos-arm64,ios-arm64

python3 tools/diff_fuzz.py --cases=100 --mutations=60 --seed=2026
```

`wordc verify`, `wordc build` and `wordc run` select the native target on Linux x64, Linux ARM64, macOS ARM64 and Windows x64. Pass `--target=<target>` to verify or build for another platform. Run `wordc --help` for the full command list, including `ir`, `fmt`, `inspect`, `parallel-check`, `parallel-merge` and `run --interp`. `wordc ws audit` exits with code 3 when a crate exceeds its capability budget.

`wordc ws parallel-merge base a b -o out` verifies a staged sibling directory before publishing. A conflict or verification failure leaves `out` untouched. Use a dedicated output directory. A successful merge replaces its contents, including any old auxiliary files. Existing workspaces with unrelated WORD sources are protected.

Replacing an existing directory first saves a recovery copy of its files. Reserve space for both the staged workspace and the old contents. The two renames leave a short interval when concurrent readers can see an absent path. If publication or backup cleanup fails, WORD restores the original directory. If the filesystem also prevents restoration, the error identifies the backup and recovery archive.

`wordc inspect examples/collections_test.word --std=std/word-std --format=agent` lists the declaring program's contracts, including private functions. Omit `--std` to use standard library discovery. Single-file builds with standard library imports lower the same typed HIR that the verifier checked.

For a standalone compiler, pass `--std=DIR` or set `WORD_STD` to the `word-std` workspace. Workspace commands also take `--pal=DIR` and `--ui=DIR`, with `WORD_PAL` and `WORD_UI` as defaults. Explicit paths take precedence over the environment. The compiler next checks `std/` beside the executable. For a `bin/wordc` installation it also checks `std/`, `share/word/std/` and `share/word/` under the installation prefix. Finally it looks for kits near the input workspace or beside the selected standard library. A different crate that shadows a canonical kit remains an error.

In `std_collections`, a `HashMap` has no stable iteration order. Removing a key moves the final dense entry into the vacated index and updates its slot. Reacquire indices for `map_key_at` and `map_val_at` after deletion. The operation takes expected constant time for fixed-size keys with well-distributed hashes. Long collision chains can take linear time, and hashing a string costs time proportional to its length.

The [collection declarations](std/word-std/crates/std-collections/src/lib.word) expose `Vec.items` as a `Seq<T>` and `HashMap.entries` as a `Map<K, V>`. Methods and free functions share these contracts. Use `map_has(m, k)` to test membership and `map_value(m, k)` to describe a present binding. `get_or_insert` keeps the existing value if present. `update` guarantees membership and preserves unrelated keys. A string key uses its byte sequence. Reading a value by copy requires the appropriate `Clone` implementation.

The raw buffer and hash table use explicit `trusted_model` declarations to connect the storage implementation to these contracts. The compiler lists this assumption in `trust_assumptions`. The [network library](std/word-std/crates/std-net/src/lib.word) uses a payload postcondition for `stream_read_into`, so callers can use `0 <= n && n <= buf.len` in the `Result::Ok(n)` arm.

For custom keys, implement `std_collections::Hash` and `std_collections::Eq`. The verifier checks that `eq` agrees with `same_key(self, other)` and that the hash depends only on the key. A `model key` declaration selects the key projection. Otherwise, struct keys compare field by field. Equal keys must produce the same hash, and distinct keys may collide. The [key examples](examples/keys_test.word) cover collisions, replacement, growth and deletion. The typed helpers for `i64`, `u64` and borrowed string queries remain available.

### Standard input and output

On hosted targets, `io.read_line(buf)` reads through the next newline, up to the slice capacity. The returned count includes the newline when present. A final unterminated line is returned before EOF. `io.read(buf)` can return a short read. Both calls share buffered input, so switching between them preserves unread bytes. WASM32 builds reject these stdin operations.

Console output is buffered. When stdout is a terminal, a newline or an input request flushes pending output. Pipes and files stay buffered across reads. For a request–response protocol over pipes, send the prompt with `io.write_slice(1, prompt)` and check the returned byte count before waiting for a reply. A direct write to stdout drains earlier console output first. A full buffer and normal program exit also flush output. A raw descriptor read does not consume the console's read-ahead buffer.

`io.print`, `io.println` and single-argument `io.write` accept integer and floating-point scalars, booleans, byte slices and owned strings. Unsigned 64-bit values print in decimal through `18446744073709551615`. Booleans print as `1` and `0`. Use `io.println()` for a line break.

`io.print`, `io.println`, `std_fmt::write_f32`, `std_fmt::write_f64` and `format_into` share the decimal conversion code. Special values render as `-0.0`, `0.0`, `NaN`, `inf` and `-inf`. The [formatting examples](examples/fmt_test.word) include subnormal values and mixed argument types.

On WASM32, direct float output imports `env.word_write(ptr: i32, len: i32) -> i32`. The host reads the bytes from the module's exported memory during the call and returns the number written or a negative error. The bytes include the line feed for `io.println`. Formatting into a string needs no host output import.

### Native tests

```text
wordc test <file.word|dir> [--filter=<substr>] [--timeout=<secs>] [--target=<host>] [--release] [--std=DIR] [--no-user-cache|--no-cache] [--format=agent|human]
```

Save these functions in `checks.word`. A test is a top-level, non-generic `test_*` function with no parameters. It passes when it returns normally with unit or an `i64` of zero. Any nonzero value, including 256, or a trap fails the case.

```word
fn test_zero() -> i64 { ret 0; }
fn test_output() eff { io } { io.println("ready"); }
```

```bash
./target/release/wordc test checks.word
./target/release/wordc test checks.word --filter=output --release --format=agent
```

The filter matches a case-sensitive substring of the function name. Directories are searched recursively. In a `Word.toml` project the manifest selects source files and dependencies for the host. A file argument selects only tests declared in that file. The verifier checks each source unit and the selected calls, including their preconditions. Tests need no `main` and can call an existing one.

The runner builds or reuses one native executable per matching file or crate on Linux x64, Linux ARM64 or macOS ARM64. Each case runs in a separate process with a decimal `WORD_TEST_INDEX` environment variable and `os.argc() == 1`. The per-case timeout defaults to 60 seconds. A failed or timed-out case leaves later cases runnable and makes the command exit nonzero. An explicit filter must match at least one test across the selection. Agent mode reports counts, diagnostics, errors, `trust_assumptions` and each case's declaring file, name, status, duration in microseconds, stdout and stderr.

After a successful run with all proofs cached, a receipt lets the runner skip parsing and verification when the inputs and executable checksums still match. Every selected case runs again. Both `--no-user-cache` and `--no-cache` disable receipt and executable reuse. Agent output includes `binary_cache_hit` and `timings_ms` for cache access, verification (including loading), building, execution and total time.

The runner retains up to 1 MiB per output stream per test and 32 MiB across the command. It continues draining both streams after those limits. Agent results mark omitted bytes with `stdout_truncated` and `stderr_truncated`. Human output names each truncated stream. Truncation alone does not change a test's exit status.

### Verified 1.0 showcase

The [verified showcase](examples/verified_v1_showcase.word) bounds the inputs to keep the square and grid offset within `i64`. It also proves a McCarthy array read after an `inout` write via a postcondition, XOR cancellation, low-byte bounds and the IEEE-754 implication `y < 0.5` ⇒ `y < 1.0`.

```bash
./target/release/wordc verify examples/verified_v1_showcase.word --no-cache
./target/release/wordc run --release examples/verified_v1_showcase.word --no-cache
```

Expected output is `144`, `47`, `7`, `42`, `254` and `1` on separate lines, with exit code 0 and an empty `trust_assumptions` list in agent verification output.

## Reviewing and applying repairs

```bash
wordc fix example.word --check --format=agent
wordc fix example.word
wordc verify example.word --no-cache
```

Pass the same `--target=<target>` and `--std=<directory>` to each command when selecting a target or an external standard library. A workspace repair respects its manifests and checks dependent callers. The command never executes the program or its tests.

Agent diagnostics use `word.diagnostic.v3` and retain the previous fields. An edit refers to the SHA-256 of the exact input bytes. Its zero-based UTF-8 byte range excludes the end. Display lines and columns start at one and count Unicode scalars, including a tab as one column. CRLF advances one line. A diagnostic can point at a different location from its insertion. For example, in `fn f() -> i64 { ret (1 }` the error is at the closing brace in column 24. The missing parenthesis belongs at byte 22, in column 23.

Each group is one alternative within its diagnostic. Apply the whole group together. An empty `edits` array means there is no mapped repair. The command can insert an unambiguous closing delimiter or a separately verified loop decrease clause. Range suggestions require a manual decision. The command rejects conflicting alternatives and limits each transaction to three rounds and eight candidates.

The dry run leaves the file untouched. On success, apply mode verifies the result again with the proof cache disabled, rechecks the inputs, and replaces one regular file in the same directory. It preserves the original mode, BOM and line endings. Symlinks, multiple hard links and parent traversal are refused. The lock coordinates cooperating writers. An editor that ignores the lock can still race the final filesystem operation.

| Exit | Meaning |
| --- | --- |
| 0 | Clean input or successfully applied repair |
| 1 | Changes needed in check mode, or no complete safe repair |
| 2 | Invalid input or command usage |
| 3 | Capability budget violation |
| 4 | I/O failure or concurrent change |

## CI Gates

Defined in `.github/workflows/ci.yml`:

- Clippy and all workspace tests with `-D warnings`, then a release build of `wordc`
- a 1,000-query cross-check of `word-smt` against Z3 with seed 2026
- verification of the showcase examples, `std/word-std`, `std/word-ui` and the bootstrap compiler
- byte comparison of the UI's tracked and embedded WASM against a fresh workspace build, plus a Node smoke test of the Canvas host
- `wordc ws audit` on `std/word-std` and `std/word-ui` (capability budgets, fail-closed)
- both negative example files must fail verification with semantic diagnostics
- [WORD 3.0 detector controls](bench/word3/README.md) and formatting across the tracked WORD corpus
- ARM64 runtime tests, native showcases, collection tests and differential checks on macOS and Linux, plus the macOS application smoke test
- PE64 tests and a native Windows x64 showcase with exact output and exit status checks
- the 3-stage self-hosting fixed point
- differential fuzzing: `tools/diff_fuzz.py` compares the reference interpreter with fast and `--release` builds of each available compiled target, and checks that adversarial mutations are rejected

## Workspace Layout

| Area | Crates | Role |
| :--- | :--- | :--- |
| Front end | `word-ast`, `word-surface`, `word-parse`, `word-mono`, `word-hir` | AST and source map, surface-syntax handling, lexer and parser, monomorphization of generics, Typed HIR (`word_hir::build_hir`) as the source of truth for resolved definitions, call targets, constants, expression and binding types and function summaries that both `word-verify` and `word-ir-lower` consume |
| Checking | `word-smt`, `word-verify`, `word-cap`, `word-own` | Solver, verification sessions and diagnostics, effect and capability audit, ownership analysis |
| Verifier libraries | `word-verify-borrow`, `word-verify-logic`, `word-verify-contracts` | Borrow placement and provenance, logical implication and witness replay, contract preparation |
| Packages and hashing | `word-manifest`, `word-pkg`, `word-hash` | `Word.toml` manifests and crate graph, workspace resolution and visibility, SHA-256 content hashing and proof cache |
| IR | `word-ir`, `word-ir-lower`, `word-ir-opt`, `word-ir-interp` | IR, lowering, optimizer, shared register allocation and DWARF encoder, reference interpreter |
| Backends | `word-codegen`, `word-codegen-x64`, `word-codegen-aarch64`, `word-codegen-pe64`, `word-codegen-wasm`, `word-c-abi` | Backend dispatch, per-target code generators, C header generation |
| CLI | `word-cli` | `wordc` passes a checked program and its typed HIR together to lowering, including linked workspace programs and test harnesses |

All crates live under `crates/`. Verification and lowering refer to typed expressions and statements by their position within the owning definition. Ownership exits and closure specializations use lexical paths so repeated source spans stay distinct. Both x86-64 backends compile the encoder in `word-codegen-x64/src/encode/`. PE64 includes that module by path, keeping platform calling conventions and image layout separate and preserving the 26-crate dependency graph.

The remaining directories contain the following resources.

| Directory | Contents |
| :--- | :--- |
| `std/word-std/` | Standard library crates, written in WORD |
| `std/word-ui/` | [Metal and Canvas demos](std/word-ui/README.md) consuming the same WORD `DrawCmd` records |
| `std/word-pal/` | [PAL ABI v1](std/word-pal/README.md) page validation, service queues, DrawCmd v2 encoders and generated C11 and JavaScript bindings for the [dashboard](examples/pal-dashboard/) |
| `selfhost/` | Bootstrap compiler |
| `examples/` | Showcase programs, HTTP/1.1 loopback demo, soundness regressions |
| `bench/` | Benchmark sources and the recorded baseline |
| `tools/` | Differential fuzzer and Z3 cross-check |

[DESIGN.md](DESIGN.md) is the historical design log. Its measurements and audit notes are self-reported and were taken at the time of each version.

## License

MIT License. See [LICENSE](LICENSE).
