# WORD 3.0 Wave B1 measurements

On 28 December 2026 (KST), the 80,000-key `i << 46` workload took **2.480 ms** for insertion plus lookup, down from **945.421 ms**. The four other distributions cost more per key than the reference. The built-in solver proved both array properties at every length from 1 through 256 and rejected all 512 altered postconditions. Production verifier references used to recognize the standard library fell from **42 to 0**.

## Measurement setup

Wave A-Seal at `f877699` is the reference. The candidate is the uncommitted Wave B1 tree on that commit. Both use native macOS ARM64 release builds on an Apple M4 with 16 GB of memory, macOS 27.2.1 and Python 3.15.1. The compiler invoked by `hstn` reported Rust 1.103.0-nightly (`bd0fb336e`). The measurements use the built-in verifier and disable the WORD cache.

Each paired measurement alternates the reference and candidate in that order. Each side runs once to warm up and seven more times for timing. Tables give the median in milliseconds, with the minimum and maximum in brackets. Process time runs from process creation through captured output. It includes startup and work outside the timed region. A separate sweep uses one warmup and five measured invocations at every integer length from 1 to 256.

The [build ID](../crates/word-hash/build.rs) covers compiler sources, manifests, the lockfile, Rust version and build settings. Recomputing it from each tree matched the ID embedded in its `wordc` executable.

| Build | Build ID prefix | Executable SHA-256 |
|---|---|---|
| Wave A-Seal | `e171ccbd0bb90430` | `19a9d7160a099a48055c6a3130c72e338152e9fa1867ac17786bb611b2414e2e` |
| Wave B1 | `a0073170d8ee824d` | `c9e6f9a6dfaab7dfe9ebdd860ea970fe24761eca42620bbe8d17cb46628a15fd` |

## Standard library recognition

[The inventory](wave_b1/matchers.py) follows production modules from each `crates/word-verify*/src/lib.rs` and compares Rust string literals with the standard package manifests and WORD declarations at each revision. It excludes test modules, comments and language primitives. A name shared by a primitive and a standard declaration still enters the candidate list.

| Production references | Wave A-Seal | Wave B1 |
|---|---:|---:|
| Package names | 18 | 0 |
| Qualified names | 5 | 0 |
| Function names used for library recognition | 6 | 0 |
| Type names | 13 | 0 |
| **Total** | **42** | **0** |
| Production Rust files scanned | 95 | 104 |
| All literal candidates before context review | 54 | 13 |

The 13 remaining candidates are eight array or slice `len` references, two diagnostic `root` labels, one SSA `join` name and the loop clause tags `eq` and `exit`. The six reference function literals were four `map_get` and two `vec_at` occurrences. [SpecRead](../crates/word-ast/src/spec_read.rs) now parses the language operations and their compatibility aliases. The inventory prints every location. Its scope is exact names in the production verifier module graph.

The two implementation matchers in `crates/word-verify/src/content/table.rs` and `vector.rs` were deleted. The [collection library](../std/word-std/crates/std-collections/src/lib.word) declares the sequence and map models. The existing `std-alloc` seal is unchanged. The raw buffer and table contracts explicitly use `trusted_model`. The native map build reports `raw_mem`, `trusted_model`, `diverge` and `rt.trap` in `trust_assumptions`. The allocator source digest in the library gate covers the new model declarations, contracts and byte-copy helpers.

## Public HashMap operations

[The native program](wave_b1/map.word) starts with an empty `HashMap<i64, i64>`. It prepares the keys before timing, inserts ascending values from 1 through N, then looks up each key in insertion order. Growth and rehashing are included. The random distribution uses `rng_new(42)`. The other distributions use `i` and the three indicated unsigned shifts, preserving all 64 bits on conversion to signed keys.

The program checks every previous value and lookup, the final size, and a checksum. [The driver](wave_b1/run.py) independently generates the keys, verifies uniqueness and compares their ordered fingerprint. It also checks the checksum against N(N+1)/2. Counting distinct low 16-bit hash values happens after both timers stop. This fixed-width count measures the distribution of initial positions under a common mask, independent of the live table capacity.

The total is the median of the sums measured in each run. Insertion and lookup medians are reported separately, so their sum can differ from the total. Each row measures N inserts and N lookups in one native process.

The reference hash multiplied the key by an odd constant and added the product shifted right by 32. With `i << 46`, the product's low 46 bits are zero. The shift leaves 14 low zeros, which allows at most four initial positions under a 16-bit mask. [The new integer hash](../std/word-std/crates/std-core/src/lib.word) mixes high bits into the low bits with three XOR shifts and two wrapping multiplications. The library still uses linear probing.

| Distribution | Keys | A total (ms) | B insert (ms) | B lookup (ms) | B total (ms) | B process (ms) |
|---|---:|---:|---:|---:|---:|---:|
| Sequential | 16,000 | 0.223 [0.208–0.247] | 0.483 | 0.064 | 0.549 [0.530–0.598] | 4.094 |
| Sequential | 40,000 | 0.384 [0.362–0.417] | 0.919 | 0.315 | 1.234 [1.169–1.569] | 4.441 |
| Sequential | 80,000 | 1.017 [0.933–1.170] | 2.307 | 0.402 | 2.694 [2.501–2.852] | 6.480 |
| Random | 16,000 | 0.487 [0.478–0.525] | 0.528 | 0.064 | 0.595 [0.558–0.826] | 3.952 |
| Random | 40,000 | 1.078 [1.040–1.151] | 0.918 | 0.312 | 1.230 [1.181–1.327] | 4.719 |
| Random | 80,000 | 2.511 [2.298–2.821] | 2.474 | 0.409 | 2.874 [2.752–3.024] | 6.795 |
| `i << 16` | 16,000 | 0.244 [0.213–0.327] | 0.481 | 0.063 | 0.543 [0.531–0.632] | 3.854 |
| `i << 16` | 40,000 | 0.449 [0.418–0.476] | 0.918 | 0.314 | 1.236 [1.177–1.244] | 4.468 |
| `i << 16` | 80,000 | 1.176 [1.117–1.265] | 2.309 | 0.387 | 2.696 [2.523–2.999] | 6.523 |
| `i << 32` | 16,000 | 0.192 [0.181–0.205] | 0.502 | 0.062 | 0.564 [0.540–0.912] | 3.593 |
| `i << 32` | 40,000 | 0.349 [0.343–0.372] | 0.898 | 0.312 | 1.213 [1.195–1.412] | 4.542 |
| `i << 32` | 80,000 | 0.943 [0.864–1.006] | 2.348 | 0.389 | 2.721 [2.427–2.988] | 6.402 |
| `i << 46` | 16,000 | 168.478 [167.337–172.287] | 0.478 | 0.066 | 0.542 [0.515–0.596] | 3.761 |
| `i << 46` | 40,000 | 499.358 [485.519–502.500] | 0.909 | 0.315 | 1.232 [1.198–1.330] | 5.018 |
| `i << 46` | 80,000 | 945.421 [917.937–965.054] | 2.107 | 0.373 | 2.480 [2.428–2.682] | 6.315 |

Here and below, A is Wave A-Seal and B is Wave B1. For five times as many keys, B took 4.91× as long for sequential inputs, 4.83× for random inputs, 4.97× for the 16-bit shift, 4.82× for the 32-bit shift and 4.58× for the 46-bit shift. The median time per inserted and retrieved key ranged from 30.3 to 37.2 ns across all 15 rows. These observations are consistent with near-linear scaling over the measured range.

For `i << 46`, the distinct low-16 counts rose from 4 at each size to 14,271, 29,930 and 46,184. The ratios of A to B total time were 310.8×, 405.3× and 381.2×. At 80,000 keys, the B totals for sequential, random, 16-bit-shifted and 32-bit-shifted keys were respectively 2.65×, 1.14×, 2.29× and 2.89× the corresponding A totals. These comparisons include both compiler and library changes.

## Array proofs

Each `fill` proof writes `xs[i] = i` in a loop with a quantified prefix invariant and checks `forall j in 0..N => xs[j] == j`. Each `perm` proof swaps two independently chosen in-range indices and checks multiplicities against `old(xs)`. The indices may coincide. The negative controls change the postcondition to `j + 1` or increment the restored element with wrapping arithmetic.

Verifier time comes from the agent report's `verify_us` field. Each invocation verifies one generated program in a fresh process. The paired driver requires the candidate to prove every valid case with no trusted assumptions, reject each altered array postcondition with `E_POSTCOND_FAIL` and reject the altered ordering assertion with `E_ASSERT_FAIL`. Reference failures are counted separately.

The table uses the seven-trial paired run. A dash marks a reference case that failed to prove. The paired columns list `forall` first and `perm` second.

| N | A verifier (ms) | B `forall` (ms) | B `perm` (ms) | B process (ms) |
|---:|---:|---:|---:|---:|
| 1 | 3.181 / 0.870 | 3.116 [2.904–3.443] | 0.777 [0.760–0.928] | 6.718 / 4.426 |
| 4 | — / 4.292 | 3.379 [3.051–3.652] | 0.775 [0.745–0.964] | 7.104 / 4.595 |
| 7 | — / 6.301 | 3.224 [3.081–3.372] | 0.744 [0.723–0.827] | 6.801 / 4.281 |
| 8 | — / 7.213 | 3.287 [3.020–3.749] | 0.817 [0.721–1.110] | 6.669 / 4.346 |
| 9 | 51.505 / 8.354 | 3.262 [3.072–3.457] | 0.816 [0.757–0.987] | 6.925 / 4.643 |
| 12 | 75.012 / 12.187 | 3.527 [3.060–4.211] | 0.944 [0.750–1.150] | 7.453 / 4.442 |
| 16 | 110.841 / 17.075 | 3.223 [2.986–3.758] | 0.786 [0.738–0.956] | 6.813 / 4.374 |
| 24 | 32.827 / 6.467 | 3.141 [3.037–3.543] | 0.765 [0.755–1.522] | 6.751 / 4.518 |
| 64 | 76.017 / 16.222 | 3.448 [3.016–4.025] | 0.839 [0.745–1.383] | 7.094 / 4.985 |
| 65 | — / — | 3.203 [3.062–3.442] | 0.774 [0.759–0.977] | 6.829 / 4.389 |
| 128 | — / — | 3.411 [3.006–3.695] | 0.809 [0.758–1.010] | 7.100 / 4.343 |
| 256 | — / — | 3.377 [3.090–3.559] | 0.789 [0.744–1.097] | 6.938 / 4.535 |

A proved 6 of 12 fills and 9 of 12 swaps. B proved all 24. In a separate ordering check, adjacent inequalities up to `n - 1` and `n == 8` imply `xs[0] <= xs[7]`. A failed to prove this assertion. B proved it in 0.781 ms [0.672–0.842] and rejected the reversed strict inequality. Combined, the paired run proved 15 of 25 valid cases on A and 25 of 25 on B. A rejected the 25 controls with 19 unknowns and six undecidable contracts.

### Every length from 1 through 256

The five-trial B run proved 256 of 256 quantified fills and 256 of 256 permutations. All 512 altered postconditions were rejected with `E_POSTCOND_FAIL` and an unconfirmed counterexample. The compiler reported a replayed counterexample for the separate false ordering assertion.

| Property | Range of per-length medians (ms) | Largest median at N | Slowest verifier sample (ms) | Slowest process sample (ms) |
|---|---:|---:|---:|---:|
| `forall` | 2.903–3.902 | 176 | 4.715 | 8.967 |
| `perm` | 0.686–0.933 | 93 | 1.508 | 6.059 |

At the 64-to-65 boundary in the paired run, the medians changed from 3.448 to 3.203 ms for `forall` and from 0.839 to 0.774 ms for `perm`. Every timed B proof invocation for a valid program in both runs finished in under 10 ms including process overhead.

A separate set of 1,608 checks covered both orders of the length equality and the quantified requirement at every length. These checks verified the last element before and after adding the fixed-range assertion. At the 12 paired lengths, they also checked four successive swaps, a three-way conditional swap and their composition. All 1,060 valid inputs proved. All 548 altered inputs were rejected with `E_ASSERT_FAIL`. The evidence archive includes the generator and its results.

## Contracts and implementation changes

[The contract runner](wave_b1/contracts.py) pairs each valid assertion with a false assertion. For a negative result it checks the file, function, source position, violated expression and diagnostic code. It builds a temporary copy of the library and applies both edits together. In `std-collections.map_probe` it reverses the independent bindings of `p` and `tag`. In [`std-core.hash_i64`](../std/word-std/crates/std-core/src/lib.word) it inserts `h = h ^ (h >> 17)` before the final mix. The compiler must report the intended standard library root and zero cache hits for both runs.

| Contract group | Valid proved | False rejected | Pairs repeated after both edits | Changed outcomes |
|---|---:|---:|---:|---:|
| Language, arrays and loops | 42 | 42 | — | — |
| Vectors, wrappers and records | 14 | 14 | 14 | 0 |
| Maps | 13 | 13 | 13 | 0 |
| Network read bounds | 1 | 1 | 1 | 0 |
| **Total** | **70** | **70** | **28** | **0** |

The 70 negative controls all failed at the expected assertion. The compiler reported 12 replayed input counterexamples, 3 contract counterexamples, 19 insufficient invariants and 36 unconfirmed counterexamples. The mutation run preserved the diagnostic category for every linked control.

Both copies of the standard library verified all 1,356 functions across 10 packages with no cache hits and the same reported trust assumptions. The original had 17,390 proved obligations. The edited library had 17,392. Both additional obligations were in `std-core`. No proof broke, including the 13 map pairs.

The edited library also passed the 3 key tests, 17 collection tests and all 15 native map input checks. The timing tables use the unmodified libraries in their respective trees.

The vector API keeps runtime bracket reads subject to `T: Copy`. An explicit `get` on a string vector creates a separate string, while `at` borrows the stored value. The [indexing regressions](../crates/word-cli/tests/vec_index.rs) reject a move-only bracket read and check that clearing a returned copy leaves the original string intact. Runtime indexing of a user-defined sequence can use its declared `get` method. A free function named `index` cannot replace it.

- **Proof language.** The probes exercise ghost predicates and congruence, ordinary and opaque struct invariants, ghost updates, records in sequences, embedded array indexing and the `Result::Ok(n)` bounds of `stream_read_into`.
- **Sequences.** The probes fix `n == 8`, then add a fixed-range assertion to a symbolic quantified fact. They also check reordered requirements, a minimum-index search, slice copying, four and 24 consecutive swaps and a three-way conditional swap.
- **Control flow.** The probes bind a local increment to 1 and add it to a counter. They cover 10×10 nested loops, equivalent `for` and `while` loops, added invariants, decreases and assertions, guarded breaks, adjacent accesses, two pushes per iteration and a vector update at a branch join. Ten pairs of pushes establish length 20 and value 9 at index 19.
- **Stored values.** The probes distinguish the lookup key from the other fields in a stored record. They read a previous value after replacement and distinguish equal-length strings after a conditional update. A user-defined vector wrapper exposes the first element through its contract.

The erasure check builds the same program with and without ghost declarations, updates and assertions. The complete artifacts were byte-identical for both targets, 37 bytes for WASM32 and 16,840 bytes for macOS ARM64.

## Solver and workspace checks

The [WORD 3.0 dependency check](word3_metrics.py) uses the production dependency graph. All 26 packages are local. The 80 production edges admit a topological ordering. The 30 development-only references are unchanged. Representing test consumers separately also gives an acyclic graph. Collapsing tests into library nodes reproduces a pre-existing cycle from `word-hir` through its development dependency on `word-pkg`, then `word-hash` and back to `word-hir`. All Cargo manifests and the lockfile match `f877699`. The change adds no `#[allow]` attributes or trusted seals.

The optional Z3 checks use Z3 5.5.0. The [arithmetic tests](../crates/word-cli/tests/solver_arithmetic.rs) cover guarded products after a conditional array update and a symbolic sequence write. With `--solver=z3`, the same range policy now applies to the product and its enclosing expression. Each valid assertion proved. Strengthening the comparison to a strict inequality or removing its index guard caused rejection.

[Typed arithmetic tests](../crates/word-verify/src/nonlinear/tests.rs) check negation before simplifying a product with zero. Integer negation uses the operand's width and signedness, including the language's promotion of `u8` to `i64`. [Sequence tests](../crates/word-verify/src/tests_quantified.rs) cover restoring a saved value after a conditional swap, comparing stores on two sides of a nested choice, and observing changes through a direct mutable slice loan.

With seed 2026, the [SMT cross-check](../tools/smt_z3_check.py) agreed with Z3 on all 1,000 queries. There were 596 satisfiable queries, 404 unsatisfiable queries and zero unknowns. All 596 models passed independent evaluation and a pinned-model Z3 check. The [differential run](../tools/diff_fuzz.py) accepted all 100 generated programs. The interpreter, native ARM64 and WASM32 agreed in 200 fast and 200 release comparisons. All 120 altered programs were rejected without parse errors.

| Workspace | Crates | Functions verified | Cache hits | Capability audit |
|---|---:|---:|---:|---|
| `std/word-std` | 10 | 1,356 | 0 | CLEAN |
| `std/word-ui` | 3 | 152 | 0 | CLEAN |
| `std/word-pal` | 1 | 49 | 0 | CLEAN |

The 11 `examples/*_test.word` files ran 63 tests in release mode. `scoped_workers.word` registered zero tests. Running its entry point separately printed `153` and `15` on successive lines. Both UI asset checks matched their fresh builds. Web smoke tests passed for all six presets. The native host returned 42 in its self-check, produced seven drawing commands and passed the Metal pixel checks.

The final local workspace run passed **2,919 Rust tests** with zero failures, ignored tests or filtered tests across 132 result groups. Formatting, whitespace, Clippy with warnings denied, the frozen release build, the benchmark input check and all 35 Python tests passed. All 25 WORD 3.0 metric suites passed with 575 observations across 1,090 commands. All suite reports identify the candidate executable above. The coordinator's independent six-gate review remains separate.

## Reproduction

Run from the repository root. The first build prepares a reference compiler for the paired run. The recorded comparison used a saved release compiler from the clean reference and a standard library checked byte-for-byte against all 28 tracked reference files. The second build restores the candidate binaries at the shared target path.

```sh
set -eu
export HSTN_CARGO="$(rustup which cargo)"
export CARGO_TARGET_DIR=/Users/207studio/.cache/cargo-target-word
export RUSTFLAGS="-D warnings"
export CARGO_BUILD_JOBS=2
export PYTHONDONTWRITEBYTECODE=1
repo="$PWD"
out="$(mktemp -d)"
guard=/Users/207studio/dev/fstack/bin/fstack
wordc="$CARGO_TARGET_DIR/release/wordc"
mkdir "$out/base"
git archive f877699 | tar -x -C "$out/base"
"$guard" guard run --repo "$repo" --cwd "$out/base" -- \
  hstn cargo build --frozen --release --bin wordc --bin smt_oracle
cp "$wordc" "$out/wordc-base"
hstn cargo build --frozen --release --bin wordc --bin smt_oracle
python3 bench/wave_b1/matchers.py
"$guard" guard run --repo "$repo" --cwd "$out/base" -- \
  python3 "$repo/bench/wave_b1/run.py" \
  --wordc "$out/wordc-base" --std "$out/base/std/word-std" \
  --wordc "$wordc" --std "$repo/std/word-std" \
  --trials 7 --scratch "$out" --output "$out/sweep.json"
python3 bench/wave_b1/run.py --wordc "$wordc" --std std/word-std \
  --mode verify --all-sizes --trials 5 --scratch "$out" --output "$out/dense.json"
python3 bench/wave_b1/contracts.py --wordc "$wordc" --std std/word-std \
  --scratch "$out" --mutate-std --erasure
```

For a candidate-only run, use the candidate build and omit the first compiler and library pair. Each JSON report includes the compiler digest, warmup, individual samples, summary statistics, diagnostics and error count.

## Known Limitations

- Raw storage and the declared abstract contents are connected by explicit trusted contracts. Changing the implementation while preserving caller proofs does not verify the raw storage algorithm. The runtime checks above exercise unique inserts and successful lookups. They do not cover every collision pattern or workload.
- The verifier has finite work budgets. A rejected assertion can have an unconfirmed model or require a stronger invariant. A rejected negative control alone does not establish a reachable counterexample. The monotonicity checks cover the listed transformations.
- In supplemental checks, one permutation comparison with possibly overlapping symbolic indices exhausted the built-in solver budget. Z3 also returned satisfiable models that the verifier could not replay for a false assertion quantified over 8,192 integers and two strict inequalities on squared array elements. These four assertions were rejected with `E_PROOF_UNKNOWN`. None of the Wave B1 array sweep controls needed this outcome.
- Repeated nonlinear expressions can generate many external solver calls. A separate guarded assertion repeating `x * x / x == x` 16 times on a selected `i32` sequence element proved with 340 Z3 queries. One uncached run during testing took 6.474 seconds of verifier time. This diagnostic run used `--solver=z3`. The array timing tables use the default solver.
- Exact slice updates are tracked for direct mutable borrows of a named scalar slice. Other potential aliases can lose element information at a write or call. The selected array lengths and key distributions cover finite ranges.
- Direct `same_value(actual, Option::Some(expected))` assertions on record-carrying enums (such as `Option<String>` returned from `HashMap.get`) currently require unpacking via `match` before applying `same_value` to the inner record payload.
- Wave B2 language work includes owned-field moves and destructuring, `take` and `replace`, borrowed matches on `Option<Box<T>>`, storable function values, runtime string equality, nested vector indexing, `while let`, compound multiplication and richer patterns.
- Wave B2 library work includes option helpers, string-vector sorting, scoped worker return and detach behavior, and structural termination over vectors of recursive children. Zero-copy JSON parsing and detection of presorted runs in introsort remain separate performance work.
