# WORD 3.0.0-alpha · Stage 9.9 benchmarks

On Apple M4, median time for 400³ matrix multiplication with owned vectors went from **328.648 ms** to **52.962 ms**. Sorting three million signed integers took **69.014 ms** with `sort` and **79.872 ms** with the inlined comparator. All 400 timing processes returned the expected results.

## Kernel time in milliseconds

Each time is the median [minimum, maximum] over 15 measured rounds. Speedup divides the previous WORD median by the Stage 9.9 median. The last column counts rounds with a lower time for Stage 9.9.

| Workload | Previous WORD | Stage 9.9 | Speedup | Faster rounds |
| --- | ---: | ---: | ---: | ---: |
| Owned vectors | 328.648000 [308.107000, 459.744000] | 52.962000 [50.032000, 56.106000] | 6.205× | 15/15 |
| Borrowed vectors | 76.928000 [73.151000, 101.197000] | 75.451000 [70.872000, 102.583000] | 1.020× | 13/15 |
| Borrowed slices | 56.176000 [52.790000, 66.333000] | 53.936000 [50.207000, 104.031000] | 1.042× | 11/15 |
| `Vec<i64>.sort()` | 557.820000 [543.475000, 708.672000] | 69.014000 [67.933000, 83.920000] | 8.083× | 15/15 |
| `Vec<i64>.sort_by(cmp_i64)` | 636.437000 [609.990000, 908.127000] | 79.872000 [77.599000, 109.871000] | 7.968× | 15/15 |

The owned matrix loop stayed inside the 50–65 ms target in all 15 rounds. The direct integer sort finished below 100 ms in all 15. The comparator path finished below 100 ms in 14 rounds and reached 109.871 ms once. Both sorts beat their baselines in every pair.

## Four standard kernels

| Kernel | Previous WORD | Stage 9.9 | Blood 0.0.22 | clang -O2 |
| --- | ---: | ---: | ---: | ---: |
| `sum` | 115.612000 [107.757000, 151.596000] | 114.275000 [107.817000, 117.973000] | 155.693625 [145.609542, 186.367875] | 154.835000 [145.528000, 160.819000] |
| `bsearch` | 101.170000 [83.792000, 295.508000] | 102.816000 [82.894000, 125.447000] | 125.728833 [97.257541, 137.862708] | 104.800000 [83.354000, 162.107000] |
| `collections` | 7.373000 [6.442000, 8.739000] | 7.440000 [6.720000, 8.676000] | 12.375334 [11.658375, 12.828208] | 51.466000 [48.344000, 56.026000] |
| `hash_churn` | 10.483000 [8.982000, 12.116000] | 9.713000 [9.370000, 10.709000] | 15.395834 [14.083708, 18.090791] | 6.624000 [6.237000, 8.139000] |

Ratios below divide the Stage 9.9 median by the peer median. Values below 1 favor WORD. Counts are paired wins across the 15 rounds.

| Kernel | Checksum | Change vs previous | WORD / Blood | WORD / clang | Wins vs Blood | Wins vs clang |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `sum` | `379213923212553708` | -1.2% | 0.734× | 0.738× | 15/15 | 15/15 |
| `bsearch` | `311071555929346233` | +1.6% | 0.818× | 0.981× | 15/15 | 10/15 |
| `collections` | `-3404350292748359104` | +0.9% | 0.601× | 0.145× | 15/15 | 15/15 |
| `hash_churn` | `-4012820092227209216` | -7.3% | 0.631× | 1.466× | 15/15 | 0/15 |

The default C `collections` build uses the four-vector map in `std_mirror.h`. With `-DWORD_BENCH_COMPACT_MAP`, clang took **6.001000 [5.459000, 7.334000] ms**. WORD / compact C was 1.240× with 2/15 rounds in favor of WORD. The compact layout is a closer comparison. The C `hash_churn` source already uses `compact_map.h`.

WORD had a lower kernel time than Blood in all 60 pairs. Against clang, WORD led in `sum` and the default `collections` build. The `bsearch` medians differed by 1.9% and the ranges overlapped. The `hash_churn` median was 46.6% higher for WORD, with clang faster in all 15 pairs.

The four standard WORD kernels changed by −7.3% to +1.6% compared with the baseline. Their ranges overlap. Across the entire timing experiment 21 of 27 workload and build combinations had a range wider than 20% of the median. All observations are retained, including the 295.508 ms baseline search. Treat differences within the spread as inconclusive.

## Process time and counters

Process times below are medians in milliseconds. The shares measure how much of each run was spent in its timed loop. The counts are median instructions retired by the full process, including setup and checks. Each helper share uses the common process duration. Its instruction count and code size apply to both helpers together.

| Process | Previous ms | Stage 9.9 ms | Previous share | Stage 9.9 share |
| --- | ---: | ---: | ---: | ---: |
| Owned vectors | 332.482375 | 56.412542 | 98.9% | 93.5% |
| Vector + slice helpers | 137.819958 | 132.902666 | 56.5% + 40.5% | 56.7% + 40.4% |
| `Vec<i64>.sort()` | 570.288625 | 81.241042 | 97.9% | 85.3% |
| `Vec<i64>.sort_by(cmp_i64)` | 651.325833 | 91.580792 | 98.1% | 87.2% |
| `sum` | 118.286084 | 117.173625 | 97.7% | 97.6% |
| `bsearch` | 105.723708 | 107.930375 | 95.1% | 95.4% |
| `collections` | 10.441042 | 10.677083 | 72.1% | 72.8% |
| `hash_churn` | 13.184875 | 12.875166 | 78.5% | 78.9% |

| Process | Previous instructions | Stage 9.9 instructions | Change | Previous text bytes | Stage 9.9 text bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Owned vectors | 3,691,889,220 | 767,246,217 | -79.2% | 3,980 | 3,680 |
| Vector + slice helpers | 2,050,340,023 | 1,792,952,567 | -12.6% | 4,316 | 4,264 |
| `Vec<i64>.sort()` | 5,456,957,448 | 1,586,104,970 | -70.9% | 2,248 | 4,064 |
| `Vec<i64>.sort_by(cmp_i64)` | 5,651,108,243 | 2,113,921,148 | -62.6% | 2,984 | 4,360 |
| `sum` | 987,708,861 | 987,937,097 | +0.02% | 916 | 916 |
| `bsearch` | 314,272,081 | 314,141,811 | -0.04% | 1,536 | 1,516 |
| `collections` | 161,261,518 | 161,919,252 | +0.4% | 4,168 | 4,192 |
| `hash_churn` | 245,814,168 | 241,728,020 | -1.7% | 5,560 | 5,700 |

The owning kernel performed 2.42 billion floating-point operations per second on one thread. The process speedup was 5.894×. The direct integer sort handled 43.47 million elements per second. Its process speedup was 7.020×. Generating the input and checking the result are outside the sort timer.

## What was measured

The baseline pairs the compiler and standard library from `1ce37bc7abf8ed130fffc179cdd1ba20a3ed5606`. The candidate pairs both from the uncommitted Stage 9.9 tree. This measures the combined change, including the choice of sorting algorithm. Each pair compiled the same WORD sources with `--target=macos-arm64 --release --no-cache --jobs=2`.

The four original kernel sources are unchanged. The optimized input check varied the opaque runtime inputs and compared the normalized IR. The measured runs used these inputs.

| Kernel | Input |
| --- | --- |
| `sum` | Seed 12345, 150,000,000 iterations |
| `bsearch` | 1,048,576 entries, seed 12345, 1,500,000 queries |
| `collections` | 200,000 entries, 16 rounds |
| `hash_churn` | 200,000 entries, 4 rounds |

Each of 25 executables ran once to warm up, then 15 times. The harness rotates the order by seven positions and reverses it on odd rounds. All 400 processes exited successfully. The [timing data](stage99_samples.csv) include round zero. The tables exclude only that round. Each helper process reports two kernel intervals, hence 432 rows across the 16 rounds. The [counter data](stage99_counters.csv) come from a separate rotation of the 16 WORD executables with one warmup and five measured rounds. They include the executable digests and Mach-O `__text` sizes. The executable hashes were checked before and after sampling.

The internal timers exclude process startup. Matrix times are integer microseconds converted to nanoseconds in the CSV. Sorting and the other kernels report nanoseconds. The harness measures process time from launch through output collection. This includes construction, result checks and teardown. The two matrix helpers share a process and report the same process duration. Each percentage is the median of the per-run kernel time divided by that run's process time.

## Matrix multiplication

The [owning program](stage99/matmul400.word) constructs all three vectors inside `main`. The [helper program](stage99/matvecfn.word) passes them to separate functions with borrowed vectors or slices for the two inputs. All three paths evaluate 64 million products and 64 million additions in the same loop order. Initialization is outside the timer. The input generators differ. The helper runs the vector loop before the slice loop in each process.

The timed programs read cell 777 after each interval. It must be `3000.0` for the owning version and `27000.0` for both helpers. The helper resets this cell to `-1.0` before the second interval. Separate control builds reset all 160,000 output cells before each multiplication and check every cell, first with the timed inputs and then with distinct rows and columns. For the varied inputs, `A[r,k] = r+k` and `B[k,c] = k+2c`. The check uses the independent expression `r*(79800+800*c) + 21253400 + 159600*c`.

The baseline `main` had 19 stack-slot address instructions. Stage 9.9 reduced this count to 9. Both borrowed helper bodies had zero in both builds. These static counts describe IR materialization, independent of machine-level spills.

The baseline optimized IR retained two `Vec.get` calls per inner iteration of the owning program. Its borrowed helper had none in the loop. On ARM64 the owning loop called the getter twice, loaded and stored the running sum, and wrote back the counter on every iteration. This is 128 million getter calls for the full product.

The optimizer now prioritizes small callees at deeper loop sites and accounts for the expansion cost of calls inside a candidate. Slot analysis keeps potentially affected reads after indexed stores conservative while allowing unrelated earlier loop values to stay in registers. ARM64 uses scaled floating-point loads. The x64 allocator can use two additional integer registers in functions without bulk memory operations.

In the candidate owning loop, `otool -tv` shows four scaled double loads, two multiplies and two ordered additions per pair of iterations. There are no calls or stores in that loop. The source order of accumulation is preserved. Disassembly of the Linux x64 object also showed four scaled loads, no getter calls and no frame spills in the paired inner loop. The x64 observation is from generated code only.

### Effect of observing the helper result

The extra cell reads and reset in the helper program occur outside the timers. They affect inlining in both builds. The original timing-only caller inlined `mul` and processed two products per loop iteration. The caller that checks cell 777 keeps `mul` as a separate function with one product per iteration and reloads the two buffer pointers. The table uses the checked version for both compilers. The owning program keeps its original result read.

A separate [helper control](stage99_helper_control.csv) compared both callers after the main experiment. Each build ran once for warmup and 15 more times. The four builds ran in alternating order with the two pairs swapped every two rounds. Times below use the same median [minimum, maximum] convention. Process time includes `/usr/bin/time -l`. The timing-only programs print the two durations and have no per-run result check. Disassembly shows the floating-point loops in both, and their binaries matched the retained timing-only builds byte for byte. The main comparison above uses only programs with checked outputs.

| Helper build | Borrowed vector ms | Slice ms | Process ms | Kernel shares | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Timing only, previous | 54.967 [54.143, 63.039] | 54.924 [53.883, 58.417] | 116.210 | 47.7% + 47.7% | 1,761,312,973 |
| Timing only, Stage 9.9 | 52.037 [51.067, 56.368] | 52.225 [51.502, 60.251] | 109.398 | 47.5% + 48.0% | 1,504,380,391 |
| Checked, previous | 77.034 [74.946, 81.041] | 55.026 [54.269, 57.542] | 137.447 | 56.1% + 39.9% | 2,049,863,508 |
| Checked, Stage 9.9 | 74.576 [73.525, 78.234] | 52.465 [51.671, 53.100] | 132.658 | 56.5% + 39.6% | 1,793,394,026 |

The timing-only vector helper reproduces the earlier 52–57 ms observation. The checked owning program's 52.962 ms median is within the timing-only helper's 51.067–56.368 ms range. The checked vector helper is still sensitive to caller size. Its 74.576 ms control median and the 75.451 ms main-experiment median both reflect that limitation.

## Sorting

[The input generator](stage99/sort3m.word) uses seed 12345 and a 64-bit wrapping linear congruential sequence. The timer covers only the sort of three million signed integers. Each execution checks the length, scans for inversions and computes a wrapping, order-sensitive checksum with multiplier 31. The expected value is `2201076134850825328`, independently reproduced with Python's signed integer sort. The comparator program is generated by changing only the sort call to `xs.sort_by(|a, b| cmp_i64(a, b))`.

The baseline integer sort used decreasing gaps followed by insertion sort. Its comparator path used heapsort. Both new paths choose a median-of-three pivot and use insertion sort for ranges of at most 16 elements. After `2 × floor(log₂(n))` partitions along any path, they switch to heapsort. The maximum depth is 56 for the vector length limit. A 57-entry stack holds pending subranges. Each split removes at least one element. Depth-limited partitioning plus heapsort bounds the worst-case work by `O(n log n)` for constant-time total-order comparisons.

The comparator path skips the already partitioned prefix so the two indices passed to `vec_swap` are distinct. The release IR of the comparator benchmark has no calls to `cmp_i64`, the closure, `vec_swap` or `rawbuf_swap`.

The signed and unsigned integer APIs prove adjacent order and `perm` against the original vector. They also preserve length and capacity bounds. The partition and heap steps preserve the permutation, then a final insertion pass completes the short runs and establishes the order contract. The comparator API proves bounds, length and capacity obligations. Its ordering depends on the supplied comparator. The [regression tests](../examples/intro_sort_test.word) cover duplicate keys, signed and unsigned limits, descending order and owned strings. Omitting the generic heap fallback in a separate control build made the 4,096-element rising-and-falling sequence fail.

## Correctness checks

- `wordc ws verify` and `wordc ws audit` passed on the standard library, UI and PAL workspaces. The existing `std-alloc` seal for `raw_mem` remains the only seal.
- Signed and unsigned [client contracts](../examples/intro_sort_test.word) checked order, length, capacity and permutation after `sort`. The verifier rejected separate controls that skipped sorting or inserted an extra element.
- A separate native comparison checked all elements against Python's sorted sequence for direct, ascending comparator and descending comparator sorts. It covered 31,713 sorts and 15,049,629 elements, including the full three-million-element input on each path.
- The [inlining tests](../crates/word-ir-opt/src/tests_inline.rs) exercise the growth budget and late indexed writes. The [strided load fixture](../crates/word-codegen-x64/tests/fixtures/strided.word) checks that the dot product retains its accumulator and live indices.

### Stage 9.9 regression coverage

The final workspace run reported 2,589 Rust tests passed, zero failures and zero ignored tests. The eight new CLI integration suites account for 73 tests. All 62 WORD tests across 11 example files passed in release mode. The 33 Python metrics tests and seven additional loop and workload tests passed.

| Area | Checks |
| --- | --- |
| Input, files, sockets and processes | [Host integration](../crates/word-cli/tests/runtime_surface.rs) checks pipes, buffer boundaries, file metadata, seek, directory growth, removal, arguments, environment lookup, current directory, readiness and TCP buffer reuse. |
| Allocation and trust | [Growth](../examples/alloc_test.word), [forced allocation failure](../crates/word-cli/tests/fixtures/fallible_growth.word) and [trap reachability](../crates/word-cli/tests/trap_reachability.rs) cover retry, preserved data, drop counts, implicit cleanup and cache hits. |
| JSON, numerics and time | [Scalar extraction](../examples/json_test.word), [SplitMix64](../examples/rng_test.word) and [numeric intrinsics](../crates/word-cli/tests/numeric_intrinsics.rs) cover type checks, limits, rounding, reproducible streams and hardware operations. Host tests also check sleep effects and target support. |
| Syntax and evaluation order | [Patterns and compound writes](../crates/word-cli/tests/daily_patterns.rs), [vector indexing](../crates/word-cli/tests/vec_index.rs) and [struct equality](../crates/word-cli/tests/struct_equality.rs) check single evaluation, guards, exhaustiveness, bounds, arithmetic and field comparisons. |
| Callbacks and loans | [Function items](../crates/word-cli/tests/function_items.rs) and [last use](../crates/word-cli/tests/last_use.rs) cover static callback signatures, ownership, effects, reborrows, captures and loop back edges. The indexing tests include a value-returning callback reading the vector being updated. |
| Threads | [Scoped workers](../examples/scoped_workers.word) joins one worker explicitly and the rest when the vector drops. Native and interpreter totals were 153 and 15 on ordinary and early return. The interpreter reported zero live heap blocks. |

The 25 WORD metrics suites passed with the same release compiler. Z3 5.5.0 checked 1,000 queries with seed 2026. Differential testing at the same seed accepted all 100 generated cases, found zero mismatches across the interpreter, macOS ARM64 and WASM32, and rejected all 120 mutations.

The library matrix covered eight targets. Linux x64, Linux ARM64 and Windows x64 each produced 11 cross-compiled programs. Native execution on these three targets remains for CI. The Rust test count includes platform-specific tests that return early when their execution environment is unavailable.

## Host and toolchains

Sampled 2026-12-27T06:18:32Z to 2026-12-27T06:19:30Z on an Apple M4 with 10 CPU cores and 16 GiB of memory, macOS 27.2.1 arm64 (26B131). The one-minute system load went from 13.26 to 8.77. The C compiler was Apple clang 21.0.0 (clang-2100.5.3.3) with `-O2 -Wall -Wextra -Werror`. The Blood builds used `vein blood build --release` with `blood 0.0.22 (#609f4152, store vintage #97d9c993)`. Peer timings cover only the four standard kernels.

| Compiler | SHA-256 |
| --- | ---: |
| Previous WORD | `8616549fc04fde47d5178c961b5c730267f1150b2aa632850e9a39faf23ce032` |
| Stage 9.9 | `801f80d4a4fa07236d8217e25168b539ba4ed3c0de02df6fa0fd2ccefdb2888a` |

## Reproduction

Run from the repository root on the measured platform with the same toolchains. The explicit target gives the baseline compiler a separate output path. The guard isolates the archived sources. The measurement harness always reads the current benchmark inputs.

```bash
set -eu
export HSTN_CARGO="$(rustup which cargo)"
export CARGO_TARGET_DIR=/Users/207studio/.cache/cargo-target-word
export RUSTFLAGS="-D warnings"
export CARGO_BUILD_JOBS=2
export PYTHONDONTWRITEBYTECODE=1
base=1ce37bc7abf8ed130fffc179cdd1ba20a3ed5606
out="$(mktemp -d)"
mkdir "$out/src"
git archive "$base" Cargo.toml Cargo.lock crates std/word-std | tar -x -C "$out/src"
guard=(/Users/207studio/dev/fstack/bin/fstack guard run --repo "$PWD" --cwd "$out/src" --)
"${guard[@]}" hstn cargo build --frozen --release --target=aarch64-apple-darwin --bin wordc
before="$CARGO_TARGET_DIR/aarch64-apple-darwin/release/wordc"
after="$CARGO_TARGET_DIR/release/wordc"
hstn cargo build --frozen --release --bin wordc --bin smt_oracle
"${guard[@]}" python3 "$PWD/bench/run_stage99.py" build --wordc "$before" \
  --std "$out/src/std/word-std" --out "$out/before"
python3 bench/run_stage99.py build --wordc "$after" --std std/word-std --peers --out "$out/after"
python3 bench/run_bench.py --wordc "$after" --check-inputs
python3 bench/run_stage99.py sample --before "$out/before" --after "$out/after" \
  --peers "$out/after" --runs 15 --csv "$out/stage99_samples.csv"
python3 bench/run_stage99.py counters --before "$out/before" --after "$out/after" \
  --runs 5 --csv "$out/stage99_counters.csv"
"$after" ir bench/stage99/matmul400.word --target=macos-arm64 --std=std/word-std
"$after" ir "$out/after/sort_by3m.word" --target=macos-arm64 --std=std/word-std
otool -tv "$out/before/matmul400"
otool -tv "$out/after/matmul400"
```

For the optional helper control, remove both `io.println(c.get(777));` statements and the `c.set(777, -1.0);` reset from a copy of `stage99/matvecfn.word`. Keep the source and executable names unchanged within separate output directories. Build it once with each compiler and its matching standard library, using the same flags as the primary run. Use `/usr/bin/time -l` for all four variants. The control CSV records the exact execution order and digests.
