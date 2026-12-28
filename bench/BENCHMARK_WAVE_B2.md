# WORD 3.0 Wave B2 + Seal measurements

On 28 December 2026 (KST), Wave B2 + Seal delivered the ownership surface (owned struct field moves, struct destructuring with field-level drop flags, `replace`/`swap`, borrowed `view` `Option<Box<T>>` matches), first-class storable `fn(A) -> B` values, everyday syntax (`String == String`, `g[i][j]`, `Option` helpers, `Vec<String>.sort()`, `while let`, `*=`, nested and range patterns), typed `ScopedThread` return values (`std-scoped`) and bounded `WorkerPool` (`std-sync`), general ADT subterm-order termination (including `Vec<Child>` traversal and owned `box_into` unwrapping), zero-copy `std_json` cursor parsing, adaptive run detection in `Vec.sort`, and root-cause fixes for all five independent cold-evaluation findings.

## Measurement setup

Wave B1 at `c288b0c` is the reference (`wordc` SHA-256 `66e6d0f76bf325296d73e58af28994530d228abde14e7e07e76dbae55a198941`). Wave B2 + Seal is the candidate (`wordc` SHA-256 `ac7fd8c9bbf05207cb416cf46861b1867b496f54f23638752aa6e80f0cab41c2`). Both are native macOS ARM64 release builds on Apple M4 (16 GiB RAM, macOS 27.2.1, Python 3.15.1).

Paired runs alternate B1 and B2 across five trials (`bench/wave_b2/run.py --trials 5`) and three verification trials (`bench/wave_b2/verify.py --trials 3 --cold 1 --timeout 30`). Tables report median kernel milliseconds with `[min–max]` ranges. Note that these paired runs executed on a shared host with concurrent background load, which widens upper-tail spread; clean-slate isolated spot-checks on the frozen snapshot are noted alongside where helpful. Every runtime run validates output ordering and exact 64-bit checksums.

## JSONL streaming parse (`std_json` vs CPython `json.loads`)

All four variants (`B1` `std_json::parse`, `B2` `std_json::parse`, `B2` reusable zero-copy `cursor`, and `CPython` `json.loads`) parsed identical deterministic JSONL datasets and matched exact checksums on all nine `(bytes, lines)` rows (`5772363880000`, `34365776414000`, `219977185498000`).

| Line size | Lines | B1 `parse` (ms) | B2 `parse` (ms) | B2 `cursor` (ms) | CPython `json.loads` (ms) | `cursor` vs CPython |
|---:|---:|---:|---:|---:|---:|---:|
| 50 B | 10,000 | 25.57 [23.54–37.78] | 11.85 [7.20–17.92] | **4.00** [2.99–7.68] | 13.05 [7.81–20.18] | **3.26× faster** |
| 50 B | 50,000 | 129.92 [95.67–239.71] | 68.06 [46.55–77.17] | **25.75** [20.70–34.94] | 77.08 [71.53–141.35] | **2.99× faster** |
| 50 B | 200,000 | 937.10 [468.48–1453.68] | 373.26 [295.52–484.21] | **113.81** [69.58–194.86] | 550.25 [285.35–654.53] | **4.83× faster** |
| 256 B | 10,000 | 37.93 [28.35–47.82] | 18.02 [11.28–23.05] | **14.13** [10.30–14.33] | 15.18 [9.91–16.55] | **1.07× faster** |
| 256 B | 50,000 | 390.22 [226.72–517.51] | 96.19 [92.63–100.89] | **52.43** [43.61–64.01] | 103.11 [69.92–122.17] | **1.97× faster** |
| 256 B | 200,000 | 1,134.13 [1,091.98–1,716.60] | 400.69 [371.18–665.23] | **275.35** [166.76–313.21] | 785.31 [680.94–909.17] | **2.85× faster** |
| 512 B | 10,000 | 96.93 [71.45–202.37] | 35.33 [25.95–38.38] | **22.42** [15.53–25.05] | 24.60 [18.81–27.85] | **1.10× faster** |
| 512 B | 50,000 | 588.46 [506.63–960.15] | 221.06 [168.64–250.92] | **132.60** [80.23–154.57] | 183.62 [136.68–285.76] | **1.38× faster** |
| 512 B | 200,000 | 2,722.95 [1,394.14–5,938.42] | 1,513.83 [1,163.14–2,067.91] | **649.17** [410.06–1,160.98] | 1,146.33 [689.34–1,763.54] | **1.77× faster** |

In the independent clean-slate snapshot run (11 trials), 50 B × 50,000 lines measured **23.53 ms** (WORD) vs **99.43 ms** (CPython, 4.23× faster), and 256 B × 50,000 lines measured **79.69 ms** vs **193.04 ms** (2.42× faster).

## Adaptive `Vec<i64>.sort()` across 7 distributions and `Vec<String>.sort()`

Natural ascending/descending run detection in `std-collections` preserves 3-way partitioning on duplicates while eliminating the presorted/reverse-sorted cliff.

| Distribution | Elements | B1 median (ms) | B2 median (ms) | Speedup (B1/B2) |
|---|---:|---:|---:|---:|
| `already_sorted` | 100,000 | 2.63 [1.79–4.30] | **0.12** [0.12–0.29] | **22.5×** |
| `already_sorted` | 500,000 | 18.69 [7.68–40.62] | **0.87** [0.58–1.51] | **21.4×** |
| `already_sorted` | 3,000,000 | 217.55 [121.74–347.87] | **9.09** [3.66–69.81] | **23.9×** |
| `reverse_sorted` | 100,000 | 5.16 [1.83–11.66] | **0.15** [0.15–0.35] | **34.2×** |
| `reverse_sorted` | 500,000 | 56.34 [12.85–80.00] | **1.67** [0.76–2.02] | **33.7×** |
| `reverse_sorted` | 3,000,000 | 180.09 [116.31–330.47] | **9.72** [5.82–15.96] | **18.5×** |
| `nearly_sorted` | 100,000 | 1.57 [1.38–3.12] | **0.81** [0.42–2.24] | **1.93×** |
| `nearly_sorted` | 500,000 | 26.16 [13.02–60.17] | **3.28** [2.37–5.41] | **7.97×** |
| `nearly_sorted` | 3,000,000 | 235.43 [127.48–384.89] | **36.86** [22.20–63.79] | **6.39×** |
| `all_equal` | 3,000,000 | 16.02 [7.78–19.38] | **12.97** [8.16–82.17] | **1.24×** |
| `pipe_organ` | 3,000,000 | 338.69 [182.90–600.22] | **266.02** [198.34–569.93] | **1.27×** |
| `random` | 3,000,000 | 239.59 [199.86–441.26] | 249.05 [110.46–403.28] | 0.96× (parity) |
| `dup_1000` | 3,000,000 | 61.16 [49.83–161.62] | 81.37 [65.93–142.06] | 0.75× (noisy host) |

In the clean-slate 1,000,000-element sweep, B2 measured: `already_sorted` **2.84 ms**, `reverse_sorted` **1.76 ms**, `all_equal` **1.28 ms**, `nearly_sorted` **6.19 ms**, `dup_1000` **11.49 ms**, `random` **29.29 ms**, and `pipe_organ` **39.44 ms**. For `Vec<String>.sort()`, paired permuted runs measured **26.14 ms** (100k, vs B1 27.12 ms) and **422.88 ms** (500k, vs B1 409.26 ms); clean-slate 10k/50k runs measured **1.72 ms** and **7.95 ms**.

## Cold-evaluation fixes (Items 1–5) & cache mode reuse

Paired verification measurements (`bench/wave_b2/verify.py`, 30 s timeout per run, warm stdlib cache for user-code timing; cold `--no-cache` reported separately):

| Probe | Wave B1 (`c288b0c`) | Wave B2 + Seal | Notes |
|---|---|---|---|
| `bis_show` (recursive + `inout` + 2-arm `match`) | **TIMEOUT (>30 s)** | **PROVEN** `275–694 ms` | Eliminated `4^k` `Flow::apply_kills` blowup via `canonicalize_fresh` |
| `expr.word` (200-LOC recursive AST parser/printer) | **TIMEOUT (>30 s)** | **PROVEN** `2.17–3.68 s` | Was >1,500 s; verified cleanly with deterministic work budgets |
| `bis_fold` (owned recursive `box_into` fold) | REJECTED (false UAF) | **PROVEN** `1.44–3.10 s` | Also verified `owned_dec.word` with `dec e` and `live_heap_blocks=0` |
| `sibling_descent` (2nd recursive call / `?` `dec e`) | REJECTED | **PROVEN** `486–681 ms` | Preserves ADT subterm facts across `?` and sibling calls |
| `conditional` (conditional `Box` move + auto-drop) | REJECTED (false UAF) | **PROVEN** `249–486 ms` | Field/conditional drop flags aligned with `word-ir-lower` |
| `derived` (`wrapping_add` provenance after free) | PROVEN (missed) | **REJECTED** `1.0–2.1 ms` | Conservative provenance propagation across numeric/bitcast builtins |
| `shared` (aliased `helper(p, p)` free+load) | PROVEN (missed) | **REJECTED** `1.7–3.5 ms` | Call-site origin-disjointness check (single-file + cross-crate) |
| `distinct` (distinct `helper(p1, p2)`) | PROVEN `2.1–3.1 ms` | **PROVEN** `1.4–3.8 ms` | Non-aliasing handles continue to pass cleanly |
| `parent` (non-decreasing recursive control) | REJECTED | **REJECTED** | Negative soundness control preserved |

### One-way strict proof cache reuse (`switch` across modes)

| Mode after strict cold verify | Wave B1 hits / time | Wave B2 hits / time |
|---|---|---|
| Strict warm | 1,029 / `0.23–0.71 s` | **1,367 / `0.42–1.43 s`** |
| `--solver=z3` | 0 / `12.1–38.2 s` | **1,367 / `0.39–1.00 s`** |
| `--runtime-checks` | 0 / `8.9–37.8 s` | **1,367 / `0.37–0.57 s`** |
| `--solver=z3 --runtime-checks` | 0 / `13.7–18.8 s` | **1,367 / `0.45–1.54 s`** |

Strict default mode never reads `--solver=z3` or `--runtime-checks` cache entries (verified by direct reverse-direction rejection in `runtime_guards.rs`, `proof_options.rs`, and the clean-slate verifier).

## Standard library matcher ratchet & workspace verification

- `python3 bench/wave_b1/matchers.py`: **0** production std-library recognition references across **109** production Rust files in `crates/word-verify*` (`crate=0, qualified=0, function=0, type=0`).
- Workspaces: `std/word-std` (**11 crates, 2,089 functions, 0 `W_UNVERIFIED_GENERIC` warnings, CLEAN**), `std/word-ui` (3 crates, 157 functions, CLEAN), `std/word-pal` (1 crate, 49 functions, CLEAN).
- `bench/wave_b2/thread_stress.py --requests 200`: fixed-size HTTP `WorkerPool` passed all 200 requests cleanly.
- Clean-slate independent 6-gate verifier v2 on frozen read-only snapshot (`ac7fd8c9...`): **`VERDICT: PASS`** (all 6 gates passed, 0 P0/P1 defects, 100% negative controls rejected, mutated `std_mut` 1,997/1,997 functions verified with 0 warnings).

## Wave B2-Hardening Addendum

Following Wave B2 + Seal, an additional hardening pass (`wordc` SHA-256 `ad3e17a243a64dfc6396263824d371d46da0233d038ed1fffbcf3914cf37f89c`) addressed all five findings from the three-model independent cold evaluation (13/13 repros resolved):

| Area | Before Hardening | After Hardening | Verification |
|---|---|---|---|
| `Eq`/`Hash` interface contract laws | Constant-false / non-semantic `Eq` impls accepted | Rejected (`E_POSTCOND_FAIL: ens (ret == same_key(self, other))`, `E_IFACE_LISKOV_ENS`) | `eq_const_false`, `eq_i32_false`, `eq_true`, `eq_le`, `projection_wrong` rejected; valid `Eq`/`Hash` proven |
| Single-function verification cliff | `everyday3_mono` 321.6 s CPU / 722 s wall; `everyday2_errs` 168 s CPU; `seq3` `E_LOOP_NO_PROGRESS` | `everyday3_mono` **8.12 s** cold-user / **0.75 s** warm (`853/853` cached); `everyday2_errs` **0.61 s** (~275×); `seq3` **0.40 s**; `split6` **0.64 s** | All 4 repros + unit regression tests pass |
| Proof cache UX (4 fixes) | Alternating files evicted cache; relative `WORD_CACHE_DIR` failed; `run --interp` missed cache (~22 s); no bundled std cache layer | Alternating `e3_1` (858) → `hello` (138) → `e3_2` (**858**, 0 evictions); relative `WORD_CACHE_DIR` resolved via `std::path::absolute`; `run --interp` **0.36–0.39 s** (`live_heap_blocks=0`); read-only `<std_root>/.wordcache` fallback layer | All 4 cache behaviors verified |
| Owned struct `String` transfer/clone | False `E_USE_AFTER_FREE` on destructured `Pair` / field clone transfers (`clone_field_j1`, `j3`, `1`) | All 3 **PROVEN**, native `--release` pass, `--interp --leak-check` **`live_heap_blocks=0`** | `raw_mem` UAF negative control still rejected (`E_USE_AFTER_FREE`) |
| Everyday soundness & ergonomics | Wildcard match over-moved; `match` write-back gap; silent missing `z3`; `ghost let` opaque | `wild_reuse` **PROVEN** (0.43 s, moved reuse rejected); `match_write` rejected; `warning[W_SOLVER_UNAVAILABLE]` emitted; `ghost let` unfolds at call site | Positive & negative regressions pass |
| `sparse_sort` `nearly_sorted` stability | Fixed `[i-2, i+2)` window missed 3-element ascending displaced runs (`N=375,000`: 8.44 ms cliff vs 1.62 ms) | Symmetric bounded-pop forward/backward backbone sweep (`N=374,999/375,000/375,001`: **2.48 / 2.55 / 2.26 ms**, 0 cliff) | `sort_runs_test` + 160-case sweep (0 fails) + `word-std` 2,089 fns proven |

## Known Limitations

- Cold `--no-cache` verification of a program that imports `std/word-std` still verifies all reachable standard library functions from scratch (~12–20 s on an idle host, longer under external load); bundling a pre-verified stdlib summary artifact is tracked for Stage 12 / WORD 3.1.
- On 3,000,000-element `Vec<String>.sort()` under heavy shared-host load, B2 showed higher variance (6.15 s vs B1 3.64 s) due to allocator/copy pressure during 3M string moves; 100k–500k runs stayed within parity.
- In `std-scoped`, pairing a typed result slot with its matching worker handle remains a documented caller obligation (`std/word-std/README.md`).
- Full real-world end-to-end apps (streaming JSONL log CLI, concurrent HTTP/1.1 server, verified user B-tree / recursive AST interpreter) and the final honest release audit (`RELEASE_WORD_3_0.md`) are scheduled for Stage 12.
