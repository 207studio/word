# WORD 3.0 Release Proof (`v3.0.0-alpha`)

This document is an honest, evidence-backed release audit of **WORD 3.0** (`wordc 3.0.0-alpha`), built and measured on macOS ARM64 (Apple M4, 16 GiB RAM, macOS 27.2.1, Python 3.15.1) on top of CI-GREEN Wave B2 + Seal + Hardening (`c59abf1`). Every measurement below was observed directly on the release binary recorded under **Build Identity**.

## 1. Build Identity & Compiler Hygiene

| Property | Observed Value |
|---|---|
| Compiler binary (`release/wordc`) SHA-256 | `8ba6da1e2ff581e18517e451a67e82ce113558abaab35adb9c6ea39bcc3371fb` |
| Rust workspace | 26 crates, acyclic dependency DAG, **0 external Rust crate dependencies** |
| Native backends | Self-contained ELF x86_64/ARM64, Mach-O ARM64, PE64 x86_64, WASM32, bare-metal x64 (no LLVM, no C transpiler) |
| Production stdlib matchers in `crates/word-verify*` | **0** across 109 production Rust files (`bench/wave_b1/matchers.py`: `crate=0, qualified=0, function=0, type=0`) |
| Compiler warnings & formatting | `cargo fmt --all -- --check` PASS, `clippy --workspace --all-targets -- -D warnings` **0 warnings**, `wordc fmt --check std/ examples/ bench/stage12/` PASS |
| Trust-boundary hygiene | **0** new `#[allow(...)]`, **0** new `trusted_seals` (sole sealed crate: `std-alloc` for `raw_mem`) |

## 2. Full Trust-Assumption Transparency Ledger

The release measurements below report the combined `trust_assumptions` for each verification. `PROVEN OK` means the ledger is empty. A clean capability audit means the declared budgets and seals were respected. A program using a safe collection API can still depend on `raw_mem` inside `std-alloc`.

The Wave 3.1-C agent JSON adds `user_trust_assumptions` for the input and non-stdlib crates and `std_trust_assumptions` for crates under the selected standard library root. An assumption can appear in both. Check the combined ledger for all proof dependencies and the two lists to locate their origins. An empty user list leaves any standard library assumptions in force.

| Unit / Workspace | Crates | Verified Fns | Cold `--no-cache` Verify | Eliminated Bounds Checks | Capability Audit | Trust Assumptions Reported |
|---|---:|---:|---:|---:|---|---|
| `std/word-std` | 11 | 2,304 | 57.09 s | 1,205 | **CLEAN** (`raw_mem`: `std-alloc` only) | `raw_mem`, `trusted_model`, `diverge`, `stack_bound`, `rt.trap` |
| `std/word-ui` | 3 | 157 | 0.22 s | 44 | **CLEAN** (`raw_mem`: none) | none (`PROVEN OK`) |
| `std/word-pal` | 1 | 49 | 0.09 s | 121 | **CLEAN** (`raw_mem`: none) | none (`PROVEN OK`) |
| `examples/stage12/jsonl_analytics.word` | root + std | 1,498 | 39.14 s (warm: 1,498/1,498 hits) | 716 | CLEAN | `raw_mem`, `trusted_model`, `diverge`, `rt.trap` |
| `examples/stage12/http_server.word` | root + std | 1,330 | 21.55 s (warm: 1,330/1,330 hits) | 733 | CLEAN | `raw_mem`, `trusted_model`, `diverge`, `stack_bound`, `rt.trap` |
| `examples/stage12/verified_btree.word` | root + std | 239 | 12.2 s (warm: 239/239 hits) | 137 | CLEAN | `raw_mem`, `trusted_model`, `diverge`, `stack_bound`, `rt.trap` |
| `examples/stage12/ast_interpreter.word` | root + std | 932 | 7.6 s (warm: 932/932 hits) | 451 | CLEAN | `raw_mem`, `trusted_model`, `diverge`, `stack_bound`, `rt.trap` |

Key trust-boundary guarantees verified in tests and clean-slate audits:
- **One-way strict proof cache**: `--solver=z3` and `--runtime-checks` can reuse strict proof records without adding weakened assumptions, while strict default mode **never** reads `--solver=z3` or `--runtime-checks` cache records (`runtime_guards.rs`, `proof_options.rs`, `seed_cache.rs`).
- **Read-only seeded stdlib cache**: `wordc ws verify --seed-std-cache std/word-std` writes 22 strict library records (570 KB) that user builds consult read-only via `<std_root>/.wordcache` on a miss; mismatched builds, symlinks, out-of-scope app records, or `--runtime-checks` outputs are rejected (`seed_cache.rs`: 8/8 pass).
- **Explicit wrapping arithmetic**: `+%`, `-%`, `*%`, and `+=%` explicitly opt into modular arithmetic (desugaring to `wrapping_*`) while default `+`, `-`, `*`, `+=`, `*=` remain strictly overflow-checked at compile time.

## 3. WORD 3.0 vs Blood 0.0.22 Head-to-Head (50,000-Line JSONL Log Aggregator CLI)

Measured via `python3 bench/stage12/head_to_head.py --wordc "$W" --reference /private/tmp/word_vs_blood_h2h --trials 7 --build-trials 3` comparing `bench/stage12/logagg.word` against `blood 0.0.22 (#609f4152)` on the identical 50,000-line `events.jsonl` dataset (1,614,013 bytes, exact 267-byte output match against `expected.txt`, 0 failures).

| Metric | WORD 3.0 (`logagg.word`) | Blood 0.0.22 (`main.blood`) | Observed Comparison |
|---|---:|---:|---|
| Source LOC | **47** (49 in h2h copy) | 55 | **WORD 11–15% shorter** (0 `inv`/`dec` written) |
| Release binary size | **67,016 B (65 KB)** | 234,937 B (229 KB) | **WORD 3.51× smaller** |
| Peak RSS (50k JSONL) | **1.80 MiB (1,884,160 B)** | 4.55 MiB (4,767,744 B) | **WORD 2.53× lower** (O(1) streaming vs full-file buffer) |
| Static OOB bug (`j <= keys.len()`) | **Rejected in 0.42 s (`E_PRECOND_FAIL`), 0 binary emitted** | Built OK → **runtime panic `exit=101`** (`index 16 out of bounds for len 16`) | **WORD catches statically** |
| Runtime median [min–max] (7 trials) | 24.90 ms [23.56–28.11] *(down from 37.70 ms in Wave B2)* | **12.38 ms** [10.41–14.47] | Blood 2.01× faster (LLVM `-O2` + whole-file slurp vs custom native backend + streaming line read) |
| Cold `--release` build (seeded std cache) | 1.23 s [1.17–1.33] *(1,299/1,308 cache hits; down from 81 s)* | **0.64 s** [0.53–0.68] | Blood 1.93× faster (WORD proves 1,308 fns; seeded std cache cuts cold build **66×**) |
| Cold `--release` build (`--no-cache`) | 25.00 s [24.39–36.01] *(46,302 fresh queries)* | 0.64 s | Full stdlib re-verification from scratch (no SMT in Blood) |
| Warm code-edit `--release` rebuild | 0.78 s [0.66–0.85] *(1,307/1,308 cache hits, 8 fresh queries)* | **0.29 s** [0.25–0.30] | Sub-second verified rebuilds (296/296 IR lower & opt hits) |

## 4. Stage 12 Real-World Stress-Tested Applications

All four applications live under `examples/stage12/`, verify cleanly in strict mode, compile with `--release` to zero-runtime-check native binaries, and pass `--interp --leak-check` with **`live_heap_blocks=0`**.

### App 1: Streaming JSONL Log Analytics CLI (`examples/stage12/jsonl_analytics.word`, 122 LOC, 67,024 B)
Stress-tested via `bench/stage12/jsonl_stress.py` against Python 3.15.1 (`bench/stage12/jsonl_reference.py`):
- **Edge cases**: 13/13 reference edge cases (`empty`, `valid_eof`, `truncated`, `recovery`, `oversized`, `oversized_eof`, `drain`, `escaped_ties`, `schema`, `wrapping`, `split_buffer`, `depth_limit`, `field_counts`) + 4/4 strict JSON checks + `--interp --leak-check` (`live_heap_blocks=0`) passed with exact SHA-256 output matches.
- **End-to-end paired throughput (7 trials, WORD beats Python on 7/7 workloads)**:

| Dataset | WORD 3.0 median [min–max] | Python 3.15.1 median [min–max] | Speedup |
|---|---:|---:|---:|
| 50,003 rows × 50 B (**50,003 unique keys**) | **30.02 ms** [27.47–59.46] | 129.22 ms [104.65–147.12] | **4.30× faster** |
| 50,000 rows × 50 B (257 keys) | **21.18 ms** [20.92–24.94] | 82.24 ms [78.01–89.03] | **3.88× faster** |
| 200,000 rows × 50 B (257 keys) | **79.36 ms** [75.99–158.55] | 310.10 ms [261.84–404.75] | **3.91× faster** |
| 50,000 rows × 256 B (257 keys) | **40.31 ms** [38.19–44.40] | 100.71 ms [92.11–115.68] | **2.50× faster** |
| 200,000 rows × 256 B (257 keys) | **173.84 ms** [162.49–186.18] | 372.85 ms [346.84–402.18] | **2.14× faster** |
| 50,000 rows × 512 B (257 keys) | **64.51 ms** [60.31–72.24] | 122.68 ms [110.71–135.83] | **1.90× faster** |
| 200,000 rows × 512 B (257 keys) | **239.92 ms** [221.01–288.99] | 414.95 ms [393.37–445.33] | **1.73× faster** |

### App 2: Concurrent HTTP/1.1 Server (`examples/stage12/http_server.word`, 330 LOC, 51,464 B)
Uses `std-net` (`TcpListener`/`TcpStream`/`stream_read_into` + timeouts) and `std-sync` bounded `WorkerPool` + `AtomicI64` stats:
- Stress-tested via `bench/stage12/http_stress.py --batches 2 --requests 500 --clients 8`:
  - **1,560 total connections** (2 batches × 500 + 512 concurrent requests + 31 malformed/slow-drip/abrupt-disconnect cases across 8 clients)
  - **0 failures**, exit code `0`, exact `stats = [410, 810]`, `final_stats = 1322`
  - **Median batch time**: `0.152 s`, **Peak RSS**: `2,480 KiB` (2.42 MiB, growth 608 KiB), **Peak threads**: `9` (strictly bounded at `thread_limit=9`).

### App 3: Verified User-Defined Ordered Tree / B-Tree (`examples/stage12/verified_btree.word`, 312 LOC, 33,952 B)
Pure user WORD code with explicit `ghost` model & structural invariants (0 compiler hardcoding):
- Stress-tested via `bench/stage12/btree_stress.py`: **50,000 keys** each for `sequential`, `permutation`, and 64-bit `shifted` distributions plus `limits` (`i64::MIN`/`MAX`) and `empty` — all insert, lookup, duplicate handling, and in-order traversal checks passed; `--interp --leak-check` confirmed **`live_heap_blocks=0`**.

### App 4: Verified Recursive AST Interpreter & Pretty-Printer (`examples/stage12/ast_interpreter.word`, 427 LOC, 67,024 B)
Lexer, recursive-descent parser, `Box<Expr>`/`Vec<Expr>` AST with `dec e` structural termination, storable `fn(i64, i64) -> Option<i64>` builtin table, and `?` error propagation:
- Stress-tested via `bench/stage12/ast_stress.py`: **78 valid programs + 75 pretty-print round-trip replays + 27 invalid inputs** passed in **0.710 s** native (and verified under `--interp --leak-check` with **`live_heap_blocks=0`**).

## 5. Verification, Performance & Soundness Proof Ledger

- **SMT Cross-Check (`tools/smt_z3_check.py`)**: **1,000 / 1,000** exact agreement with Z3 5.5.0 (`596 sat`, `404 unsat`, `0 unknown`, `0 z3_undecided`, `0 P0`, `596` independent model checks + `596` Z3 pinned-model checks + `875` exhaustive small-box rows).
- **Differential Fuzzer (`tools/diff_fuzz.py --release`)**: **100 / 100 (100.0%)** generated programs accepted, **200 fast + 200 release** cross-oracle comparisons across `interp`, `macos-arm64`, and `wasm32` with **0 mismatches**, and **120 / 120** mutated negative controls rejected (**0 parse errors**).
- **Historical Wave Benchmarks (Wave A → B1 → B2 → Stage 12)**:
  - `HashMap` full-avalanche mixer (`i << 46`, 80k keys): `945.4 ms → 2.48 ms` (381× faster, linear across all 5 distributions).
  - Adaptive `Vec<i64>.sort()` with symmetric bounded-pop backbone (`sparse_sort`): `3M already_sorted` `217.6 ms → 9.09 ms` (23.9×), `reverse_sorted` `180.1 ms → 9.72 ms` (18.5×), `nearly_sorted` cliff-free (`374,999/375,000/375,001`: `2.48/2.55/2.26 ms`).
  - General SROA & 8–64 B word/SIMD `MemCopy`, bottom-up leaf inlining, `400^3` owned matmul (`53 ms`), and 100k/300k pipe filter (`7.66 ms` vs C `9.37 ms`).
  - `N=1..256` array `Seq`/`perm` theory with identity-store elimination & O(1) constant-vector hull (`N=256` literal verification: `1,452 ms → 0.90 ms`).
- **Automated Regression & Metrics**:
  - Python metrics harness unit tests: **35 / 35 OK**; `bench/run_bench.py --check-inputs` OK.
  - All **25 / 25** standalone `bench/word3_metrics.py` suites (including 8-target `library-targets`, `cache-matrix`, `ir-equivalence`, `dead-runtime`, `size-ledger`, and `pal-*`).
  - Independent Clean-Slate 6-Gate Verifications (`VERDICT: PASS`) on frozen read-only snapshots across Wave A-Seal, Wave B1, Wave B2 + Seal + Hardening (v4 + v6), and Stage 12.

## 6. Stage 12-Seal Hardening Addendum (3-Model Cold Eval + AI-Agent-First)

Stage 12-Seal addressed the following findings from the independent 3-model cold evaluation (`GPT-6.3 Astra`, `Claude Opus 5.6`, `Claude Mythos 5.2`) on `c59abf1`.

- **Safe-code guarantee**. For verified safe WORD code, the guarantee is zero violations of proved specifications and memory and arithmetic safety under the disclosed trust assumptions. Code using `raw_mem` must uphold pointer validity, allocation bounds and lifetimes. This obligation applies equally to user code and sealed standard library implementations.
- **[P0] Linear-per-arm synthesized recursive enum `drop` verification**: Eliminated cross-arm budget explosion on recursive `Box<Expr>` AST enums and attributed diagnostics to the enum's declaration span (never `std-core/lib.word:0:0`). Measured uncached release verification: 10 variants × 2 `Box<Expr>` **424 ms** median, 20 variants × 1 `Box<Expr>` **449 ms** median (previously >16.7M work units `E_VERIFICATION_BUDGET`).
- **[P1] Sub-10 ms warm verify & caller `use` cache isolation**:
  - 100%-hit single-file verification trimmed from **348.6 ms → 8.02 ms** (**43.5× faster**).
  - Adding `use std_core::*;` or `use std_alloc::*;` produces **868/868** stdlib cache hits (**0** fresh stdlib proof queries); `WORD_CACHE_DIR` normalizes `..` segments; `--seed-std-cache` writes 22 clean `.v3` records and clears any legacy `.ok` markers.
- **[P1] `raw_mem` container handle provenance**. The `stage12_seal_verify` regression suite checks that `Placement.fresh_cells` tracking rejects reads through freed handles recovered from `Box`, `Vec<i64>`, `Vec<Holder>` and `AtomicI64`. These cases demonstrate specific detections. Arbitrary pointer provenance and lifetime management remain inside the `raw_mem` trust boundary.
- **[P1] Accurate non-releasing `drop` facts**: `carry.rs` `drop_may_free` consults actual `FnSummary` release facts instead of `mem`/`raw_mem` effect presence alone, eliminating false rejections on non-releasing custom destructors while keeping releasing and pre-release destructors rejected.
- **[P1] `Eq`/`Hash`, recursive tree `dec`/`inout`, and branch-push scaling**: Payload enums, structs with `Vec` fields, loop hashes, and scalar `model key` projections supported while keeping invalid `Eq`/`Hash` rejected; early-`ret` `dec` and `inout` tree insertion fixed; 24-branch loop `if/else if/else` + `push` + post-loop `out[0]` verifies cleanly.
- **[P2] AI-Agent-First diagnostics & ergonomics**:
  - Every `--format=agent` diagnostic emits `"classification"` (`"counterexample"`, `"solver_incomplete"`, `"budget_exceeded"`, or `"semantic"`).
  - `WORD_Z3` env var honored before `PATH`; `f"..."` unsupported captures emit `E_TYPE_MISMATCH`; `Vec<fn>` effect mismatches emit `E_CLOSURE_EFFECT` with exact file spans.
  - Indexed field assignment (`xs[i].field = v`, `xs.at_mut(0).field = v`), non-consuming wildcard/Copy `match`/`if let`, droppable temporaries passed to `view` parameters, `ScopedThread` dual-wildcard resolution, exact `7 / -2 == -3` and `wrapping_add(i64::MAX, 1) == i64::MIN`, and adaptive `Vec<i64>.sort()` tail-append (**30.0 ms → 2.08 ms**, 14.4× faster on 1M sorted + 10 unsorted tail).

## 7. Known Limitations & WORD 3.1 AI-Agent-First Roadmap

1. **Contracted `extern "C"` FFI**. The Wave 3.1-C `ffi_calls` array lists direct calls to external declarations with caller, callee, file and line. Contract checking at those sites is planned. Foreign implementations remain trusted.
2. **Anti-Spec-Weakening Guardrails (`--spec-lock`)**: Optional contract-diff verification preventing autonomous coding agents from silently weakening `req`/`ens`/`inv` to force failing proofs green.
3. **5,000+ LOC Autonomous Agent Stress Benchmark**: Public benchmark measuring first-shot pass rate, false-rejection rate, and edit-verify latency for autonomous AI agents authoring multi-thousand-LOC programs without compiler edits.
4. **Native Codegen, UI & Debug Info**: Loop-invariant code motion, register allocation improvements, and SIMD byte scanning in `std-json` to close the 2× runtime gap vs LLVM `-O2` (without adopting LLVM); pre-seeded `.v3` stdlib cache bundles alongside compiler releases; full macOS Metal / Web Canvas2D PAL ABI v1 widget polish, DWARF v4 struct/enum local-variable debug info, and expanded self-hosting.
