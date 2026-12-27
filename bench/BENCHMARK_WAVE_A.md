# WORD 3.0.0-alpha · Wave A + Wave A-Seal Benchmarks & Known Limitations

Honest measurements on Apple M4 (`macos-arm64`, 10 CPU cores, 16 GiB RAM), comparing `2001660` (Stage 9.9) against the Wave A-Seal compiler (`release/wordc`, verified by an independent clean-slate 6-gate adversarial harness).

## 1. Struct-Width `Vec<T>.sort_by` Sweep (`R2` — General Layout SROA + Word/SIMD `MemCopy`)

Deleted the `size == 16` hardcode in `crates/word-ir-opt/src/opt/promote.rs` and replaced byte-by-byte `MemCopy` loops with aligned 32B/16B/8B/4B word/SIMD transfers (`ldp`/`stp` on AArch64, `movdqu` on x86-64).

500,000 rows per sort, `--release`, median of 9 runs (clean-slate independent sweep, checking `mem.size_of`, sort order, payload integrity, and key checksum):

| `sizeof(T)` | Named comparator (ms) | Closure comparator (ms) | Max adjacent step |
|---:|---:|---:|---:|
| 8 B | 16.04 | 15.72 | — |
| 12 B | 21.56 | 21.57 | 1.37× |
| 16 B | 32.26 | 27.41 | 1.50× |
| 20 B | 31.53 | 31.00 | 1.13× |
| 24 B | 34.50 | 35.08 | 1.13× |
| 32 B | 49.46 | 42.36 | 1.43× |
| 40 B | 63.31 | 77.57 | 1.83× |
| 64 B | 108.16 | 104.49 | 1.71× |

- **Result**: Eliminated the previous 58.2× cliff at 24 B (`11,297 ms` on 3M) and 60× cliff at 32 B (`5,787 ms` on 3M). Every adjacent width step is `<= 1.83×` across 8–64 B, and closure comparators match named-function comparators.

## 2. Caller-Context Sensitivity Sweep (`R3` — Bottom-Up Always-Inline Leaf Accessors)

4,096-element dot product × 16,000 iterations in a 10-LOC `main` vs the exact same loop surrounded by 200 distinct live calls (clean-slate independent sweep, pooled across 69 alternating pairs):

| Caller context | Median (ms) | `[min, max]` (ms) | Ratio |
|---|---:|---:|---:|
| Minimal 10-LOC `main` | 30.894 | `[19.604, 55.081]` | 1.000× |
| Bloated 200-call `main` | 30.747 | `[19.669, 57.306]` | **0.995×** |

- Disassembly check confirmed all 50 ARM64 instruction words between timer calls are bit-identical across both binaries (eliminating the prior 30× caller-size inline collapse).

## 3. Buffered `stdin`/`stdout` & TTY-Only Flush (`A4` + `R7`)

- Replaced 1-byte `FsRead` syscalls in `io.read_line` with chunk-buffered I/O and switched read-before-flush in `crates/word-ir/src/stdio.rs` to TTY-only (preserving immediate prompt flushing on interactive PTYs while keeping pipes fully buffered).
- **100,000-line `read_line -> println` pipe filter**: WORD **7.657 ms** vs C (`fgets`/`fputs`) **9.366 ms** (down from 10× slower than C before TTY-only flush).
- **300,000-line `read_line -> println` pipe filter**: WORD **48.88 ms** vs C **46.61 ms** (**1.049×** of C; down from 6,980 ms in `2001660`).
- **Interactive PTY prompts**: 5/5 flushed immediately before stdin arrival (`2.30–3.94 ms`).

## 4. Public `HashMap` Scaling & Duplicate-Key Sort (`A1` + `A6`)

- **Public `HashMap.insert` / `get`** (clean-slate independent sweep, checking returned values and checksum):
  - `16,000` keys: sequential `0.339 / 0.105 ms`, random `0.808 / 0.153 ms`
  - `40,000` keys: sequential `0.500 / 0.261 ms`, random `1.426 / 0.606 ms`
  - `80,000` keys: sequential **`0.835 / 0.335 ms`** (down from `1,046 ms` in `2001660` — **>1,200× faster**), random **`3.662 / 0.887 ms`**
  - 5× key scaling (`16k -> 80k`): `2.64×` sequential, `4.73×` random.
- **1,000,000 `i64` `Vec.sort()`**: `25.839 ms` random, **`13.596 ms`** duplicate keys (`i % 1000`, 3-way Dutch-flag partitioning — eliminating the prior 26–30× slowdown on duplicate keys).
- **400³ `ikj` matmul**: `8.6–14 ms` (matching C `-O2` `8–12 ms`).
- **4 standard kernels vs `2001660` and Blood `0.0.22`** (no regressions; WORD leads Blood on all 4 kernels: `sum` ~121.6 ms vs Blood 161.1 ms, `bsearch` ~135.6 ms vs 172.2 ms, `collections` ~9.1 ms vs 16.2 ms, `hash_churn` ~12.1 ms vs 20.7 ms).

## 5. Cache Persistence, Mode Keying & Verifier Fixes (`A2` + `A3` + `A5` + `R5` + `R6` + `R7`)

- **Edit-fail retry cache**: `8,706 ms -> 168 ms` (`694 / 695` std + unchanged user functions reused even when a function fails verification).
- **`--solver=z3` warm cache**: `6,565 ms -> 130 ms` (`680 / 680` hits; keyed by solver identity so strict/Z3 caches never cross-contaminate).
- **`--runtime-checks` lower/opt cache**: `lower_hits` and `opt_hits` active on warm rebuilds; runtime out-of-bounds/arithmetic traps emit `file:line: runtime check failed: <reason>` on stderr.
- **Cross-crate `raw_mem` lifecycle soundness (`R6`)**: `derefs_params` propagated across workspace crate ABI summaries; 2-crate and 3-crate post-reclamation accesses rejected with `E_USE_AFTER_FREE`, valid orderings pass.
- **Standard `dec` well-foundedness (`R5`)**: `stmt_loop.rs` enforces `before >= 0 && after < before` (stride-2, two-pointer reverse, and stride-3+`continue` pass; 7/7 invalid `dec` controls rejected).
- **Default host target**: `verify`, `build`, `run`, `ws verify`, and `fix` all default to host target (`macos-arm64` on Apple Silicon).
- **Std-matcher ratchet**: Production hardcoded std symbol matches in `crates/word-verify*` reduced from `45 -> 42` (`-3` net).

## Known Limitations (Explicitly Deferred to Wave B1 & Wave B2)

1. **Wave B1 — Library-Declared Specification Language & Deleting `content/{table,vector}.rs` AST Matchers (`R1`)**:
   - `crates/word-verify/src/content/table.rs` still recognizes `std-collections` hash-table structure syntactically, so modifying `hash_i64` or reordering internal statements in `map_probe` breaks `HashMap` proofs.
   - Consequently, the `i << 46` hash-clustering defect (`hash_i64` upper-bit mixing) is intentionally held for Wave B1, where `table.rs`/`vector.rs` AST matchers will be deleted (ratcheting `42 -> 0`) and replaced with library-declared `ghost` models, `ghost fn`, representation invariants, and `Result`/`Option` payload contracts, immediately followed by a full-avalanche `hash_i64` mixer.
2. **Wave B1 — Unified `Seq` Theory & CFG-Wide Abstract Interpretation (`R4` + `R5`)**:
   - Fixed-array `array_ssa` tracking still caps scalarized tracking at 64 elements (`[i64; 65]` `perm` / 4-swap / 3-way `if` swap), `quantified.rs` still special-cases small bounds (`<= 8` non-monotonicity / `N=4,8,12,16` cliffs), and `loop_plan.rs` still misses constant-propagated increments (`let inc = 1; c += inc`), nested `for` (`10×10`), and `while true { if ... break; }` loops.
   - Wave B1 replaces these with a unified `Seq` theory (`select`/`store`/`len`/`ite`) + multiset axioms + raw SMT-LIB Z3 forwarding + CFG-wide abstract interpretation (intervals + affine equalities).
3. **Wave B2 — Ownership Surface, Storable `fn`, Daily Syntax, `std_json::parse` & Presorted Sort (`R8`)**:
   - Owned struct field move / destructuring / `take`/`replace`, `view` struct `Option<Box>` `match`, storable `fn(A) -> B`, `String == String`, `Vec<Vec<T>>` `g[i][j]`, `while let`, `*=`, nested/tuple/range patterns, `Option.is_some`/`unwrap_or`, `Vec<String>.sort()`, `ScopedThread` return/`detach`, faster zero-copy `std_json::parse` (currently ~2.4–4.3× slower than CPython on 50 B JSONL lines), presorted run detection in introsort, and ADT subterm-order structural termination over `Vec<Ast>` children are scheduled for Wave B2.
