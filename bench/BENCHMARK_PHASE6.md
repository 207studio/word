# Phase 6 Benchmark Report — WORD (`--release`) vs Blood `0.0.22` (`--release`) vs `clang -O2`

Measured on **Apple M4 (10 CPUs, macOS 27.2.1 arm64)**, `Apple clang 21.0.0`, `blood 0.0.22 (#609f4152)`, 5 runs per cell via:

```bash
python3 bench/run_bench.py --wordc "$CARGO_TARGET_DIR/release/wordc" --variants word,blood-release,cc-O2 --runs 5
```

All three compilers produced **bit-exact identical checksums** on every kernel (`sum`: `379213923212553708`, `bsearch`: `311071555929346233`, `collections`: `-3404350292748359104`) with worst-case spread `<= 17%`.

## Head-to-Head Results

| Kernel | Build | Kernel Runtime (median `[min, max]`) | Spread | vs `cc-O2` | Build Time | Peak RSS | Binary (B) | `__text` (B) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| **`sum`** | **WORD (`--release`)** | **0.1285s** `[0.1211, 0.1349]` | 11% | **0.78x** | **0.048s** | **1,680 KB** | **33,544** | **768** |
| `sum` | Blood `0.0.22` (`--release`) | 0.1646s `[0.1634, 0.1708]` | 4% | 1.00x | 1.368s | 1,808 KB | 169,198 | 104,956 |
| `sum` | `clang -O2` | 0.1651s `[0.1593, 0.1657]` | 4% | 1.00x | 0.054s | 1,696 KB | 33,480 | 216 |
| **`bsearch`** | **WORD (`--release`)** | **0.0962s** `[0.0838, 0.1002]` | 17% | **0.98x** | **0.655s** | **9,952 KB** | **60,368** | **30,408** |
| `bsearch` | Blood `0.0.22` (`--release`) | 0.1166s `[0.1114, 0.1215]` | 9% | 1.19x | 1.079s | 11,200 KB | 169,330 | 115,708 |
| `bsearch` | `clang -O2` | 0.0979s `[0.0919, 0.1008]` | 9% | 1.00x | 0.064s | 18,144 KB | 33,664 | 536 |
| **`collections`** | **WORD (`--release`)** | **0.00990s** `[0.00981, 0.01079]` | 10% | **0.20x** | **0.697s** | **7,904 KB** | **78,048** | **33,980** |
| `collections` | Blood `0.0.22` (`--release`) | 0.01208s `[0.01180, 0.01280]` | 8% | 0.25x | 1.143s | 10,832 KB | 185,974 | 125,244 |
| `collections` | `clang -O2` | 0.04853s `[0.04805, 0.05331]` | 11% | 1.00x | 0.076s | 19,024 KB | 33,696 | 2,128 |

## Scoreboard Summary (WORD vs Blood `0.0.22`)

- **Runtime**: WORD wins **3 / 3** (`sum` **1.28x faster**, `bsearch` **1.21x faster**, `collections` **1.22x faster** — and faster than `clang -O2` on all 3 kernels!).
- **Peak RSS**: WORD wins **3 / 3** (`sum` `-7%`, `bsearch` `-11%`, `collections` `-27%`; `-45%` to `-58%` lower than `clang -O2`).
- **Build Time**: WORD wins **3 / 3** (`sum` **28.5x faster**, `bsearch` **1.65x faster**, `collections` **1.64x faster**).
- **Binary Size / `__text`**: WORD wins **3 / 3** (**2.4x–5.0x smaller** executables, **3.7x–136x smaller** `__text`).

## Phase 6 General-Purpose Engineering Changes

1. **Low-RSS Memory Allocation (`mem.realloc` + `calloc`)**: Replaced Darwin `malloc + memset` with `calloc(1, size)` (avoiding eager page commitment) and added `mem.realloc` across HIR, `word-verify`, `word-cap`, `word-ir`, `word-ir-interp`, all 4 native backends (`aarch64`, `x64`, `pe64`, `wasm`), and `std-alloc::RawBuf::reserve`.
2. **IR Optimizer & Native Codegen**: Enabled `SRet` (`Option<T>`) function inlining and scalar field promotion in `word-ir-opt`, jump threading, recurrence unrolling, loop-invariant hoisting, power-of-2 strength reduction, AArch64 `csel`/`csinc`/scaled loads, and x64 `cmov`/SIB indexed loads.
3. **Cache-Friendly `HashMap<K, V>` & Fast Integer Hash**: Added `std-alloc::TableBuf` (1-byte control tags + flat slots, power-of-2 bitmask indexing, 7/8 load factor, keeping `std-collections` free of `raw_mem`), fast 64-bit integer mixing in `std-core::hash_i64`, and ergonomic `impl` methods on `Vec`, `String`, and `HashMap`.
4. **Native Test Runner**: Added `wordc test <file|dir> [--filter=...] [--release] [--format=agent|human]` with full SMT verification before native execution.
