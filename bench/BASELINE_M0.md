# WORD M0 Honest Baseline (`2026-12-24`)

Recorded on **Apple M4 (10 CPUs, macOS 27.2.1 arm64)**, `Apple clang 21.0.0`, `blood 0.0.19 (#54f5e63e)`, and `wordc` (17-crate Rust workspace, release ThinLTO binary = **`5,114,944 B` / 4.9 MiB**).

> **Measurement honesty note**: Host 1-minute load was elevated (`48.73 -> 27.57`) from concurrent background jobs on the machine, so spreads exceeded 20% (`NOISY`). Both `median` and `min` (closest to quiet single-core time) are reported below; raw samples are saved in [`bench/baseline_m0.json`](baseline_m0.json).

## 1. Compiler Verification Baseline (Cold `--no-cache`)

| Workspace / Target | Crates | Functions | Proven Obligations | Bounds Elim | Cold Total |
|---|---:|---:|---:|---:|---:|
| `std/word-std` (`linux-x64`) | 7 | 410 | — | 205 | `1,116.4 ms` |
| `std/word-ui` (`linux-x64`) | 2 | 10 | — | 24 | `74.7 ms` |
| `examples/v2_1_showcase.word` | 1 | 7 | 36 | 6 | `16.8 ms` |
| `selfhost/wordc_bootstrap.word` | 1 | 68 | 753 | 83 | `95.0 ms` |
| `examples/v1_soundness_regressions.word` | 1 | — | — | — | Rejected (expected) |

## 2. Kernel Benchmark Baseline (`word-fast` vs `word` vs `cc-O0` vs `cc-O2` vs `blood-release`)

All 5 builds produced **bit-exact identical checksums**:
- `sum`: `379213923212553708`
- `bsearch`: `311071555929346233`
- `collections`: `-3404350292748359104`

| Kernel | Variant | Kernel `min` | Kernel `median` | `vs cc-O2` (min) | Build Time | Peak RSS | File B | `__text` B |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `sum` | `word-fast` | `3.311s` | `7.506s` | `8.34x` | `0.489s` | `1,632 KB` | `33,552` | `1,364` |
| `sum` | `word` (`--release`) | `2.848s` | `5.440s` | `7.17x` | `0.355s` | `1,648 KB` | `33,544` | `1,264` |
| `sum` | `cc-O0` | `0.330s` | `0.822s` | `0.83x` | `0.480s` | `1,680 KB` | `33,528` | `348` |
| `sum` | `cc-O2` | `0.397s` | `0.845s` | `1.00x` | `0.413s` | `1,664 KB` | `33,480` | `216` |
| `sum` | `blood-release` | `0.184s` | `0.689s` | `0.46x` | `2.855s` | `1,792 KB` | `169,118` | `104,732` |
| `bsearch` | `word-fast` | `4.725s` | `7.306s` | `13.31x` | `4.227s` | `18,112 KB` | `126,272` | `83,748` |
| `bsearch` | `word` (`--release`) | `2.408s` | `6.019s` | `6.78x` | `2.986s` | `18,064 KB` | `109,744` | `74,084` |
| `bsearch` | `cc-O0` | `0.814s` | `2.687s` | `2.29x` | `0.177s` | `18,112 KB` | `33,872` | `1,240` |
| `bsearch` | `cc-O2` | `0.355s` | `2.174s` | `1.00x` | `0.183s` | `18,080 KB` | `33,664` | `536` |
| `bsearch` | `blood-release` | `0.759s` | `1.556s` | `2.14x` | `0.860s` | `11,168 KB` | `169,234` | `110,620` |
| `collections` | `word-fast` | `3.562s` | `8.884s` | `16.88x` | `2.558s` | `19,968 KB` | `126,664` | `91,680` |
| `collections` | `word` (`--release`) | `3.016s` | `5.179s` | `14.29x` | `1.820s` | `21,040 KB` | `126,656` | `80,968` |
| `collections` | `cc-O0` | `1.008s` | `1.928s` | `4.78x` | `0.121s` | `18,976 KB` | `34,464` | `3,380` |
| `collections` | `cc-O2` | `0.211s` | `0.221s` | `1.00x` | `0.191s` | `20,096 KB` | `33,696` | `2,128` |
| `collections` | `blood-release` | `0.020s` | `0.034s` | `0.09x` | `1.270s` | `11,552 KB` | `185,814` | `118,620` |

### Key Bottlenecks Exposed by M0
1. **Stack-spill codegen (~7× on scalar `sum`, ~14× on `collections`)**: `word-codegen-aarch64` / `x64` spills every SSA value to stack slots (`load/load/op/store`) with no Mem2Reg, no register allocator, and no inlining -> **Target of M3**.
2. **Executable DCE on Apple Mach-O (`74–81 KB` `__text` vs `0.5–2 KB` C)**: `keep_pub_exports: true` retains all uncalled `pub fn`s from `std-collections` when linking a `main` executable -> **Target of M3**.
3. **Collection data structure gap (`blood-release` 10× faster than `cc-O2` on `collections`)**: Blood uses a 16-way SIMD SwissTable; `std-collections` uses a simple open-addressed Vec table with `O(cap)` remove -> **Target of M4/M5**.

## 3. Self-Hosting Parity Matrix (M0 Honest Status)

| Capability | Rust `wordc` | `selfhost/wordc_bootstrap.word` | Parity Status |
|---|---|---|---|
| Bootstrap fixed point (`Stage 2 == Stage 3`) | N/A | Achieved (`40,350 B`) | Converged |
| Core lexing / parsing | Full | Core subset (skips `req`/`ens`/`eff` at L1502) | Gap |
| Positive type checking & SMT verification | Full | Static `/ 0` only | Gap |
| Ownership / borrow / linear tracking | Full | Not implemented | Gap |
| Generics / monomorphization | Full | Not implemented | Gap |
| SSA IR + optimizer | Full | Direct x64 emission | Gap |
| Multi-target (`x64`/`arm64`/`pe64`/`wasm32`) | 8 targets | `linux-x64` only | Gap |
