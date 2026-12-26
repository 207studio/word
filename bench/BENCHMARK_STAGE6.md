# WORD 3.0 Stage 6 Benchmark & Real-World Workload Report

- **Host**: Apple M4 (10 CPUs), macOS 27.2.1 arm64
- **Compilers**:
  - `word`: Stage 6 candidate (`b14650495725aaa0`, built on `988c187`)
  - `blood-release`: `blood 0.0.22 (#609f4152, store vintage #97d9c993)` via `vein blood`
  - `cc-O2` / `cc-compact-O2`: Apple clang version 21.0.0 (`clang-2100.5.3.3`)
- **Measurement note**: 7 rotated runs per cell (`bench/run_bench.py --variants word,blood-release,cc-O2,cc-compact-O2 --runs 7 --attempts 1`), host load `7.33 -> 8.10` (some cells exceeded the 20% spread threshold; exact min–max and isolated instruction/cycle counts are both reported below).

## 1. Four-Kernel Head-to-Head (`word` vs `blood-release` vs `cc-O2` vs `cc-compact-O2`)

| Kernel | Build | Median [min, max] (s) | Spread | vs `cc-O2` | Build (s) | Peak RSS (KB) | File (B) | `__text` (B) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `sum` | **word** | **0.1149 [0.1092, 0.1172]** | 7% | 0.74x | 0.037 | **1,664** | 33,592 | **928** |
| `sum` | blood-release | 0.1523 [0.1471, 0.1661] | 12% | 0.98x | 1.002 | 1,808 | 169,198 | 104,956 |
| `sum` | cc-O2 | 0.1561 [0.1464, 0.1655] | 12% | 1.00x | 0.048 | 1,696 | 33,480 | 224 |
| `sum` | cc-compact-O2 | 0.1504 [0.1465, 0.1655] | 13% | 0.96x | 0.042 | 1,696 | 33,488 | 224 |
| `bsearch` | **word** | **0.0532 [0.0451, 0.0775]** | 61% | 0.56x | 1.198 | **9,920** | 34,400 | **6,016** |
| `bsearch` | blood-release | 0.1105 [0.0979, 0.2783] | 163% | 1.16x | 0.923 | 11,200 | 169,330 | 115,708 |
| `bsearch` | cc-O2 | 0.0951 [0.0770, 0.1124] | 37% | 1.00x | 0.057 | 18,144 | 33,664 | 536 |
| `bsearch` | cc-compact-O2 | 0.0892 [0.0779, 0.1142] | 41% | 0.94x | 0.048 | 18,128 | 33,672 | 536 |
| `collections` | **word** | **0.00631 [0.00618, 0.01040]** | 67% | 0.13x | 1.378 | **7,760** | 35,824 | **7,084** |
| `collections` | blood-release | 0.01191 [0.01155, 0.01773] | 52% | 0.25x | 0.974 | 10,832 | 185,974 | 125,244 |
| `collections` | cc-O2 | 0.04858 [0.04669, 0.05253] | 12% | 1.00x | 0.070 | 19,024 | 33,696 | 2,128 |
| `collections` | cc-compact-O2 | 0.00581 [0.00568, 0.01069] | 86% | 0.12x | 0.058 | 10,192 | 33,720 | 1,096 |
| `hash_churn` | **word** | **0.00946 [0.00915, 0.01026]** | 12% | 1.50x | 1.323 | **6,144** | 35,536 | **7,368** |
| `hash_churn` | blood-release | 0.01490 [0.01452, 0.01669] | 15% | 2.36x | 1.100 | 9,184 | 185,973 | 127,484 |
| `hash_churn` | cc-O2 | 0.00632 [0.00620, 0.00723] | 16% | 1.00x | 0.064 | 8,576 | 33,696 | 1,628 |
| `hash_churn` | cc-compact-O2 | 0.00650 [0.00628, 0.01099] | 72% | 1.03x | 0.065 | 8,576 | 33,704 | 1,628 |

All builds produced identical verified checksums on every kernel:
- `sum`: `379213923212553708`
- `bsearch`: `311071555929346233`
- `collections`: `-3404350292748359104`
- `hash_churn`: `-4012820092227209216`

WORD beats `blood-release` (`0.0.22`) strictly on **16/16 cells** (all 4 kernels × runtime, peak RSS, file bytes, `__text` code bytes).

## 2. `hash_churn` Profiling & Stage 6 Codegen/IR Improvements

Paired hardware-counter profiling on `hash_churn` (pinned Stage 5.5 `988c187` vs Stage 6 final with `word-ir-opt/src/opt/thread.rs` + `word-codegen-aarch64/src/regs.rs` improvements):

| Metric | Pinned (`988c187`) | Stage 6 Final | Delta |
|---|---:|---:|---:|
| `hash_churn` median (paired) | 10.402 ms | **9.532 ms** | **-8.4%** |
| Instructions retired | 269,119,564 | **240,164,666** | **-10.8%** |
| Cycles elapsed | 45,237,466 | **40,424,172** | **-10.6%** |
| `hash_churn` `__text` bytes | 32,812 B | **7,368 B** | **-77.5%** |
| `collections` `__text` bytes | 32,348 B | **7,084 B** | **-78.1%** |
| `bsearch` `__text` bytes | 31,000 B | **6,016 B** | **-80.6%** |
| `sum` `__text` bytes | 992 B | **928 B** | **-6.5%** |

### Remaining Gap vs `cc-compact-O2` (`9.46 ms` vs `6.50 ms`, `1.45x`)
1. **Loop-invariant addressing & strength reduction**: Open-addressing probe loops in `std-collections` reload base table/slot pointers and recompute scaled byte offsets per iteration where `clang -O2` hoists invariants out of the probe loop and uses scaled register-offset addressing.
2. **Register pressure & spill elimination**: Linear-scan register allocation still spills several live loop values across helper boundaries inside the probe/erase hot path.
3. **General counted-loop & vector passes**: Scheduled for Stage 9.5 (general LICM, strength reduction, register-pressure tuning, and auto-vectorization replacing benchmark-specific patterns).

## 3. Real-World Larger Workloads (`bench/workloads/`)

Measured on Apple M4 (`macos-arm64`, `--release --no-cache --std=std/word-std`, 1 warmup + 5 timed runs, verified against independent Python reference oracle `bench/workloads/test_workloads.py`):

| Workload | Source | Compile (ms) | Median [min, max] (ms) | File (B) | Verified Checksum |
|---|---|---:|---|---:|---|
| String (UTF-8 validate/trim/split/fmt) | `bench/workloads/string.word` | 1,396.6 | 23.554 [23.167, 28.645] | 36,560 | `4923160853789835784` |
| JSON (parse/query/write round-trip) | `bench/workloads/json.word` | 1,826.7 | 81.747 [80.972, 83.280] | 57,360 | `8134553253588636928` |
| Sort (`sort_by` / heapsort) | `bench/workloads/sort.word` | 1,288.7 | 35.066 [34.793, 36.467] | 35,088 | `-9079003691396700448` |
| Network (loopback framing/echo) | `bench/workloads/network.word` | 1,350.2 | 19.235 [18.820, 19.474] | 35,648 | `6877379733507418112` |
