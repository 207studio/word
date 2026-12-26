# Phase 7 Benchmark Report — Fair 4-Kernel Comparison: WORD (`--release`) vs Blood `0.0.22` vs `clang -O2` vs `cc-compact-O2`

Measured on **Apple M4 (10 CPUs, macOS 27.2.1 arm64)**, `Apple clang 21.0.0`, `blood 0.0.22 (#609f4152)`, 5 runs per cell via:

```bash
python3 bench/run_bench.py --wordc "$CARGO_TARGET_DIR/release/wordc" --variants word,blood-release,cc-O2,cc-compact-O2 --runs 5
```

> **Measurement honesty notes**:
> - All four kernels pass their runtime inputs through an opaque non-inlined boundary in WORD matching C's `volatile` and Blood's `black_box()` (no compile-time trip-count specialization).
> - `cc-compact-O2` adds an apples-to-apples compact C control (`bench/kernels/compact_map.h`: 1-byte control tags, 32-bit dense indices, adjacent key/value slots, matching integer hash) alongside the original `std_mirror.h` (`cc-O2`).
> - This capture ran on a heavily loaded shared host (`load: 128.41 -> 77.38`), so absolute wall-clock times and spread percentages are elevated compared to an idle machine; all four variants were rotated round-robin inside the same load window, and all four builds produced **bit-exact identical checksums** (`sum`: `379213923212553708`, `bsearch`: `311071555929346233`, `collections`: `-3404350292748359104`, `hash_churn`: `-4012820092227209216`).

## 4-Kernel × 4-Variant Head-to-Head Results

| Kernel | Build | Kernel Runtime (median `[min, max]`) | vs `cc-O2` | Peak RSS | File (B) | `__text` (B) |
|---|---|---|---:|---:|---:|---:|
| **`sum`** | **WORD (`--release`)** | **0.1845s** `[0.1562, 0.3186]` | **0.69x** | **1,680 KB** | **33,592** | **992** |
| `sum` | Blood `0.0.22` (`--release`) | 0.3276s `[0.1930, 0.4165]` | 1.22x | 1,808 KB | 169,198 | 104,956 |
| `sum` | `clang -O2` | 0.2680s `[0.1956, 0.3690]` | 1.00x | 1,696 KB | 33,480 | 224 |
| `sum` | `cc-compact-O2` | 0.2686s `[0.2226, 0.3311]` | 1.00x | 1,712 KB | 33,488 | 224 |
| **`bsearch`** | **WORD (`--release`)** | **0.2121s** `[0.1687, 0.2801]` | **0.44x** | **9,936 KB** | **60,384** | **31,000** |
| `bsearch` | Blood `0.0.22` (`--release`) | 0.7508s `[0.4267, 0.8815]` | 1.54x | 11,200 KB | 169,330 | 115,708 |
| `bsearch` | `clang -O2` | 0.4873s `[0.3512, 0.5634]` | 1.00x | 18,160 KB | 33,664 | 536 |
| `bsearch` | `cc-compact-O2` | 0.4133s `[0.3430, 0.5550]` | 0.85x | 18,160 KB | 33,672 | 536 |
| **`collections`** | **WORD (`--release`)** | **0.0171s** `[0.0153, 0.0217]` | **0.11x** | **7,792 KB** | **78,256** | **32,348** |
| `collections` | Blood `0.0.22` (`--release`) | 0.0312s `[0.0225, 0.0775]` | 0.20x | 11,856 KB | 185,974 | 125,244 |
| `collections` | `clang -O2` | 0.1580s `[0.0947, 0.2022]` | 1.00x | 20,112 KB | 33,696 | 2,128 |
| `collections` | `cc-compact-O2` | 0.0159s `[0.0151, 0.0203]` | 0.10x | 10,192 KB | 33,720 | 1,096 |
| **`hash_churn`** | **WORD (`--release`)** | **0.0286s** `[0.0239, 0.0393]` | **2.37x** | **6,176 KB** | **77,984** | **32,812** |
| `hash_churn` | Blood `0.0.22` (`--release`) | 0.0357s `[0.0157, 0.0429]` | 2.95x | 9,184 KB | 185,973 | 127,484 |
| `hash_churn` | `clang -O2` | 0.0121s `[0.0069, 0.0292]` | 1.00x | 8,592 KB | 33,696 | 1,628 |
| `hash_churn` | `cc-compact-O2` | 0.0109s `[0.0090, 0.0202]` | 0.90x | 8,560 KB | 33,704 | 1,628 |

## Scoreboard Summary (WORD vs Blood `0.0.22`)

- **Runtime**: WORD beats Blood `0.0.22` on **4 / 4** workloads (`sum` **1.78x**, `bsearch` **3.54x**, `collections` **1.83x**, `hash_churn` **1.25x**).
- **Peak RSS**: WORD beats Blood `0.0.22` (and both C builds!) on **4 / 4** workloads (`sum` `-7%`, `bsearch` `-11%`, `collections` `-34%`, `hash_churn` `-33%`).
- **Binary Size / `__text`**: WORD beats Blood `0.0.22` on **4 / 4** workloads (**2.4x–5.0x smaller** files, **3.7x–106x smaller** `__text`).
- **Compact C Control (`cc-compact-O2`)**: On `collections`, WORD is within **1.07x** of the compact C map while using **24% less RSS** (`7,792 KB` vs `10,192 KB`). On `hash_churn`, compact C remains faster (`10.9 ms` vs `28.6 ms`), while WORD uses **28% less RSS** (`6,176 KB` vs `8,560 KB`) and carries full compile-time SMT memory-safety & bounds proofs.
