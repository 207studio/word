# WORD Phase 4 Benchmark Results (`mem2reg`, Inlining, CSE/LICM & Linear-Scan Regalloc)

Measured on Apple M4 (10 CPUs, macOS arm64) with Apple clang 21.0.0 (`cc -O2`), 5 runs/cell via `bench/run_bench.py`.
All variants produced bit-exact identical checksums:
- `sum`: `379213923212553708`
- `bsearch`: `311071555929346233`
- `collections`: `-3404350292748359104`

## Before (`39d485b`) vs After Phase 4 (`word --release`)

| Kernel | Before (`39d485b`) | After Phase 4 | Speedup | After vs `cc -O2` | `__text` Size |
|---|---:|---:|---:|---:|---:|
| `sum` | 2.605s (`13.97x` `cc -O2`) | **0.171s** (`cc -O2`: 0.166s) | **15.2x** | **1.03x** | 1,264 B → **724 B (-43%)** |
| `bsearch` | 4.581s (`5.02x` `cc -O2`) | **0.158s** (`cc -O2`: 0.144s) | **29.0x** | **1.10x** | 73,680 B → **31,484 B (-57%)** |
| `collections` | 3.943s (`13.54x` `cc -O2`) | **0.122s** (`cc -O2`: 0.064s) | **32.4x** | **1.89x** | 80,384 B → **35,544 B (-56%)** |

## Full Post-Phase-4 Table (`load: 6.53 -> 6.18`, 5 runs/cell)

| Kernel | Build | Median [min, max] | Spread | vs `cc -O2` | Build Time | Peak RSS | File B | `__text` B |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `sum` | `word-fast` | 0.446s [0.407, 0.466] | 13% | 2.69x | 0.043s | 1,680 KB | 33,552 | 796 |
| `sum` | `word` | **0.171s** [0.168, 0.187] | 11% | **1.03x** | **0.043s** | 1,664 KB | 33,544 | 724 |
| `sum` | `cc-O2` | 0.166s [0.164, 0.180] | 9% | 1.00x | 0.058s | 1,696 KB | 33,480 | 216 |
| `bsearch` | `word-fast` | 0.510s [0.483, 0.627] | 28% | 3.55x | 0.631s | 18,160 KB | 76,672 | 37,500 |
| `bsearch` | `word` | **0.158s** [0.141, 0.166] | 16% | **1.10x** | 0.636s | 18,128 KB | 60,128 | 31,484 |
| `bsearch` | `cc-O2` | 0.144s [0.135, 0.159] | 17% | 1.00x | 0.075s | 18,128 KB | 33,664 | 536 |
| `collections` | `word-fast` | 0.370s [0.340, 0.492] | 41% | 5.75x | 0.690s | 20,528 KB | 77,080 | 40,620 |
| `collections` | `word` | **0.122s** [0.117, 0.136] | 16% | **1.89x** | 0.635s | 20,512 KB | 77,024 | 35,544 |
| `collections` | `cc-O2` | 0.064s [0.058, 0.076] | 28% | 1.00x | 0.088s | 19,040 KB | 33,696 | 2,128 |
