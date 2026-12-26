# WORD 3.0.0-alpha · Stage 9.5 benchmarks

On Apple M4, WORD counted signed i32 values above a changing threshold in **4.956000 ms**. The previous compiler took 33.488000 ms. WORD had a lower median than Blood 0.0.22 on **4/4** existing kernels. All 400 executions, including warmups, returned the expected checksums.

## Kernel time in milliseconds

Each cell shows the median [minimum, maximum] of 15 runs after one warmup. The harness rotated the order of the five builds on each pass. There was one measurement round, with no sample selection. The one-minute system load went from 8.04 to 6.98 during sampling.

| Kernel | Previous WORD | WORD | clang -O2 | cc-compact-O2 | Blood release |
|---|---:|---:|---:|---:|---:|
| `sum` | 108.934000 [107.073000, 112.726000] | 108.953000 [106.332000, 123.115000] | 146.395000 [144.578000, 152.997000] | 147.679000 [144.880000, 153.766000] | 147.005542 [144.703708, 157.128500] |
| `bsearch` | 49.369000 [45.758000, 65.245000] | 86.323000 [75.027000, 97.760000] | 85.980000 [76.785000, 98.377000] | 83.748000 [74.981000, 114.529000] | 96.868250 [86.146125, 110.473042] |
| `collections` | 6.766000 [6.027000, 8.406000] | 6.873000 [6.036000, 8.349000] | 47.226000 [45.106000, 49.162000] | 5.666000 [5.576000, 5.921000] | 11.773209 [11.508625, 12.107625] |
| `hash_churn` | 9.767000 [9.489000, 10.063000] | 9.255000 [8.979000, 9.561000] | 6.395000 [6.189000, 6.528000] | 6.310000 [6.176000, 6.526000] | 14.435416 [13.987375, 14.975500] |
| `array_count` | 33.488000 [32.982000, 34.966000] | 4.956000 [4.666000, 5.265000] | 15.232000 [15.100000, 15.893000] | 15.283000 [15.107000, 16.025000] | 14.689333 [14.445334, 15.447916] |

The harness flags a kernel if any build has a range wider than 20% of its median. `bsearch` and `collections` exceeded this threshold. [All 375 measured trials](stage95_samples.csv) include kernel time, process time, peak memory and checksum. Ratios below divide WORD's median time by the other build's median time. A ratio below one favors WORD.

| Kernel | Checksum | Time change vs previous | WORD / clang | WORD / compact | WORD / Blood | Faster than Blood in paired runs | WORD text bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sum` | `379213923212553708` | +0.0% | 0.744× | 0.738× | 0.741× | 15/15 | 864 |
| `bsearch` | `311071555929346233` | +74.9% | 1.004× | 1.031× | 0.891× | 15/15 | 1,536 |
| `collections` | `-3404350292748359104` | +1.6% | 0.146× | 1.213× | 0.584× | 15/15 | 4,168 |
| `hash_churn` | `-4012820092227209216` | -5.2% | 1.447× | 1.467× | 0.641× | 15/15 | 5,560 |
| `array_count` | `67289811` | -85.2% | 0.325× | 0.324× | 0.337× | 15/15 | 1,844 |

## Interpretation

- `array_count` scans 1,048,579 signed 32-bit values 128 times. A seed of 1973 generates the input before the timer starts. The threshold changes on every pass. The roughly 4 MiB working set measures repeated scans, and the last three elements exercise the scalar tail. A histogram computed separately in `workloads/test_workloads.py` gives 67,289,811 matches. The candidate processed 6.76× as many values per second as the previous compiler and 3.07× as many as clang.
- Removing the search-specific interleaving pass increased `bsearch` time by 74.9%. The current inner loop executes a scaled load and two conditional selects. Each next address depends on the preceding comparison. The previous WORD build won all 15 pairs. The candidate won 7 of 15 pairs against clang, so this run gives no clear lead over clang.
- `collections` is the only C source that switches map implementations under `-DWORD_BENCH_COMPACT_MAP`. The compact column is the closer layout comparison. Compact C won all 15 pairs against WORD. The two WORD versions had overlapping ranges.
- `hash_churn.c` uses the compact map in both builds. Its C probing and removal rules differ from the checked WORD library. WORD narrowed the gap to clang from 3.372000 ms to 2.860000 ms. The candidate beat the previous compiler in all 15 pairs and still took 44.7% longer than clang by median time.
- `sum` uses general cost-based counted-loop unrolling and linear simplification of wrapping integer expressions. Checked arithmetic keeps its evaluation order. Floating-point sums retain the original scalar addition order.

## Code generation and counters

A separate five-pass rotation used `/usr/bin/time -l` on retained binaries. The WORD binaries had the same SHA-256 digests as the timed builds. These are median instructions retired by the whole process, including setup. The measured kernel times above exclude setup. The counter run shared the host with test processes.

| Kernel | Previous instructions | WORD instructions | Change | Previous text bytes | WORD text bytes |
|---|---:|---:|---:|---:|---:|
| `sum` | 1,064,581,219 | 1,025,354,949 | -3.7% | 700 | 864 |
| `bsearch` | 627,631,882 | 318,990,374 | -49.2% | 3,052 | 1,536 |
| `collections` | 161,481,648 | 161,354,744 | -0.1% | 4,184 | 4,168 |
| `hash_churn` | 251,801,759 | 245,680,568 | -2.4% | 5,616 | 5,560 |
| `array_count` | 1,262,417,465 | 146,506,741 | -88.4% | 1,588 | 1,844 |

On the M4, `otool -tvV` shows `ld1.4s`, `cmgt.4s`, `add.4s` and `addv.4s` in the generated count loop. Four independent accumulators process 16 elements per batch before a smaller vector loop and scalar cleanup. The `hash_churn` executable contains 45 static `ldur` and `stur` instructions combined, down from 53. This count includes frame accesses and does not measure dynamic spills.

The previous `bsearch` emitted a larger body that overlapped work on independent searches. The change in its instruction count alone cannot predict elapsed time.

## Reproduction

Measured 2026-12-27T06:08:26+09:00 on Apple M4 with 10 CPUs and 16 GiB of memory, macOS 27.2.1 arm64. Apple clang version 21.0.0 (clang-2100.5.3.3). Blood was `blood 0.0.22 (#609f4152, store vintage #97d9c993)` via `vein blood`.

The starting revision was `5182fba19a321ad0301237a97093b939b0d68187`. The candidate was built from the uncommitted tree. Both WORD compilers used release mode, the same standard library and disabled compilation caches. The harness also changed each opaque input and compared the normalized IR to detect specialization on the literal input values.

These timings cover native macOS arm64. The four original kernel sources are unchanged. The new WORD, C and Blood inputs live under `workloads/`. The standalone metrics suites passed 21/21. The aggregate `word3_metrics.py check all` stopped at the Rust execution gate because the local run omitted guest execution. Cross-platform runtime checks remain for CI.

| Compiler | SHA-256 |
|---|---|
| Previous WORD | `650fc6d1f50810865e6116767d5ccf53af9aba5de128f2e921521c9114753371` |
| Candidate WORD | `cb9e15329f4e5d9ee671573a7eec240617f854b2c1688bd06cfc4db53d9a70d0` |

Set `BEFORE` and `WORDC` to the two saved release compilers. Run from the workspace root.

```sh
python3 -B -m unittest bench/workloads/test_workloads.py bench/test_word3_loops.py
python3 bench/run_bench.py --array-count --wordc "$WORDC" --baseline-wordc "$BEFORE" --variants word,cc-O2,cc-compact-O2,blood-release --runs 15 --attempts 1 --json /tmp/word-stage95.json
```
