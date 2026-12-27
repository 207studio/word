# WORD 3.0 measurements

Stage 0 compares the current compiler with WORD 2.2.0 at `9313f6221c690609c34f032d8f1b20f10c51e973`. Use Python 3.11 or later. The Python modules use the standard library. Run the commands from the repository root and keep the evidence outside the checkout.

## Running the gates

Build the reference on the unchanged revision before changing any compiler sources. Save its executable, then build the candidate with the same flags. Use a separate reference directory for each host.

```bash
export HSTN_CARGO="$(rustup which cargo)"
export CARGO_TARGET_DIR="$HOME/.cache/cargo-target-word"
export RUSTFLAGS="-D warnings"
export CARGO_BUILD_JOBS=2
export PYTHONDONTWRITEBYTECODE=1
BASE=9313f6221c690609c34f032d8f1b20f10c51e973
HOST="$(uname -s)-$(uname -m)"
REF="$EVIDENCE/reference/$BASE/$HOST"
OUT="$EVIDENCE/runs/$HOST"
W="$CARGO_TARGET_DIR/release/wordc"
BASE_WORDC="$EVIDENCE/baseline-9313f62-$HOST"
TRIPLE="$(rustc -vV | awk '/^host: / {print $2}')"
hstn cargo --no-reuse build --frozen --release --target="$TRIPLE" --bin wordc --bin smt_oracle
test ! -e "$BASE_WORDC" && cp -p "$CARGO_TARGET_DIR/$TRIPLE/release/wordc" "$BASE_WORDC"
python3 bench/word3_metrics.py capture --revision "$BASE" --baseline-wordc "$BASE_WORDC" --reference "$REF" --out "$OUT"
```

The explicit host target isolates the archived build from the current release executable. Cargo's default host build can produce different bytes. The original Darwin ARM64 release used the default target. `BASE_RELEASES` pins the two SHA-256 values reproduced independently from the same 454 files at the base commit. Capture accepts the freshly rebuilt explicit digest or that exact pair. Reusing a reference always requires the original executable digest.

Run the following with the candidate executable built from the current checkout.

```bash
hstn cargo build --frozen --release --bin wordc --bin smt_oracle
python3 bench/word3_metrics.py check baseline --wordc "$W" --reference "$REF" --out "$OUT"
python3 bench/word3_metrics.py check detector-controls --wordc "$W" --reference "$REF" --out "$OUT"
python3 -m unittest discover -s bench/word3
python3 bench/word3_metrics.py compare --wordc "$W" --baseline-wordc "$BASE_WORDC" --reference "$REF" --out "$OUT"
```

Each invocation prints a new evidence directory. Its `report.json` contains the first difference on failure. `raw/commands.json` associates each command, working directory, elapsed time and exit code with its original output streams. The first passing capture publishes a reference with a checksum and read-only reports. Repeating it validates the stored inputs, compiler and evidence without rewriting them. To record another host or an independent trial, use a new path.

Capture and baseline replay run the actual Rust workspace tests. Install the same host tools as the compiler tests, including the disassembler, line-table dumper, SDK and applicable runtime images. A missing execution path can block the gate. Baseline and comparison runs check the candidate executable against Cargo's release artifact for the current checkout. The report links the input digest and source digest to that build command. The instrumented compiler uses a separate `word3-observer` profile that inherits release settings.

## Stage 1 checks

These checks run against the current checkout. They print a fresh evidence directory and accept an optional `--out "$OUT"`.

```bash
python3 bench/word3_metrics.py check dag
python3 bench/word3_metrics.py check shared-hir
python3 bench/word3_metrics.py check origins
python3 bench/word3_metrics.py check detector-controls
```

The DAG check compares all 26 local packages and 81 direct product dependencies with the product graph. Stage 4 adds the edge from `word-ir-lower` to `word-own`. Stage 10 uses `word-c-abi` in `word-codegen-wasm` to reserve the PAL page from the shared schema. The check compares development dependencies with the lockfile separately and rejects external packages. The shared HIR check exercises verification, proof summaries, cache selection, lowering and rejection of mismatched input. The origins check follows UTF-8 byte ranges through parsing, generated loops, imported sources, remapping and workspace resolution. A missing required test fails its suite.

The CLI obtains the checked HIR and exit plans from the verifier with `into_checked_parts`. The verifier can reuse proofs for the HIR it builds from the program. Callers of `Verifier::new_with_hir` can supply edited bindings or call targets, so those checks neither read nor populate the program's proof cache. Linked verification keeps public declarations visible and records separately which functions are needed only to check interface contracts. These functions do not create export roots.

Baseline replay keeps the 23-package capture immutable and verifies the three additional verifier libraries against the Stage 1 graph. It still compares non-debug artifact hashes exactly. The four debug fixtures must each describe three frame-relative variables and preserve the ordered source files and line numbers. The fast profiles keep the original instruction addresses. Release profiles retain stack stores for debugging, so replay checks the entry address and increasing instruction addresses while recording the new bytes and hashes.

## Stage 2 checks

Build the current compiler and run each suite from the repository root. Use the environment and evidence directory from the build instructions above.

```bash
hstn cargo build --frozen --release --bin wordc --bin smt_oracle
python3 bench/word3_metrics.py check loop-replay --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check loop-mutations --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check loop-holdout --wordc "$W" --out "$OUT"
python3 -B -m unittest bench/test_word3_loops.py
```

`loop-replay` replaces only the bytes of selected clauses with spaces in a temporary archive of the frozen revision. It checks the combined edits twice, once with the ordinary compiler and once with the original clauses as separate proof goals. Source counts use the 56 positive loops and 118 clauses. Replay counts use every distinct loop, concrete verification unit and clause. The evidence also checks repeated visits within each invocation. A clause counts as deleted only when all of its instances pass. The remaining token count includes the `inv` and `dec` keywords.

The measurement pass uses `--no-cache`. The harness sets `WORD_LOOP_REPLAY` to a separate TSV file. Each row contains the source path, loop line, loop column, clause ordinal, kind and predicate in that order. Positions and ordinals start at one. An empty file records just the executed loops. The verifier queries omitted invariants before evaluating the guard. It checks the original measure at the guarded header and the next header. Discovery trials produce no replay records. The checks use WORD's ordinary proof engine, so the Z3 comparison remains a separate gate.

`loop-mutations` runs valid controls before checking semantic rejection, including a false original invariant implied only by the guard, invalid old ranks, solver exhaustion and the weakened UTF-8 counter bound. `loop-holdout` measures the 40 positive functions individually and checks their 40 original invalid partners against the frozen diagnostic sets. It credits a deletion only if applying the same deletion to the invalid partner still produces a semantic rejection under ordinary verification. When a batch fails either check, the harness splits it and retries the smaller batches. Keep these inputs separate from template development.

## Stage 3 checks

```bash
python3 bench/word3_metrics.py check ranges --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check range-writebacks --wordc "$W" --out "$OUT"
```

`ranges` checks both endpoint conventions on eight fixed-width integer types. It verifies signed and unsigned limits, dependent bounds, narrowing, interface contracts and C entry points. The last two observations compare the complete optimized IR for the range and explicit-contract programs. Both must retain every exported example, including the slice access and the `inout` store.

`range-writebacks` checks initialization, reassignment, branch and loop paths, value matches, aliases and calls. An invalid write must report `E_RANGE_WRITE`. The slice shrink case must fail the current bounds check. The suite compares a two-function program using ranges with versions using explicit contracts and plain integers. Both suites use the default release optimization of `wordc ir`, run without proof reuse and report the case counts separately from the IR comparison.

## Stage 4 checks

```bash
python3 bench/word3_metrics.py check try-exits --wordc "$W" --out "$OUT"
```

The gate expands each template in `try-exits/` twice, using `?` and explicit control flow. Each version must produce the expected sequence of observable events on the interpreter, WASM32 and the supported native host. WASM uses a Node import to record the same integer events as native output. In the argument test, events 10, 11 and 12 record the first argument, middle argument and error construction. Events 20, 21 and 22 record destruction of the first argument, the local and the returned error in the caller. Events 90 and 91 would indicate an unexpected later argument or call.

The gate also checks diagnostic codes against passing controls and runs the IR tests for transfers, scope cleanup, writeback and plan consistency. The report counts backend traces separately from Rust tests. Omitting `--wordc` uses the CLI built by the integration test.

## Stage 5 checks

```bash
hstn cargo test -p word-ir-lower --test closure_cost
python3 bench/word3_metrics.py check closures --wordc "$W" --out "$OUT"
```

Each pair in `closures/` passes the same arguments through a closure or explicit functions. The Rust tests check the capture modes, direct HIR calls, parameter ownership, exports and interpreted results. They compare the entire optimized IR after numbering functions in call order and removing parameter names. Operation counts include terminators. Slot bytes sum the declared IR slots across the module. Copy bytes count explicit IR memory copies.

The metrics gate matches the supplied compiler's release IR to each original Rust dump. It audits the original programs with exactly their expected crate budgets and checks that removing `io` rejects the two owners with destructors. The moved case drops 58 after invocation and 59 on the unused path. Removing `io` from its callback bound must produce `E_CLOSURE_EFFECT`. WASM32 replaces only the trace output and its effect with an imported `env.trace` and `ffi`. Node runs both `main` and a second input through the exported `probe`.

Code bytes measure the release WASM code section payload including its vector and size prefixes. Body sizes and stack allocations are measured separately for each function and compared as sorted lists. Frame bytes come from the stack pointer subtraction in the emitted prologue. They exclude VM locals and do not estimate peak call stack depth. Missing observations, extra exports, tables, allocations, mismatched results or any cost difference fail the gate.

## Stage 6 checks

```bash
python3 bench/word3_metrics.py check libraries --wordc "$W" --out "$OUT"
```

The library check pins the SHA-256 digests of both the `std-alloc` manifest and its source. The Stage 9.7 source differs from `988c18707b6d073001c308bc934530b18a90ad07` only by `tablebuf_val_mut` and a call in `verify_instances`. The mutable projection uses the same index precondition, entry width and value offset as `tablebuf_val`. The manifest is unchanged. The workspace audit still requires `std-alloc` to be the sole owner of the `raw_mem` seal.

Stage 9.9 updates the source pin for `AllocError`, `rawbuf_try_reserve`, `rawbuf_try_push`, `rawbuf_swap` and their verification instances. Fallible growth first requests a new block and moves only initialized elements on success. Failure keeps the original block, capacity and length. Swap moves two elements at distinct initialized indices without growing the buffer. The manifest pin and sole seal are unchanged. The Windows library matrix now requires `std-os` for argument, environment and working-directory access.

## Stage 7 checks

```bash
hstn cargo test -p word-cli --test fix_v3
python3 bench/word3_metrics.py check edits --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check repair-faults --wordc "$W" --out "$OUT"
```

Use a separately built compiler for `$W`. The fault suite builds the Rust test targets and the driver checks that the supplied compiler stays unchanged throughout each run.

| Input in `dx/` | Diagnostic | Expected edit in UTF-8 bytes |
| --- | --- | --- |
| `repair.word.in` | `E_PARSE` at 1:24 | Insert `)` at 22 (1:23). |
| `proof.word.fixture` | `E_LOOP_NON_TOTAL` at 1:21 | Insert `dec i` and one space at 36. |
| `range.word.fixture` | `E_RANGE_WRITE` at 1:10 | Suggest replacing [29, 31) with `9`. Leave the input unchanged. |

`edits` checks the original diagnosis, dry run, applied bytes, cold verification and repeated commands. The manual range edit is verified on a separate copy. The suite also checks control characters, Unicode positions, BOM, CRLF, EOF and diagnostics from package verification and test discovery. The new fixtures have independent pinned hashes so the Stage 0 corpus stays unchanged.

`repair-faults` requires named Rust tests for stale snapshots, concurrent changes, overlapping edits, invalid boundaries, cycles, forbidden changes, interruption and rename failure. The supplied compiler must also preserve rejected inputs, links and the package capability budget. The evidence directory contains the JSON report, command receipts, raw output, byte snapshots and unified diffs. Empty diffs document unchanged files.

## Stage 8 checks

```bash
python3 bench/word3_metrics.py check cache-matrix --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check ir-equivalence --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check scheduler --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py cache-bench --wordc "$W" --baseline-wordc "$PRE_STAGE8" --out "$OUT"
```

Use release binaries for the candidate and the previous compiler. These commands do no Rust builds. Each run creates private sources and absolute cache directories. The proof and IR matrices replay each edit with the existing cache, on a repeat, with caching disabled and from an empty cache across jobs 1 and 2. The comparison retains logical obligation counts, diagnostics, trust and output digests. Work counters appear separately. The scheduler suite also checks a 1 MiB budget and independent failures in two workspace components. The CLI tests cover internal HIR and live sets.

`cache-bench` uses the frozen 1,000-function package and ten 100-function packages. Workspace verification and release object generation each start with their own empty cache. Each pair changes only the return value of `a_leaf` from 1 to 2. Warmup includes a forced cold control for the edited source on each compiler. The previous compiler reports only freshly proven obligations on hits. Its edited verification must report one in the edited package and zero elsewhere. The candidate must retain all logical counts. Each object must be freshly materialized and match the reported size and SHA-256.

The benchmark runs five baseline/candidate rounds after warmup at two jobs targeting macOS arm64. In `report.json`, `samples` contains each observation and `counters` gives medians, minima, maxima and baseline/candidate ratios. Wall time spans compiler spawn through exit. Compiler time comes from agent `total_us`. Peak RSS comes from `wait4` for that compiler process. Build hit totals include dependencies once per artifact. Treat overlapping ranges as inconclusive. A passing run establishes output parity and complete measurements. Review timing and memory ranges separately before claiming an improvement.

## Stage 9 checks

```bash
python3 bench/word3_metrics.py check roots --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check dead-runtime --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check size-ledger --wordc "$W" --out "$OUT"
```

Each suite builds the same output path twice with caching disabled. It compares file bytes, digests, generated headers and verification results with and without `--size-report`. The Python readers in `ledger.py` decode the emitted files independently. They check code boundaries, symbols, direct calls, literal references, PE import slots, Mach-O relocations and stubs, and WASM function indices. The x64 reader follows the relative call and RIP-relative address forms used by these fixtures. The flat ELF code and literal boundary uses the first reported literal and checks its address against the instructions.

`roots` checks declaration-wide verification, emitted bodies, exposed symbols, public types, unreachable invalid code, and a WASM C wrapper. Apple Silicon also runs a filtered test calling the original entry point. `dead-runtime` covers integer and string output, three write shapes and a WASM heap with a host import. It removes a helper or import and inserts an extra helper in separate copies of the report. Each internally consistent mutation must fail against the unchanged WASM file. Node.js runs the WASM behavior checks.

`size-ledger` checks six minimal file budgets, Android and iOS emission, a fast build and both artifacts from a workspace build. On Apple Silicon it executes the four release kernels, checks their checksums and public C boundaries, and records measured `__text` bytes and differences from the probe in `ledger-text-*`. Other hosts record the skipped kernel lane. The separate `compare` command measures performance.

## Stage 10 checks

Run the [PAL ABI v1](../../std/word-pal/README.md) checks on an Apple Silicon Mac with Clang and Node available.

```bash
python3 bench/word3_metrics.py check pal-bindings --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check pal-wire --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check pal-faults --wordc "$W" --out "$OUT"
python3 bench/word3_metrics.py check pal-grants --wordc "$W" --out "$OUT"
```

The binding check regenerates all four files in memory and compares them with the checked-in versions. The wire check packs the independent [fixture](abi/pal.json) and compares every byte across C11 and WASM32 in both optimization modes. The fault and grant suites also exercise the host state machine, including malformed output, pending requests, retries, and access to resources.

## Frozen inputs

- `loops/positive.tsv` holds 118 clauses on 56 explicit loops. The example, kernel and standard library counts are 14/30, 13/26 and 29/62 respectively. The only unranked loop is the diverging spin in `std-alloc`. `loops/negative.tsv` isolates 12 clauses on six loops. The Rust collector uses the compiler lexer and syntax declarations before lowering. Offsets are half-open UTF-8 byte ranges. `ordinal` counts loops within their original owner, `path` includes enclosing loops, and `from` and `to` delimit each written clause including its keyword. The hash covers those exact bytes.
- `loops/instances.json` joins each original file, line and column to the verification units observed in a separate instrumented archive. A generic definition or drop may have several concrete instances. The denominator counts its source loop once. Replaying whole-loop deletions in file and source order removes 12, 18 and 21 clauses respectively on the pinned compiler. This is one reproducible ordering.
- `loops/holdout.word` and `loops/mutations.json` define 40 independent pairs. Each replacement applies once inside its named function. Run both halves in isolation. A parse failure, unsupported diagnostic, missing body or lost test case fails the gate. Keep these cases out of template tuning.
- `cache/edits.word` exercises a repeated check, a body edit, a contract edit and a broken callee. `cache/scale.py` emits a single library and two disjoint five-library components. Each contains branching call graphs, recursion, generic substitutions and drops. Source function counts and observed verification unit counts are separate.
- `dx/repair.word.in` deliberately lacks a closing parenthesis. It is 25 bytes with the final LF. Insert at byte 22. The `.in` suffix keeps the invalid input out of formatting. `reach/println.word` exposes the known 131 unused bytes before the string helper in Linux x64 ELF. `abi/` separates public object symbols, executable exports and the little-endian PAL page vector. `proof/` includes negative capability and solver controls, a warning, a minimal workspace and debug statement rows.

## Interpreting evidence

The pinned compiler sees only archived sources and matching std. All edits and cache experiments run in private copies. The timing observer adds scope guards to a second private archive. Its loop traces must match the original diagnostics. Its cold and warm builds must match separate uninstrumented builds in verification work, trust and artifact hashes. Each phase reports inclusive nanoseconds and invocation counts. Nested times overlap. Process group RSS is sampled with `ps` and includes the command wrapper. Reserved worker stack space is reported separately. Cold and warm measurements retain the original commands and samples. Timing fields and the temporary root are normalized for semantic comparisons.

The detector suite also works on prepared data without a compiler or reference. On supported hosts, supplying `--wordc` adds a live positive and no-match selector. Each detector must accept its control and reject the intended mutation. Register future suites in `SUITES`. A suite must record observations and return a nonzero exit on missing or inconsistent evidence.

`compare` uses the Apple Silicon benchmark tools and `vein blood` 0.0.22. It keeps every raw sample after a warmup, rotates seven measured rounds and checks all four checksums. A noisy or ambiguous comparison is `INCONCLUSIVE`. It cannot establish a speedup or satisfy the release gate.

`python3 bench/word3_metrics.py release --revision "$REV" --reference "$REF" --out "$OUT"` joins a clean candidate's receipts under `$OUT`. Later stages must supply the native, CI, renderer, input and device evidence. Missing receipts, different revisions or an incomplete platform set block release. Stage 0 alone cannot authorize publication.
