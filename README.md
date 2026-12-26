# WORD: Witness-Oriented Refined Deterministic Language (v2.2)

WORD is a systems programming language and compiler (`wordc`) built for AI coding agents and systems engineers. It is proof-first: contracts and safety obligations are checked at compile time by a built-in solver, and whatever is not proven is an explicit trusted boundary. The compiler is a Rust workspace of 23 crates with no external dependencies. It emits native code and WebAssembly itself, without LLVM or C transpilation.

## Verification Scope

The verifier uses a built-in linear integer (QF_LIA) solver with checked `i128` arithmetic. It also handles selected nonlinear products, array reads after writes, bitwise identities and IEEE-754 comparisons. Unsupported obligations can fail verification or return unknown. The language does not support closures, async functions or `dyn` dispatch.

Proven statically:

- array and slice bounds
- signed 64-bit overflow freedom
- shift ranges
- division by zero
- `req` / `ens` / `inv` / `dec` contracts expressible in linear arithmetic
- linear resource protocols
- effect and capability budgets
- `view` / `.rodata` immutability

Not proven, and therefore trusted:

- code under the `raw_mem` and `ffi` effects
- termination of code declared `diverge`
- runtime traps (`rt.trap`)
- generic templates that are never instantiated (`W_UNVERIFIED_GENERIC`)
- the behavior of the host OS and its system calls
- the Rust implementation of the compiler itself

Functional correctness is only as strong as the contracts you write. Properties that no contract states, and everything behind the trusted boundary, still need testing. The compiler itself is covered by over 1,000 unit and integration tests (`cargo test --workspace`) and a differential fuzzer.

A successful `verify` prints `PROVEN OK` or lists the assumptions behind the proof. With `--format=agent`, the JSON field `trust_assumptions` can include `raw_mem`, `ffi`, `diverge`, `rt.trap` and `unverified_generic`. An empty array still assumes a correct compiler and host environment.

For an incomplete expression such as `let y = x +` followed by `ret 0`, the parser reports `E_PARSE` at the `ret` token. A postcondition such as `ens ret >= 0` can still refer to the result. Both `if` and `match` can produce values.

## Targets

`linux-x64`, `linux-arm64`, `android-arm64`, `macos-arm64`, `ios-arm64`, `windows-x64`, `wasm32`, `baremetal-x64`. Not every library or intrinsic is available on every target; each `Word.toml` under `std/` lists what its crate supports.

For `fn main() -> i64 { ret 42 }`, the test `test_all_six_minimal_binary_size_budgets` in `crates/word-codegen/src/lib.rs` asserts these upper bounds on the code generators' output: Linux x86-64 ELF 206 B, ARM64 ELF 196 B, WASM32 61 B, bare-metal x86-64 23 B, Windows PE32+ 1,536 B, macOS ARM64 Mach-O object 264 B. These are minimal-program sizes, not typical program sizes. A recorded runtime and size baseline, including where WORD is slower than C, is in [bench/BASELINE_M0.md](bench/BASELINE_M0.md).

The release pipeline includes mem2reg and inlining, with a linear scan register allocator for native code. The [Phase 4 benchmarks](bench/BENCHMARK_PHASE4.md) report median WORD release runtime divided by Apple clang `-O2` runtime on Apple M4 over five runs per variant. The ratios were **1.03x** for `sum`, **1.10x** for `bsearch` and **1.89x** for `collections`. Values above 1 mean WORD took longer.

### Native debugging

`wordc build --debug` (or `-g`) adds function symbols and DWARF v4 line tables to Linux x64 executables and macOS ARM64 Mach-O objects. On an Apple Silicon Mac, the default macOS executable link also embeds the debug sections. Without these flags the compiler uses the original compact output format.

```bash
wordc build -g examples/verified_v1_showcase.word --target=linux-x64 -o /tmp/showcase.elf
readelf --debug-dump=decodedline /tmp/showcase.elf

wordc build --debug examples/verified_v1_showcase.word --target=macos-arm64 -o /tmp/showcase
nm -n /tmp/showcase
dwarfdump --debug-line /tmp/showcase
```

Each emitted WORD function maps to its declaration file and line. Use a function breakpoint or the declaration line. Statement-level stepping, inlined call sites and local variable descriptions are outside this scope. `--release` still enables optimizations, which can remove functions. Use `--emit=obj` for a relocatable macOS object. Linux x64 debug output requires an executable.

## Self-Hosting

`selfhost/wordc_bootstrap.word` is a compiler written in WORD. CI builds it with `wordc`, uses the result to compile itself twice, and requires the stage 2 and stage 3 binaries to be byte-identical. It covers a core subset of the language, targets `linux-x64` only, and does not reimplement the SMT verifier.

## Quickstart

```bash
RUSTFLAGS="-D warnings" cargo build --release --bin wordc

./target/release/wordc verify examples/v2_1_showcase.word

./target/release/wordc run examples/v2_1_showcase.word
./target/release/wordc run examples/http_loopback_demo.word

./target/release/wordc build selfhost/wordc_bootstrap.word --release -o /tmp/wordc_s1

./target/release/wordc ws verify std/word-std
./target/release/wordc ws audit std/word-std
./target/release/wordc ws audit std/word-ui --format=agent

./target/release/wordc ws build std/word-ui --release \
  --target=linux-x64,wasm32,baremetal-x64,windows-x64,linux-arm64,android-arm64,macos-arm64,ios-arm64

python3 tools/diff_fuzz.py --cases=100 --mutations=60 --seed=2026
```

`wordc run` supports `linux-x64`, or `macos-arm64` on an Apple Silicon Mac. Run `wordc --help` for the full command list, including `ir`, `fmt`, `inspect`, `parallel-check`, `parallel-merge` and `run --interp`. `wordc ws audit` exits with code 3 when a crate exceeds its capability budget.

### Native tests

```text
wordc test <file.word|dir> [--filter=<substr>] [--release] [--std=DIR] [--format=agent|human]
```

Save these functions in `checks.word`. A test is a top-level, non-generic `test_*` function with no parameters. It passes when it returns normally with unit or an `i64` of zero. Any nonzero value, including 256, or a trap fails the case.

```word
fn test_zero() -> i64 { ret 0; }
fn test_output() eff { io } { io.println("ready"); }
```

```bash
./target/release/wordc test checks.word
./target/release/wordc test checks.word --filter=output --release --format=agent
```

The filter matches a case-sensitive substring of the function name. Directories are searched recursively. In a `Word.toml` project the manifest selects source files and dependencies for the host. A file argument selects only tests declared in that file. The verifier checks each source unit and the selected calls, including their preconditions. Tests need no `main` and can call an existing one.

The runner builds one temporary native executable per matching file or crate on Linux x64, Linux ARM64 or macOS ARM64. Each case runs in a separate process. A failure leaves later cases runnable and makes the command exit nonzero. With no matches, successful verification reports zero tests. Agent mode emits one JSON object with counts, diagnostics and per-test source, name, status, duration in microseconds, stdout and stderr.

### Verified 1.0 showcase

The [verified showcase](examples/verified_v1_showcase.word) bounds the inputs to keep the square and grid offset within `i64`. It also proves a McCarthy array read after an `inout` write via a postcondition, XOR cancellation, low-byte bounds and the IEEE-754 implication `y < 0.5` ⇒ `y < 1.0`.

```bash
./target/release/wordc verify examples/verified_v1_showcase.word --no-cache
./target/release/wordc run --release examples/verified_v1_showcase.word --no-cache
```

Expected output is `144`, `47`, `7`, `42`, `254` and `1` on separate lines, with exit code 0 and an empty `trust_assumptions` list in agent verification output.

## CI Gates

Defined in `.github/workflows/ci.yml`:

- Clippy and all workspace tests with `-D warnings`, then a release build of `wordc`
- a 1,000-query cross-check of `word-smt` against Z3 with seed 2026
- verification of the showcase examples, `std/word-std`, `std/word-ui` and the bootstrap compiler
- byte comparison of the UI's tracked and embedded WASM against a fresh workspace build, plus a Node smoke test of the Canvas host
- `wordc ws audit` on `std/word-std` and `std/word-ui` (capability budgets, fail-closed)
- `examples/v1_soundness_regressions.word` must be rejected
- the 3-stage self-hosting fixed point
- differential fuzzing: `tools/diff_fuzz.py` compares the reference interpreter with fast and `--release` builds of each available compiled target, and checks that adversarial mutations are rejected

## Workspace Layout

| Area | Crates | Role |
| :--- | :--- | :--- |
| Front end | `word-ast`, `word-surface`, `word-parse`, `word-mono`, `word-hir` | AST and source map, surface-syntax handling, lexer and parser, monomorphization of generics, Typed HIR (`word_hir::build_hir`) as the source of truth for resolved definitions, call targets, constants, expression and binding types and function summaries that both `word-verify` and `word-ir-lower` consume |
| Checking | `word-smt`, `word-verify`, `word-cap`, `word-own` | QF_LIA solver, verifier, effect and capability audit, ownership and borrow analysis |
| Packages and hashing | `word-manifest`, `word-pkg`, `word-hash` | `Word.toml` manifests and crate graph, workspace resolution and visibility, SHA-256 content hashing and proof cache |
| IR | `word-ir`, `word-ir-lower`, `word-ir-opt`, `word-ir-interp` | IR, lowering, optimizer, shared register allocation and DWARF encoder, reference interpreter |
| Backends | `word-codegen`, `word-codegen-x64`, `word-codegen-aarch64`, `word-codegen-pe64`, `word-codegen-wasm`, `word-c-abi` | Backend dispatch, per-target code generators, C header generation |
| CLI | `word-cli` | `wordc` passes the verified Typed HIR to IR lowering for single-file programs and handles workspace linking |

All crates live under `crates/`. Other directories:

| Directory | Contents |
| :--- | :--- |
| `std/word-std/` | Standard library crates, written in WORD |
| `std/word-ui/` | [Metal and Canvas demos](std/word-ui/README.md) consuming the same WORD `DrawCmd` records |
| `selfhost/` | Bootstrap compiler |
| `examples/` | Showcase programs, HTTP/1.1 loopback demo, soundness regressions |
| `bench/` | Benchmark sources and the recorded baseline |
| `tools/` | Differential fuzzer and Z3 cross-check |

[DESIGN.md](DESIGN.md) is the historical design log. Its measurements and audit notes are self-reported and were taken at the time of each version.

## License

MIT License. See [LICENSE](LICENSE).
