# WORD: Witness-Oriented Refined Deterministic Language (v2.2)

WORD is a systems programming language and compiler (`wordc`) built for AI coding agents and systems engineers. It is proof-first: contracts and safety obligations are checked at compile time by a built-in solver, and whatever is not proven is an explicit trusted boundary. The compiler is a Rust workspace of 23 crates with no external dependencies. It emits native code and WebAssembly itself, without LLVM or C transpilation.

## Verification Scope

The verifier is a built-in linear integer (QF_LIA) solver over checked `i128` arithmetic.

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
- nonlinear and floating-point reasoning: the solver over-approximates, and an obligation it cannot prove is rejected or reported as unknown, never treated as proven

Functional correctness is only as strong as the contracts you write. Properties that no contract states, and everything behind the trusted boundary, still need testing. The compiler itself is covered by over 1,000 unit and integration tests (`cargo test --workspace`) and a differential fuzzer.

A successful `verify` prints `PROVEN OK`, or `PROVEN (with trusted assumptions: ...)` naming what the result rests on: `raw_mem`, `ffi`, `diverge`, `rt.trap`, `unverified_generic`. With `--format=agent` the same list is in the `"trust_assumptions": [...]` array of the JSON output.

## Targets

`linux-x64`, `linux-arm64`, `android-arm64`, `macos-arm64`, `ios-arm64`, `windows-x64`, `wasm32`, `baremetal-x64`. Not every library or intrinsic is available on every target; each `Word.toml` under `std/` lists what its crate supports.

For `fn main() -> i64 { ret 42 }`, the test `test_all_six_minimal_binary_size_budgets` in `crates/word-codegen/src/lib.rs` asserts these upper bounds on the code generators' output: Linux x86-64 ELF 206 B, ARM64 ELF 196 B, WASM32 61 B, bare-metal x86-64 23 B, Windows PE32+ 1,536 B, macOS ARM64 Mach-O object 264 B. These are minimal-program sizes, not typical program sizes. A recorded runtime and size baseline, including where WORD is slower than C, is in [bench/BASELINE_M0.md](bench/BASELINE_M0.md).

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

## CI Gates

Defined in `.github/workflows/ci.yml`:

- Clippy and all workspace tests with `-D warnings`, then a release build of `wordc`
- verification of the showcase examples, `std/word-std`, `std/word-ui` and the bootstrap compiler
- `wordc ws audit` on `std/word-std` and `std/word-ui` (capability budgets, fail-closed)
- `examples/v1_soundness_regressions.word` must be rejected
- the 3-stage self-hosting fixed point
- differential fuzzing: `tools/diff_fuzz.py` compares the reference interpreter with fast and `--release` builds of each available compiled target, and checks that adversarial mutations are rejected

## Workspace Layout

| Area | Crates | Role |
| :--- | :--- | :--- |
| Front end | `word-ast`, `word-surface`, `word-parse`, `word-mono`, `word-hir` | AST and source map, surface-syntax handling, lexer and parser, monomorphization of generics, typed HIR (`word_hir::build_hir`): the single source of resolved definitions, call targets, constants, expression and binding types and function summaries that both `word-verify` and `word-ir-lower` consume |
| Checking | `word-smt`, `word-verify`, `word-cap`, `word-own` | QF_LIA solver, verifier, effect and capability audit, ownership and borrow analysis |
| Packages and hashing | `word-manifest`, `word-pkg`, `word-hash` | `Word.toml` manifests and crate graph, workspace resolution and visibility, SHA-256 content hashing and proof cache |
| IR | `word-ir`, `word-ir-lower`, `word-ir-opt`, `word-ir-interp` | IR, lowering, optimizer, reference interpreter |
| Backends | `word-codegen`, `word-codegen-x64`, `word-codegen-aarch64`, `word-codegen-pe64`, `word-codegen-wasm`, `word-c-abi` | Backend dispatch, per-target code generators, C header generation |
| CLI | `word-cli` | The `wordc` binary |

All crates live under `crates/`. Other directories:

| Directory | Contents |
| :--- | :--- |
| `std/word-std/` | Standard library crates, written in WORD |
| `std/word-ui/` | UI layout and draw-list core in WORD, plus two demo hosts (see [its README](std/word-ui/README.md)) |
| `selfhost/` | Bootstrap compiler |
| `examples/` | Showcase programs, HTTP/1.1 loopback demo, soundness regressions |
| `bench/` | Benchmark sources and the recorded baseline |
| `tools/` | Differential fuzzer |

[DESIGN.md](DESIGN.md) is the historical design log. Its measurements and audit notes are self-reported and were taken at the time of each version.

## License

MIT License. See [LICENSE](LICENSE).
