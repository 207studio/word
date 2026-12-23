# WORD — Witness-Oriented Refined Deterministic Language (v2.2)

**Zero-Test, Formally SMT-Verified, Ultra-Lightweight, 6-Platform Direct-Native Systems Programming Language.**

WORD is built from first principles for AI coding agents and systems engineers:
- **Zero External Compiler Dependencies**: 7 modular pure-`std` Rust crates (`word-ast`, `word-smt`, `word-hash`, `word-pkg`, `word-verify`, `word-codegen`, `word-cli`), `0` external crates, `176/176` tests passing with `-D warnings`.
- **Zero Unit Tests Needed**: Built-in checked `i128` QF_LIA SMT solver with Cone-of-Influence (COI) slicing statically proves array/slice bounds, signed 64-bit overflow freedom, shift bounds `[0, 64)`, division-by-zero freedom, linear resource consumption, and `view`/`.rodata` immutability at compile time.
- **Direct `3 ISA × 4 Containers` Native Codegen (6 Platforms + Bare-Metal, No LLVM, No C Transpilation)**:
  - **Minimal `ret 42` binary sizes**:
    - Linux x86-64 Static PIE W^X ELF64: **`206 B`**
    - Linux / Android ARM64 Static PIE W^X ELF64: **`196 B`**
    - WebAssembly 1.0 (`wasm32`): **`61 B`**
    - Bare-Metal x86-64 Flat Binary: **`23 B`**
    - Windows x86-64 PE32+ Console `.exe` (W^X + High-Entropy ASLR): **`1,536 B`**
    - macOS / iOS ARM64 Mach-O 64 `.o` + C11 ABI `.h`: **`264 B`**
- **True 3-Stage Self-Hosting Bootstrap Fixed-Point**: `selfhost/wordc_bootstrap.word` (68 functions, 695 SMT obligations, `106.9 ms` verified) compiles itself with **`SHA-256(Stage-2) == SHA-256(Stage-3)`** (`40,350 B`, zero Rust in Stage-3).
- **Differential Fuzzing & Soundness Certified**: `tools/diff_fuzz.py` passes **`300/300` (100%)** bit-exact `linux-x64 == wasm32` parity and **`120/120` (100%)** adversarial mutation rejections.

## Quickstart

```bash
# Build the zero-dependency WORD v2.2 compiler
RUSTFLAGS="-D warnings" cargo build --release

# Verify & run the v2.2 feature showcase (Payload Tagged Unions + POSIX fs/net/os + 1-shot DX)
./target/release/wordc run examples/v2_1_showcase.word

# Verify & run the live loopback HTTP/1.1 demo (linear Conn resource, zero raw_mem)
./target/release/wordc run examples/http_loopback_demo.word

# Cross-compile the pure 6-platform UI core across all 8 targets in one command
./target/release/wordc ws build std/word-ui --release \
  --target=linux-x64,wasm32,baremetal-x64,windows-x64,linux-arm64,android-arm64,macos-arm64,ios-arm64

# Audit per-crate capability budgets (fail-closed exit 3 on violation)
./target/release/wordc ws audit std/word-ui --format=agent

# Run differential fuzzer (linux-x64 == wasm32 + adversarial soundness)
python3 tools/diff_fuzz.py --cases=300 --mutations=120 --seed=2026
```

## Workspace Layout

| Directory | Description |
| :--- | :--- |
| `crates/word-ast` | Lexer, LL(2) parser, `SourceMap`, `pub`/`use`/`const`/`u8`/`Slice<T>`/Payload Tagged Unions/`for`/`LetMatch` |
| `crates/word-smt` | Checked `i128` QF_LIA SMT solver with COI $O(E)$ slicing & isolated box-variable pruning |
| `crates/word-hash` | Pure-`std` NIST FIPS 180-4 SHA-256, domain-separated `ABI_V2`/`PROOF_V2` Merkle hashing, sharded `CrateProofCache` |
| `crates/word-pkg` | Zero-dep `Word.toml` workspace/crate DAG (Kahn sort), visibility & anti-spoofing, BFS link-time DCE |
| `crates/word-verify` | Formal verifier, per-crate `allowed_effects` capability budgets, zero-copy `Slice`/`u8` & UAF/view soundness |
| `crates/word-codegen` | Deterministic `BTreeMap` backends: `x64` (ELF64 PIE + Bare-Metal), `aarch64` (ELF64), `macho64`, `pe64`, `wasm`, C11 `.h` |
| `crates/word-cli` | `wordc` & `wordc ws verify\|build\|inspect\|audit\|parallel-merge` with strict fail-closed exit codes (`0/1/2/3/4`) |
| `selfhost/` | Self-hosting WORD compiler (`wordc_bootstrap.word`) achieving `Stage-2 == Stage-3` SHA-256 fixed-point |
| `std/word-ui/` | Platform-neutral pure WORD UI layout & GPU DrawList core + live 1,716 B WASM web shell + native macOS Swift/Metal host |
| `tools/diff_fuzz.py` | Differential fuzzer (`linux-x64 == wasm32`) + adversarial mutation soundness harness |
| `examples/` & `bench/` | Showcase programs, HTTP/1.1 loopback demo, and 16-attack soundness regression suite |

## License

MIT License — see [LICENSE](LICENSE).
