# `std/word-ui`: UI Layout and DrawList Core

A small UI core written in WORD: layout math, safe areas, hit testing, shortcut normalization and a draw-command encoder. It has no external dependencies and its capability budgets exclude `os`, `io` and `raw_mem`. Both crates declare the same 8 targets: `linux-x64`, `wasm32`, `baremetal-x64`, `windows-x64`, `linux-arm64`, `android-arm64`, `macos-arm64`, `ios-arm64`.

## Capability Separation

| Crate | Kind | `allowed_effects` | Role |
| :--- | :--- | :--- | :--- |
| `word-ui-core` | `lib` | `[]` | Layout math (`apply_safe_area`, `vstack_item`, `hstack_split`), pointer/touch `hit_test`, primary shortcut normalization (`is_primary_shortcut`), `PlatformId` and `DrawOp` enums, `Rect` and `SafeArea` types |
| `word-ui-draw` | `bin` | `["mem"]` | 8-word `DrawCmd` encoder (`push_rect`) and `render_dashboard_scene`, writing into a caller-owned `Slice<i64>` |

`wordc ws audit` checks that each crate stays within its declared budget and exits with code 3 otherwise.

## 8-Word `DrawCmd` Layout (`DRAW_STRIDE = 8`)

Each command in the caller-owned `Slice<i64>` buffer occupies 8 signed 64-bit words (64 bytes):

| Word Offset | Field | Meaning |
| :--- | :--- | :--- |
| `base + 0` | `op` | `DrawOp` discriminant: `1=Rect`, `2=RoundedRect`, `3=TextRun`, `4=ClipPush`, `5=ClipPop` |
| `base + 1` | `x` | Logical X origin |
| `base + 2` | `y` | Logical Y origin |
| `base + 3` | `w` | Logical width |
| `base + 4` | `h` | Logical height |
| `base + 5` | `color_rgba` | Packed 32-bit `0xRRGGBBAA` color in the low 32 bits |
| `base + 6` | `radius` | Corner radius in logical pixels (`0` for `Rect`) |
| `base + 7` | `aux` | Reserved for op-specific payload |

`push_rect` is the only encoder. It emits `Rect` or `RoundedRect` and writes `0` to `aux`; `TextRun`, `ClipPush` and `ClipPop` are reserved values that nothing emits yet. A buffer for `N` commands needs `N * DRAW_STRIDE` elements. `push_rect` requires `(count + 1) * DRAW_STRIDE <= buf.len`, which is proven at compile time, so its stores carry no runtime bounds checks. It places no contract on the geometry values themselves.

## Hosts

Both demos build the workspace binary from `crates/word-ui-draw/src/main.word` and its `word-ui-core` dependency. Each frame calls `render_dashboard_scene` once with a writable 128-element i64 slice. Its contract requires a width of 320–16384 and height of 240–16384. It returns seven commands in order, covering the safe-area background, sidebar, header and four vertically stacked cards. Short viewports can clip cards. The sidebar stays visible.

The hosts validate the count and records before drawing. They use the root geometry for inset telemetry and pass card rectangles from the displayed frame to the core's half-open `hit_test`. Hover and selection add outlines. The core tests Cmd (8) on macOS and iOS and Ctrl (1) elsewhere.

The draw crate imports `Result` from the bundled `std-core` package. Its self-check decodes records by stride, applies a static closure for each expected rectangle and propagates the first failed check with `?`. Workspace verification includes the two UI crates and `std-core`.

| Host | Submission |
| :--- | :--- |
| [macos-host](macos-host/README.md) | Swift imports the generated ARM64 C header and links the Mach-O object. Metal draws one batch of instanced quads. |
| [web-shell/index.html](web-shell/index.html) | Canvas 2D draws the records from embedded WASM. The host grows linear memory by one page once and passes the new page's byte offset and a length in words. The platform buttons simulate presets. |

The workspace replaces both standalone layout implementations. Integrations using the old coordinate API should rebuild and call `word_ui_draw__render_dashboard_scene` instead. There are no native Windows, Linux, Android or iOS hosts and no WebGPU renderer.

## Verification and reproducible assets

From the repository root with `wordc` on PATH, run the two workspace CI gates.

```bash
wordc ws verify std/word-ui --no-cache
wordc ws audit std/word-ui
```

CI also runs the two Node checks below. Run the Metal check on an Apple Silicon Mac. Both build scripts honor `WORDC`. With `--check` they compare freshly compiled bytes against tracked assets. Omit that flag to update the assets with the same compiler.

```bash
node std/word-ui/web-shell/build_web.mjs --check
node std/word-ui/web-shell/smoke.mjs
std/word-ui/macos-host/build_macos.sh --check
```

The web build updates both `word_ui_web.wasm` and the embedded payload in `index.html`. Open the HTML directly in a modern browser. The Node smoke test runs the embedded module and page script with a small Canvas stub. It checks calls and interactions without browser pixel readback. The macOS check requires Apple Silicon and runs the compiled host headlessly.
