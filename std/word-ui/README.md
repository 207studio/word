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

Two demo hosts exist. Both compile `web-shell/word_ui_web.word`, a standalone module separate from the two crates above, and query it for layout rectangles, safe-area insets, hit tests and shortcuts. Neither consumes the `DrawCmd` buffer.

| Host | Rendering |
| :--- | :--- |
| `web-shell/index.html` | WASM module in a browser, drawn with Canvas 2D. A platform selector switches `PlatformId`; it does not run on those platforms |
| `macos-host/` | Swift package linking the `macos-arm64` object, drawn with Metal (see [macos-host/README.md](macos-host/README.md)) |

## Platform GPU Submission (design sketch, not implemented)

The `DrawCmd` layout is intended to be uploaded to a GPU buffer and drawn with one instanced call per frame. No host in this repository does that. There is no D3D12, Vulkan or WebGPU host, and no Windows, Linux, Android or iOS host of any kind.

## Verification and Build Commands

```bash
wordc ws verify std/word-ui --format=agent

wordc ws audit std/word-ui --format=agent

wordc ws build std/word-ui --target=linux-x64,wasm32 --format=agent
```

The first two are CI gates. CI does not verify or rebuild `web-shell/word_ui_web.word` or either host.
