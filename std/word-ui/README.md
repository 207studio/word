# `std/word-ui` — Universal UI & Deterministic GPU DrawList Core

A formally SMT-verified, zero-dependency, pure WORD v2.0 UI workspace that compiles a **single codebase** into pixel-identical visual layout and unified cross-platform UX across all 6 target platforms (**macOS, iOS, Windows, Linux, Android, Web**) plus bare-metal — with **ZERO `os`**, **ZERO `io`**, **ZERO `raw_mem`**, and **ZERO runtime bounds checks**.

## Capability Separation

| Crate | Kind | `allowed_effects` | Role |
| :--- | :--- | :--- | :--- |
| `word-ui-core` | `lib` | `[]` (**100% pure**) | Layout math (`apply_safe_area`, `vstack_item`, `hstack_split`), pointer/touch `hit_test`, unified primary shortcut normalization (`is_primary_shortcut`), `PlatformId` & `DrawOp` enums, `Rect` & `SafeArea` types |
| `word-ui-draw` | `bin` | `["mem"]` (**no `os`, no `io`, no `raw_mem`**) | Deterministic 8-word `DrawCmd` encoder (`push_rect`) and multi-panel `render_dashboard_scene` writing into caller-owned `Slice<i64>` with 100% SMT-eliminated bounds checks |

Because `word-ui-core` declares `allowed_effects = []` and `word-ui-draw` declares `allowed_effects = ["mem"]`, `wordc ws audit` mathematically guarantees that UI logic can never issue syscalls, touch raw memory, leak capabilities, or diverge by host OS.

## 8-Word GPU `DrawCmd` ABI (`DRAW_STRIDE = 8`)

Every GPU primitive emitted into the caller-owned `Slice<i64>` buffer occupies exactly **8 × 64-bit signed words (64 bytes, naturally cache-line aligned)**:

| Word Offset | Field | Meaning |
| :--- | :--- | :--- |
| `base + 0` | `op` | `DrawOp` discriminant: `1=Rect`, `2=RoundedRect`, `3=TextRun`, `4=ClipPush`, `5=ClipPop` |
| `base + 1` | `x` | Logical X origin (proven `>= 0`) |
| `base + 2` | `y` | Logical Y origin (proven `>= 0`) |
| `base + 3` | `w` | Logical width (proven `>= 0`) |
| `base + 4` | `h` | Logical height (proven `>= 0`) |
| `base + 5` | `color_rgba` | Packed 32-bit `0xRRGGBBAA` color in low 32 bits |
| `base + 6` | `radius` | Corner radius in logical pixels (`0` for sharp `Rect`) |
| `base + 7` | `aux` | Op-specific auxiliary payload (glyph atlas run ID for `TextRun`, clip stack depth for `ClipPush`/`ClipPop`, `0` for `Rect`/`RoundedRect`) |

Total buffer slice length required for `N` commands is `N * DRAW_STRIDE` `i64` elements (`64 * N` bytes). `push_rect` proves `(count + 1) * DRAW_STRIDE <= buf.len` at compile time via SMT, eliminating all 8 bounds checks per command.

## Thin Platform GPU Submission Contract

Each platform shell only needs a ~150-line host adapter that:
1. Allocates/owns a flat `i64[N * 8]` draw buffer (stack array, heap slice, or WASM linear memory) and invokes `render_dashboard_scene(buf, vp_w, vp_h, platform_id)`.
2. Uploads the first `count * 64` bytes to a single instanced GPU storage/vertex buffer.
3. Issues **one instanced draw call** (`drawInstanced(6, count)`) with an SDF rounded-rect / clip / atlas shader:
   - **macOS / iOS (Metal)**: `MTLBuffer` (`storageModeShared`) bound at `[[buffer(0)]]` + `drawPrimitives(type: .triangle, vertexStart: 0, vertexCount: 6, instanceCount: count)`.
   - **Windows (D3D12)**: Upload heap `StructuredBuffer<DrawCmd>` SRV + `DrawInstanced(6, count, 0, 0)`.
   - **Linux / Android (Vulkan)**: Host-coherent SSBO `readonly buffer DrawCmds` + `vkCmdDraw(cmd, 6, count, 0, 0)`.
   - **Web (WebGPU)**: `device.queue.writeBuffer(ssbo, 0, wasmMemoryI64, ptr, count * 8)` + `pass.draw(6, count, 0, 0)`.

All layout geometry, safe-area clamping, hit testing, and shortcut normalization (`Cmd` on macOS/iOS vs `Ctrl` on Windows/Linux/Web/Android) execute identically from this single verified WORD core.

## Verification & Cross-Target Commands

```bash
# 1. SMT formal proof verification (100% proven, 0 runtime bounds checks)
wordc ws verify std/word-ui --format=agent

# 2. Capability & effect audit (word-ui-core = pure, word-ui-draw = mem only)
wordc ws audit std/word-ui --format=agent

# 3. Build native Linux Static PIE + Universal WASM32 from the same source
wordc ws build std/word-ui --target=linux-x64,wasm32 --format=agent
```
