# WORD `word-ui` Native macOS Metal Host (`macos-host`)

Production SwiftPM + Metal host package that links WORD's compiled **Mach-O 64-bit ARM64** object (`libword_ui.macos.arm64.o`, **4,176 B**) and auto-generated **C11 ABI header** (`libword_ui.macos.arm64.h`, **1,237 B**) directly — **zero C transpilation** and **zero layout math in Swift**.

## Architecture

```text
std/word-ui/web-shell/word_ui_web.word
        │
        ▼  wordc build --release --target=macos-arm64
Sources/CWordUI/libword_ui.macos.arm64.o   (4,176 B Mach-O 64-bit arm64 object)
Sources/CWordUI/libword_ui.macos.arm64.h   (1,237 B C11 ABI header)
        │
        ▼  Sources/CWordUI/include/module.modulemap (module CWordUI)
Sources/WordUIMacos/WordUIMetalApp.swift   (AppKit NSWindow + MTKView + inline MSL SDF shader)
```

### Direct C11 ABI Calls (`CWordUI`)

Every frame and input event in `WordUIMetalApp.swift` calls directly into the compiled WORD ARM64 machine code:

| Symbol | Purpose |
| --- | --- |
| `layout_rect_field(vp_w, vp_h, platform, item_id, field_id)` | Queries `(x, y, w, h)` for layout items `0..7` (SafeArea container, sidebar, header, 4 responsive cards, status bar) |
| `hit_card(vp_w, vp_h, platform, px, py)` | Pointer hover & click hit-testing against cards `0..3` (`-1` on miss) |
| `safe_area_inset(platform, edge)` | Platform safe-area top/bottom insets |
| `is_primary_mod(platform, mods)` | `Cmd` ↔ `Ctrl` shortcut normalization |
| `main()` | Runs WORD's built-in self-check (`42` on pass) |

## Requirements

- macOS 14+ (Apple Silicon / `arm64`)
- Xcode 15+ / Swift 5.9+ toolchain
- `wordc` compiler binary (prebuilt at `../../../target/release/wordc` or on `PATH`)

## Build & Run (1 Command)

```bash
./build_macos.sh
./.build/release/WordUIMacos
```

Or build only the SwiftPM host (using the prebuilt Mach-O `.o` already in `Sources/CWordUI/`):

```bash
swift build -c release
./.build/release/WordUIMacos
```

## Interactive Controls

- **Resize window**: Live Metal instanced rendering driven by WORD's responsive layout (`< 560 px` collapses sidebar automatically).
- **Hover / Click cards**: Live `hit_card` highlight and selection.
- **Keys `1`–`6`**: Switch `PlatformId` (`1` macOS, `2` Windows, `3` Linux, `4` Web, `5` Android, `6` iOS) to inspect SafeArea insets and primary modifier behavior live.
- **`Cmd+K` / `Ctrl+K`**: Live `is_primary_mod` shortcut normalization test.
