# WORD macOS Metal host

On Apple Silicon with macOS 14+, Swift 5.9+ and the macOS SDK, run from this directory with `wordc` on PATH or `WORDC` set to its absolute path.

```bash
./build_macos.sh --check
```

The script recompiles WORD without the cache, checks the C11 header and compares the generated header and object with the tracked pair in `Sources/CWordUI`. Omit `--check` to refresh both. It then builds the release executable, runs `--smoke-test` without opening a window and prints the launch path. Set `SWIFT_SCRATCH_PATH` to move SwiftPM output outside the default `.build` directory.

To use the tracked artifacts directly, run the following commands. Omit `--smoke-test` to open the demo.

```bash
swift build -c release
"$(swift build -c release --show-bin-path)/WordUIMacos" --smoke-test
```

## Build and frame contract

The build stages the workspace manifest and crates in a temporary directory. It renames only the draw binary's `fn main` declaration to `pub fn word_ui_self_check` so Swift owns the process entry point. The compiled workspace exports `word_ui_draw__word_ui_self_check` and `word_ui_draw__render_dashboard_scene`. The generated header is imported through the CWordUI module map.

Swift lends WORD a mutable array of 128 Int64 elements for the duration of one call. The generated `word_slice_t` carries a pointer and element count. The [DrawCmd contract](../README.md) supplies geometry, RGBA and corner radius for every instance. The decoder rejects out-of-range counts, invalid fields and unsupported opcodes. Metal receives one 64-byte instance per command and issues a six-vertex instanced draw. The smoke test checks the linked self-check result (42), decoded records, hit boundaries and shortcut mapping. With a Metal device it also renders to an offscreen texture using the view's pipeline and checks pixels. Without a device it reports the skipped GPU check.

## Controls

Resize to change the logical viewport. The dashboard stacks four cards vertically beside the sidebar. Hover or click to outline a card. Hit tests use the displayed card boxes and exclude the right and bottom edges. Keys 1–6 select macOS, Windows, Linux, Web, Android and iOS presets respectively. Cmd+K and Ctrl+K exercise the core's primary shortcut mapping.
