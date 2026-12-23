#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../.." && pwd)"
WORD_SRC="${REPO_ROOT}/std/word-ui/web-shell/word_ui_web.word"
OUT_OBJ="${SCRIPT_DIR}/Sources/CWordUI/libword_ui.macos.arm64.o"
OUT_HDR="${SCRIPT_DIR}/Sources/CWordUI/libword_ui.macos.arm64.h"

if [[ -x "${REPO_ROOT}/target/release/wordc" ]]; then
    WORDC="${REPO_ROOT}/target/release/wordc"
elif command -v wordc >/dev/null 2>&1; then
    WORDC="$(command -v wordc)"
else
    echo "error: wordc binary not found (expected ${REPO_ROOT}/target/release/wordc or wordc in PATH)" >&2
    exit 1
fi

echo "[1/3] Compiling WORD -> Mach-O 64 ARM64 object + C11 ABI header..."
"${WORDC}" build "${WORD_SRC}" --release --target=macos-arm64 -o "${OUT_OBJ}"

echo "[2/3] Verifying generated C11 ABI header..."
cc -std=c11 -Wall -Wextra -Werror -fsyntax-only "${OUT_HDR}"
file "${OUT_OBJ}"

echo "[3/3] Building native macOS Metal host via SwiftPM..."
cd "${SCRIPT_DIR}"
swift build -c release

echo "Done! Launch with:"
echo "  ${SCRIPT_DIR}/.build/release/WordUIMacos"
