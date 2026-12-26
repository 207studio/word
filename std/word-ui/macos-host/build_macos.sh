#!/usr/bin/env bash
set -euo pipefail

host="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$host")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [[ -z "${WORDC:-}" ]]; then
    WORDC="$(command -v wordc || echo "$root/../../target/release/wordc")"
fi

cp -R "$root/Word.toml" "$root/crates" "$tmp/"
draw="$tmp/crates/word-ui-draw/src/main.word"
sed 's/^fn main() -> i64$/pub fn word_ui_self_check() -> i64/' "$root/crates/word-ui-draw/src/main.word" > "$draw"
grep -qx 'pub fn word_ui_self_check() -> i64' "$draw"
base=libword_ui.macos.arm64
"$WORDC" ws build "$tmp" --std="$root/../word-std" --crate=word-ui-draw --target=macos-arm64 --release --no-cache -o "$tmp/$base.o"
cc -x c-header -std=c11 -Wall -Wextra -Werror -fsyntax-only "$tmp/$base.h"
for file in "$base.h" "$base.o"; do
    dest="$host/Sources/CWordUI/$file"
    if [[ "${1:-}" == --check ]]; then
        cmp "$tmp/$file" "$dest"
    elif ! cmp -s "$tmp/$file" "$dest"; then
        mv "$tmp/$file" "$dest"
    fi
done

args=(--package-path "$host" --scratch-path "${SWIFT_SCRATCH_PATH:-$host/.build}" -c release)
swift build "${args[@]}"
bin="$(swift build "${args[@]}" --show-bin-path)/WordUIMacos"
"$bin" --smoke-test
echo "Launch with $bin"
