#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
(cd "$src" && sha256sum -c SOURCES.sha256 && sha256sum -c parent-sources.sha256)
cd "${1:?Pass an existing Lean 4.19 Lake checkout with pinned mathlib cache}"
M=.lake/packages/mathlib
test "$(git -C "$M" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lake env lean --version | grep 'version 4.19.0'
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/Mathlib"
cp -as -n "$PWD/$M/.lake/build/lib/lean/Mathlib/." "$W/Mathlib"
cp "$src"/*.lean "$W/"
while IFS= read -r f; do cp "$src/../$f" "$W/"; done <"$src/parent-sources.txt"
for n in Mathlib/CategoryTheory/Preadditive/Projective/Resolution Mathlib/CategoryTheory/Abelian/Projective/Resolution Mathlib/CategoryTheory/Abelian/LeftDerived; do
  if test ! -f "$W/$n.olean"; then
    mkdir -p "$W/${n%/*}"
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' lean "$W" "$M" "$n"
  fi
done
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  for n in $(cat "$2/order.txt"); do
    echo "$n"
    lean -j2 --root="$1" -DwarningAsError=true -o "$1/$n.olean" "$1/$n.lean" > "$1/$n.log" 2>&1 || { cat "$1/$n.log";exit 1; }
  done
  lean -j2 --root="$1" -DwarningAsError=true "$1/SeriesAudit419.lean" | tee "$1/audit.log"
' lean "$W" "$src"
python3 "$src/check.py" "$src/SeriesAudit419.lean" "$W/audit.log"
cmp "$W/audit.log" "$src/audit.log"

