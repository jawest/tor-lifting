#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
checkout="$(cd "${1:?Usage: replay.sh /path/to/pinned-lake-checkout}" && pwd)"
cd "$checkout"
M="$checkout/.lake/packages/mathlib"
test "$(git -C "$M" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lake env lean --version | grep 'version 4.19.0'
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/Mathlib"
cp -as -n "$M/.lake/build/lib/lean/Mathlib/." "$W/Mathlib"
cp "$src/"*.lean "$W/"
while read -r n; do
  case "$n" in AToric*) cp "$src/../$n.lean" "$W/";; esac
done < "$src/order.txt"
while read -r n; do
  if test ! -f "$W/$n.olean"; then
    mkdir -p "$W/${n%/*}"
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' lean "$W" "$M" "$n"
  fi
done < "$src/mathlib-imports.txt"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  while read -r n; do
    lean -j2 --root="$1" -DwarningAsError=true -o "$1/$n.olean" "$1/$n.lean"
  done < "$2/order.txt"
  lean -j2 --root="$1" -DwarningAsError=true "$1/DetAudit419.lean" >"$1/det-axioms"
  lean -j2 --root="$1" -DwarningAsError=true "$1/RxAudit419.lean" >"$1/rect-axioms"
' lean "$W" "$src"
diff -u "$src/expected-det-axioms.txt" "$W/det-axioms"
diff -u "$src/expected-rect-axioms.txt" "$W/rect-axioms"
echo '203 standard-only axiom reports verified.'
