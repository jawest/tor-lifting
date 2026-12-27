#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
checkout="$(cd "${1:?Usage: replay.sh /path/to/pinned-lake-checkout}" && pwd)"
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
base="$(cd "$checkout" && lake env printenv LEAN_PATH)"
leanexe="$(cd "$checkout" && lake env which lean)"
"$leanexe" --version | grep 'version 4.19.0'
export LEAN_PATH="$tmp:$base"
cp "$src/"*.lean "$tmp/"
for m in DRoot D4Arrow D4Orders D4Divided; do cp "$src/../split-d4/$m.lean" "$tmp/"; done
cd "$tmp"
while IFS= read -r m; do
  "$leanexe" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.out"
done < "$src/order.txt"
for m in EdgeFrame EdgeRead EdgeGeom EdgeUnequal EdgeDigits EdgeNegative EdgeAll EdgeControls; do cat "$m.out"; done > actual
diff -u "$src/expected-axioms.txt" actual
echo 'Odd Type-D replay and 27 axiom reports verified.'
