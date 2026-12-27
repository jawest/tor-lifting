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
d4=(DRoot D4Arrow D4Orders D4Deep D4Boundary D4Visible D4Divided D4LabelCore D4All)
mods=(D6Visible D6Controls EvenVisible EvenControls EvenDispatch DispatchControls EvenComplete HighControls)
for m in "${d4[@]}"; do cp "$src/../split-d4/$m.lean" "$tmp/"; done
cp "$src/"*.lean "$tmp/"
cd "$tmp"
for m in "${d4[@]}"; do
  "$leanexe" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done > prerequisite-actual
# All replayed D4 reports must appear in the existing D4 audit.
test "$(wc -l < prerequisite-actual)" -eq 209
LC_ALL=C comm -23 <(LC_ALL=C sort prerequisite-actual) <(LC_ALL=C sort "$src/../split-d4/expected-axioms.txt") > unexpected
test ! -s unexpected
for m in "${mods[@]}"; do
  "$leanexe" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done > actual
diff -u "$src/expected-axioms.txt" actual
echo 'Split even Type-D replay and axiom audit passed.'
