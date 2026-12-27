#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
checkout="$(cd "${1:?Usage: replay.sh /path/to/pinned-lake-checkout}" && pwd)"
pin=c44e0c8ee63ca166450922a373c7409c5d26b00b
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = "$pin"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
base="$(cd "$checkout" && lake env printenv LEAN_PATH)"
leanexe="$(cd "$checkout" && lake env which lean)"
"$leanexe" --version | grep 'version 4.19.0'
export LEAN_PATH="$tmp:$base"
cp "$src/"*.lean "$tmp/"
cd "$tmp"
for m in DRoot D4Arrow D4Orders D4Deep D4Boundary D4Visible D4Divided D4LabelCore D4All \
  AToricScalar419 AToricTransport419 AToricAdjacentChain419 AToricPeriodicExact419 AToricPeriodicBundle419 AToricFixed419 AToricHomologyTest419 D4Derived; do
  "$leanexe" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done > actual
# The archive lists reports in a different order from the dependency build.
diff -u <(LC_ALL=C sort "$src/expected-axioms.txt") <(LC_ALL=C sort actual)
test "$(wc -l < actual)" -eq 258
echo '258 pinned axiom reports verified.'
