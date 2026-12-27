#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
checkout=$(cd "${1:?Usage: bash lean/symmetric/replay.sh /path/to/pinned-lake-checkout}" && pwd)
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean=$(cd "$checkout" && lake env which lean)
env_path=$(cd "$checkout" && lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(":".join(os.path.abspath(p) for p in sys.stdin.read().strip().split(":")))')
"$lean" --version | grep -F 'version 4.19.0'
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$env_path"
for m in DRSegment DRNumbers DRMinor DRSpan DRBase DRLift DRQuot DRMain DRUniversal; do
  cp "$repo/lean/determinantal-all-ranks/$m.lean" "$scratch/"
done
cp "$here"/SY*.lean "$scratch/"
cd "$scratch"
for m in DRSegment DRNumbers DRMinor DRSpan DRBase DRLift DRQuot DRMain DRUniversal SYMinor SYNormal SYProject SYRead SYTrunc SYGeo SYDerived SYFixtures SYAudit; do
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-axioms.txt" SYAudit.log
python3 -B "$repo/checks/symmetric-two-level.py" > finite.log
diff -u "$here/expected-finite.txt" finite.log
