#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
checkout=$(cd "${1:?Usage: bash lean/two-step/replay.sh /path/to/pinned-lake-checkout}" && pwd)
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean=$(cd "$checkout" && lake env which lean)
env_path=$(cd "$checkout" && lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(":".join(os.path.abspath(p) for p in sys.stdin.read().strip().split(":")))')
"$lean" --version | grep -F 'version 4.19.0'
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$env_path"
cp "$repo/lean/determinantal-all-ranks/DRBase.lean" "$scratch/"
cp "$here"/TS*.lean "$here"/MS*.lean "$scratch/"
cd "$scratch"
for m in DRBase TSBase TSClass TSLift TSInvariant TSIntrinsic TSControls TSJoint TSAudit MSSplice MSAssembly MSHom MSDepth MSIntrinsic MSContrast MSFour MSNatural MSAudit; do
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-two-axioms.txt" TSAudit.log
diff -u "$here/expected-many-axioms.txt" MSAudit.log
python3 -B "$repo/checks/two-step-complexes.py" > two.log
diff -u "$here/expected-two-finite.txt" two.log
python3 -B "$repo/checks/bounded-complexes.py" > many.log
diff -u "$here/expected-many-finite.txt" many.log
