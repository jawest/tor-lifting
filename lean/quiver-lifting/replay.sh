#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
test "$#" = 1 || { echo "Usage: bash $0 /path/to/pinned-lake-checkout"; exit 2; }
checkout=$(cd "$1" && pwd)
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean=$(cd "$checkout" && lake env which lean)
env_path=$(cd "$checkout" && lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(":".join(os.path.abspath(p) for p in sys.stdin.read().strip().split(":")))')
"$lean" --version | grep -F 'version 4.19.0'
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$env_path"
test "$(git hash-object "$repo/lean/determinantal-all-ranks/DRBase.lean")" = 10ba0df01f975f0da482042ca5e4d635ed526b67
cp "$repo/lean/determinantal-all-ranks/DRBase.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/TSBase.lean")" = 0bd22d9a852a0a33674c4ec6073f3bfde0f37f94
cp "$repo/lean/two-step/TSBase.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/TSClass.lean")" = 79da503664e9b67c927136cac2ee60409eda24fa
cp "$repo/lean/two-step/TSClass.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/TSLift.lean")" = a9239a7da2a7ac34afb97658a22fd11fdcbf56ff
cp "$repo/lean/two-step/TSLift.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/MSSplice.lean")" = 68a41cdad00d6e0ae999103db30787c105f899d6
cp "$repo/lean/two-step/MSSplice.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/MSAssembly.lean")" = e880fc29a49ad5d6a2fbbbb4c4bf858ddc0fbce1
cp "$repo/lean/two-step/MSAssembly.lean" "$scratch/"
test "$(git hash-object "$repo/lean/determinantal-all-ranks/DRNumbers.lean")" = a1ccd3bf5c20c8d686c4b997c5b2a1fcafd02b17
cp "$repo/lean/determinantal-all-ranks/DRNumbers.lean" "$scratch/"
test "$(git hash-object "$repo/lean/determinantal-all-ranks/DRMinor.lean")" = 25b048fd9ead0bb15c4a1c5158218a477b12b0b2
cp "$repo/lean/determinantal-all-ranks/DRMinor.lean" "$scratch/"
test "$(git hash-object "$repo/lean/determinantal-all-ranks/DRLift.lean")" = 6f5848d726cb6ac338087c164e71fd773f311ec0
cp "$repo/lean/determinantal-all-ranks/DRLift.lean" "$scratch/"
test "$(git hash-object "$repo/lean/symmetric/SYMinor.lean")" = 878d300b3311d938467d8ccc3bb559770096d8b9
cp "$repo/lean/symmetric/SYMinor.lean" "$scratch/"
test "$(git hash-object "$repo/lean/symmetric/SYNormal.lean")" = 59c29670f3b0a5fd6ea4bb742b40d2abcb4e6a77
cp "$repo/lean/symmetric/SYNormal.lean" "$scratch/"
test "$(git hash-object "$repo/lean/symmetric/SYProject.lean")" = cb8001f48603d5e30e3a4a122c5984dfe1c907cc
cp "$repo/lean/symmetric/SYProject.lean" "$scratch/"
test "$(git hash-object "$repo/lean/two-step/TSControls.lean")" = 509ae3d440094a611d71bcd856aef2bfba68fc39
cp "$repo/lean/two-step/TSControls.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSGlue.lean")" = c1f6161d2684e2a96242a271b1e36ff06196d981
cp "$repo/lean/rank-complexes/RSGlue.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSFormula.lean")" = 8d59e8671b8b7f6c248094cf3526d4ad743fac05
cp "$repo/lean/rank-complexes/RSFormula.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSHorizon.lean")" = eff8c1b7b570a62154cc108f2cc844756423c2fb
cp "$repo/lean/rank-complexes/RSHorizon.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSCapacity.lean")" = 23eab07174c8958b62b840679e62e5ac9d266f40
cp "$repo/lean/rank-complexes/RSCapacity.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSKernel.lean")" = fcedbefd76fb39cdcc874495a5de5580b2023fea
cp "$repo/lean/rank-complexes/RSKernel.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSBump.lean")" = e0d278c7fc38faf1ac72bfde2e62edee3ed95dee
cp "$repo/lean/rank-complexes/RSBump.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSIncrease.lean")" = 2a1bfb6e14245faf34a267f65c3805096f622c17
cp "$repo/lean/rank-complexes/RSIncrease.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSExact.lean")" = cfcf2319e77cc7eeb5af06e18f3a688a5aa0b234
cp "$repo/lean/rank-complexes/RSExact.lean" "$scratch/"
test "$(git hash-object "$repo/lean/rank-complexes/RSExtreme.lean")" = 4bafe633c83499e2e1353acc6326996ff5d5d542
cp "$repo/lean/rank-complexes/RSExtreme.lean" "$scratch/"
cp "$here"/QJ*.lean "$scratch/"
cd "$scratch"
for m in DRBase TSBase TSClass TSLift MSSplice MSAssembly DRNumbers DRMinor DRLift SYMinor SYNormal SYProject TSControls RSGlue RSFormula RSHorizon RSCapacity RSKernel RSBump RSIncrease RSExact RSExtreme QJVertex QJRank QJLimit QJSlope QJUniform QJRead QJControls QJAudit; do
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-axioms.txt" QJAudit.log
python3 -B "$repo/checks/quiver-lifting.py" >finite.log
diff -u "$here/expected-finite.txt" finite.log

# Independently check the exact-rank extension against its pinned audit.
for m in QRSpan QRFrame QRCount QRLocal QRArrow QRGlobal QRSolve QRRelative QRLoops QRAudit; do
  cp "$here/$m.lean" "$scratch/"
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-exact-rank-axioms.txt" QRAudit.log
python3 -B "$repo/checks/quiver-exact-ranks.py" >exact-rank-finite.log
diff -u "$here/expected-exact-rank-finite.txt" exact-rank-finite.log

# Check the selected-relation theorem and the anchored missing-corner repair.
for m in BIShape BISelect BIRoles BIAnchor BICorner BIBarrier BISharp BIFlat BIInduced BIClass BIRank BIAudit; do
  cp "$here/$m.lean" "$scratch/"
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-selected-axioms.txt" BIAudit.log
python3 -B "$repo/checks/quiver-selected-relations.py" >selected-finite.log
diff -u "$here/expected-selected-finite.txt" selected-finite.log

# Check the exact graph cutoff for independent rows and columns at a two-dimensional vertex.
for m in SLGraph SLPoint SLNormal SLDet SLMain SLArc SLMatrix SLChart SLSharp SLRect SLAudit; do
  cp "$here/$m.lean" "$scratch/"
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log"
done
diff -u "$here/expected-slope-axioms.txt" SLAudit.log
python3 -B "$repo/checks/quiver-slope-minimax.py" >slope-finite.log
diff -u "$here/expected-slope-finite.txt" slope-finite.log
