#!/usr/bin/env bash
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
(cd "$SRC" && sha256sum -c SOURCES.sha256)
cd "${1:?Pass checkout with pinned Mathlib and Lean 4.19 on PATH}"
M=.lake/packages/mathlib
test "$(git -C "$M" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lake env lean --version | grep -q 'version 4.19.0'
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/Mathlib"
cp -as -n "$PWD/$M/.lake/build/lib/lean/Mathlib/." "$W/Mathlib"
cp "$SRC"/*.lean "$W/"
for N in Mathlib/CategoryTheory/Preadditive/Projective/Resolution Mathlib/CategoryTheory/Abelian/Projective/Resolution Mathlib/CategoryTheory/Abelian/LeftDerived Mathlib/Algebra/Group/Pointwise/Finset/Scalar Mathlib/Order/Fin/Tuple Mathlib/Data/Fin/Tuple/NatAntidiagonal Mathlib/Algebra/Order/Antidiag/Pi Mathlib/Algebra/Order/Antidiag/Finsupp Mathlib/Data/Finsupp/Weight Mathlib/RingTheory/MvPowerSeries/Basic Mathlib/Tactic/MoveAdd Mathlib/RingTheory/PowerSeries/Basic Mathlib/Order/GameAdd Mathlib/Data/DFinsupp/WellFounded Mathlib/Data/Finsupp/WellFounded Mathlib/RingTheory/MvPowerSeries/LexOrder Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors Mathlib/RingTheory/MvPowerSeries/Inverse; do
  if test ! -f "$W/$N.olean"; then
    mkdir -p "$W/${N%/*}"
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' lean "$W" "$M" "$N"
  fi
done
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  for n in $(cat "$2/module-order.txt"); do
    lean --root="$1" -DwarningAsError=true -o "$1/$n.olean" "$1/$n.lean"
  done
' lean "$W" "$SRC" | tee "$W/axioms.txt"
python3 - "$W/axioms.txt" "$SRC/expected-axioms.txt" <<'PYTHON'
import re,sys,pathlib,difflib
got=pathlib.Path(sys.argv[1]).read_text()
expected=pathlib.Path(sys.argv[2]).read_text()
rows=[]
for n, s in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",got,re.M):
    axioms=sorted({a.strip() for a in s.split(',') if a.strip()})
    assert set(axioms) <= {'propext','Classical.choice','Quot.sound'}, (n,axioms)
    rows.append(f'{n}: {", ".join(axioms)}\n')
assert 'sorryAx' not in got
actual=''.join(rows)
if actual!=expected:
    sys.stderr.writelines(difflib.unified_diff(expected.splitlines(True),actual.splitlines(True)))
    raise SystemExit(1)
print(f"Verified {len(rows)} named axiom reports")
PYTHON
