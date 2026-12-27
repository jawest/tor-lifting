#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$1"
Z=$(mktemp -d)
trap 'rm -rf "$Z"' EXIT
cp "$src"/EvenJetLift419.lean "$Z/"
unset LEAN_PATH
lake env bash -c '
 set -euo pipefail
 export LEAN_PATH="$1:$2:$LEAN_PATH"
 lean --root="$1" -DwarningAsError=true -o "$1/EvenJetLift419.olean" "$1/EvenJetLift419.lean"
' lean "$Z" "$2" | tee "$Z/finite.log"
python3 - "$Z" <<'PY'
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);text=(w/"finite.log").read_text()
rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",text,re.M)
names=[s.split()[2] for s in (w/'EvenJetLift419.lean').read_text().splitlines() if s.startswith('#print axioms ')]
assert [n for n,_ in rows]==names and len(names)==6 and 'sorryAx' not in text
deps={a.strip() for _,s in rows for a in s.split(',') if a}
assert deps<={'propext','Classical.choice','Quot.sound'}
print(len(rows),'finite jet reports. Dependencies',sorted(deps))
PY
