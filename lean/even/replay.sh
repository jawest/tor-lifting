#!/usr/bin/env bash
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
(cd "$SRC" && sha256sum -c SOURCES.sha256 && sha256sum -c parent-sources.sha256)
cd "${1:?give a pinned Lean 4.19.0 Lake checkout with a populated Mathlib cache}"
M=$PWD/.lake/packages/mathlib
test "$(git -C "$M" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
unset LEAN_PATH
lake env lean --version | grep 'version 4.19.0,'
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/Mathlib"
python3 - "$M" "$W" <<'PY'
from pathlib import Path
import sys
root=Path(sys.argv[1])/'.lake/build/lib/lean'
out=Path(sys.argv[2])
for f in (root/'Mathlib').rglob('*.olean'):
 p=out/f.relative_to(root)
 p.parent.mkdir(exist_ok=True,parents=True)
 p.symlink_to(f)
PY
if test -n "${MATHLIB_EXTRA:-}"; then
  while read -r n; do
    if test ! -e "$W/$n.olean" && test -s "$MATHLIB_EXTRA/$n.olean"; then
      echo "Using pinned cache $n"
      mkdir -p "$(dirname "$W/$n.olean")"
      ln -s "$MATHLIB_EXTRA/$n.olean" "$W/$n.olean"
    fi
  done < "$SRC/cache-order.txt"
fi
cp "$SRC"/*.lean "$W/"
while IFS=" " read -r name path; do cp "$SRC/$path" "$W/$name"; done < "$SRC/parent-sources.txt"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  while read -r n; do
    if test ! -f "$1/$n.olean";then
      echo "Building pinned $n" >&2
      mkdir -p "$(dirname "$1/$n")"
      lean --root="$2" -o "$1/$n.olean" "$2/$n.lean"
    fi
  done < "$3/cache-order.txt"
  while read -r n;do
    echo "Checking $n" >&2
    lean --root="$1" -DwarningAsError=true -o "$1/$n.olean" "$1/$n.lean"
  done < "$3/module-order.txt"
  lean --root="$1" -DwarningAsError=true "$1/EvenAudit419.lean" > "$1/new.log"
' lean "$W" "$M" "$SRC" | tee "$W/replay.log"
cat "$W/new.log"
python3 - "$SRC" "$W" <<'PY'
import re,sys,pathlib
src=pathlib.Path(sys.argv[1]); tmp=pathlib.Path(sys.argv[2])
def check(names,out):
 text=(tmp/out).read_text()
 assert 'sorryAx' not in text
 rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",text,re.M)
 assert len(names)==len(rows),(len(names),len(rows))
 if out=='new.log':assert names==[n for n,_ in rows]
 deps={a.strip() for _,s in rows for a in s.split(',') if a}
 assert deps<={'propext','Classical.choice','Quot.sound'},deps
 print(out,len(rows),'reports, dependencies',sorted(deps))
def names(n):return [s.split()[2] for s in (src/(n+'.lean')).read_text().splitlines() if s.startswith('#print axioms ')]
check([z for n in (src/'module-order.txt').read_text().split() for z in names(n)],'replay.log')
check(names('EvenAudit419'),'new.log')
PY

