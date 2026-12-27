#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/replay.sh"
bash "$SRC/finite.sh" "$PWD" "$W"
python3 "$SRC/raw.py" >"$W/raw.log"
cmp "$SRC/raw.log" "$W/raw.log"
python3 "$SRC/check-all.py" >"$W/exhaustive.log"
cmp "$SRC/exhaustive.log" "$W/exhaustive.log"
echo 'Raw and exhaustive checks match.'
