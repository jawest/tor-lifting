#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
dest=$(realpath -m -- "${1:-$HOME/tor-lifting-references}")
case "$dest/" in
  "$repo/"*) printf '%s\n' 'Choose a folder outside this repository.' >&2; exit 1 ;;
esac
mkdir -p -- "$dest"
temp=$(mktemp -d -- "$dest/.download.XXXXXX")
trap 'rm -rf -- "$temp"' EXIT
fail=0

for version in 1301.2418v1 1104.4297v1 2508.12423v1 1703.07505v3 1011.1930v2 2604.08429v2 2609.28824v1; do
  if curl -fLsS --max-time 40 "https://arxiv.org/src/$version" -o "$temp/source"; then
    if gzip -t "$temp/source" 2>/dev/null; then
      if tar -tzf "$temp/source" >/dev/null 2>&1; then
        mv -- "$temp/source" "$dest/$version.src.tar.gz"
        continue
      fi
      gzip -dc "$temp/source" >"$temp/uncompressed"
      if grep -a -m1 -E '^[[:space:]]*\\(documentclass|documentstyle|input)\b' "$temp/uncompressed" >/dev/null; then
        mv -- "$temp/uncompressed" "$dest/$version.tex"
        continue
      fi
    elif grep -a -m1 -E '^[[:space:]]*\\(documentclass|documentstyle|input)\b' "$temp/source" >/dev/null; then
      mv -- "$temp/source" "$dest/$version.tex"
      continue
    fi
  fi
  if curl -fLsS --max-time 40 "https://arxiv.org/pdf/$version" -o "$temp/pdf" &&
      test "$(head -c 5 "$temp/pdf")" = '%PDF-'; then
    mv -- "$temp/pdf" "$dest/$version.pdf"
  else
    printf 'Could not download %s; see https://arxiv.org/abs/%s\n' "$version" "$version" >&2
    fail=1
  fi
done
printf 'Reading copies: %s\n' "$dest"
exit "$fail"
