#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
scratch=$(mktemp -d ./check.XXXXXX)
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$PWD/$scratch"
set -x
"$lean" --version
"$lean" -o "$scratch/Model.olean" Model.lean
"$lean" Tests.lean
# Отдельная компиляция мутанта проверяет реакцию примеров независимо от общей теоремы.
sed -e '/^theorem inWindow_iff/,$d' -e 's/decide (day ≤ 15)/decide (day < 15)/' Model.lean > "$scratch/Model.lean"
(cd "$scratch" && "$lean" -o Model.olean Model.lean)
if "$lean" Tests.lean > "$scratch/errors" 2>&1; then exit 1; fi
cat "$scratch/errors"
line=$(awk '/^theorem extendedLast / {print NR}' Tests.lean)
grep -F "Tests.lean:$line:" "$scratch/errors"
shasum -a 256 Model.lean ../../../../../../inputs/deadline/Source.txt
