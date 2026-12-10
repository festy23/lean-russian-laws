#!/bin/sh
set -eux
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
"$lean" --version
cp ../snapshot/Model.lean Model.lean
shasum -a 256 Model.lean
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" Checks.lean
mkdir -p mutant
sed 's/day ≤ 7/day < 7/' Model.lean > mutant/Model.lean
cp Checks.lean mutant/Checks.lean
cd mutant
if "$lean" -o Model.olean Model.lean > result.log 2>&1; then exit 1; fi
cat result.log
# Проверяем типизацию измененного определения и независимые дела отдельно.
sed -n '1p' Model.lean > MutantDef.lean
"$lean" -o MutantDef.olean MutantDef.lean
sed -e 's/^import Model$/import MutantDef/' -e '/^#print axioms/d' Checks.lean > MutantChecks.lean
if LEAN_PATH=. "$lean" MutantChecks.lean > cases.log 2>&1; then exit 1; fi
cat cases.log
