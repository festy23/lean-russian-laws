#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
src=../../../../../../inputs/weak-test/Model.lean
set -x
"$lean" --version
cp "$src" Original.lean
"$lean" Original.lean
sed 's/18 ≤ age/18 < age/' Original.lean > Mutant.lean
diff -u Original.lean Mutant.lean || test "$?" -eq 1
"$lean" Mutant.lean
cat Original.lean Checks.lean > OriginalChecked.lean
cat Mutant.lean Checks.lean > MutantChecked.lean
"$lean" OriginalChecked.lean
if "$lean" MutantChecked.lean > mutant-diagnostic.txt 2>&1; then exit 1; fi
cat mutant-diagnostic.txt
rg -F 'discount 18 = true' mutant-diagnostic.txt
cp Mutant.lean MutantWitness.lean
echo 'example : discount 18 = false := rfl' >> MutantWitness.lean
"$lean" MutantWitness.lean
