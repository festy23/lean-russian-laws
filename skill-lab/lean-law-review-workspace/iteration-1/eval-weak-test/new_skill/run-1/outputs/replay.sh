#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
src=../../../../../../inputs/weak-test/Model.lean
mkdir -p original mutant
cp "$src" original/Model.lean
sed 's/18 ≤ age/18 < age/' original/Model.lean > mutant/Model.lean
"$lean" --version
shasum -a 256 original/Model.lean mutant/Model.lean
diff -u original/Model.lean mutant/Model.lean || test "$?" -eq 1
for d in original mutant; do
  echo "$lean $d/Model.lean"
  "$lean" "$d/Model.lean"
  echo 'exit 0'
  cat "$d/Model.lean" Witness.lean > "$d/Checked.lean"
  echo "$lean $d/Checked.lean"
  status=0
  "$lean" "$d/Checked.lean" || status=$?
  echo "exit $status"
  if [ "$d" = original ]; then test "$status" -eq 0; else test "$status" -eq 1; fi
done
