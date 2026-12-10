#!/bin/sh
set -eux
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
"$lean" --version
shasum -a 256 Model.lean
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" Witness.lean
if LEAN_PATH=. "$lean" SourceChecks.lean; then exit 1; else echo "Original source checks failed as expected"; fi
mkdir -p correction
sed 's/a || b/a \&\& b/' Model.lean > correction/Model.lean
cp SourceChecks.lean correction/
cd correction
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" SourceChecks.lean
