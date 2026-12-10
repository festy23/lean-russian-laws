#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
cp ../../../../../../constitution/budget/Model.lean "$work/Model.lean"
cp Witness.lean "$work/"
cd "$work"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
"$lean" --version
shasum -a 256 Model.lean
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" Witness.lean
