#!/bin/sh
set -eux
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
"$lean" --version
shasum -a 256 Model.lean corrected/Model.lean
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" Witness.lean
if LEAN_PATH=. "$lean" SourceCheck.lean; then exit 1; else echo "Original source check exited $?"; fi
cmp SourceCheck.lean corrected/SourceCheck.lean
cd corrected
"$lean" -o Model.olean Model.lean
LEAN_PATH=. "$lean" SourceCheck.lean
