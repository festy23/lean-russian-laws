#!/bin/sh
set -eu
cd "$(dirname "$0")"
PATH=/private/tmp/lean-4.19.0-darwin_aarch64/bin:$PATH
export PATH
copy=$(mktemp -d ./clean-build.XXXXXX)
trap 'rm -rf "$copy"' EXIT
cp snapshot/Model.lean snapshot/Checks.lean snapshot/lakefile.toml "$copy/"
(cd "$copy" && lake build)
