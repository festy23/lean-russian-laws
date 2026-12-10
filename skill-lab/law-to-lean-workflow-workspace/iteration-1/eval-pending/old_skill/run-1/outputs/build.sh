#!/bin/sh
set -ex
cd "$(dirname "$0")/snapshot"
shasum -a 256 Source.txt Model.lean
/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean --version
/private/tmp/lean-4.19.0-darwin_aarch64/bin/lake build
