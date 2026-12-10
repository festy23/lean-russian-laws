#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$lean" Original.lean
cat Original.lean Observed.lean > "$tmp/Observed.lean"
"$lean" "$tmp/Observed.lean"
cat Original.lean Checks.lean > "$tmp/OriginalChecks.lean"
if "$lean" "$tmp/OriginalChecks.lean" > "$tmp/errors" 2>&1; then exit 1; fi
cat "$tmp/errors"
test "$(grep -c 'error:' "$tmp/errors")" -eq 2
grep -F 'defaultPower appointOnly Act.dismiss = true' "$tmp/errors" >/dev/null
grep -F 'defaultPower dismissOnly Act.appoint = true' "$tmp/errors" >/dev/null
sed 's/!(special .appoint || special .dismiss)/!(special _a)/' Original.lean > "$tmp/Fixed.lean"
cat "$tmp/Fixed.lean" Checks.lean > "$tmp/FixedChecks.lean"
printf '%s\n' '#print axioms untouchedDismissal' '#print axioms untouchedAppointment' >> "$tmp/FixedChecks.lean"
"$lean" "$tmp/FixedChecks.lean"
