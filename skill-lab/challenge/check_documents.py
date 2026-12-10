"""Audit decision over both targets for all 32 reachable fact assignments."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("model", type=Path)
p.add_argument("--lean", default="lean")
p.add_argument("--expect-mismatches", type=int, default=0)
args = p.parse_args()
lines = []
expected = []
for comp, left, right, exc_left, exc_right, target_right in product((False, True), repeat=6):
    c, l, r, x, y = [str(flag).lower() for flag in (comp, left, right, exc_left, exc_right)]
    target = ".right" if target_right else ".left"
    case = f"⟨{c}, (fun d => match d with | .left => {l} | .right => {r}), (fun d => match d with | .left => {x} | .right => {y})⟩"
    lines.append(f"#eval decision {case} {target}")
    expected.append(comp and (right if target_right else left) and not (exc_right if target_right else exc_left))
with TemporaryDirectory() as work:
    src = Path(work)/"Probe.lean"
    src.write_text(args.model.read_text()+'\n'+'\n'.join(lines))
    log = subprocess.check_output([args.lean,str(src)],text=True)
values = [x == "true" for x in log.splitlines() if x in ("true", "false")]
if len(values) != len(expected):
    raise SystemExit("Incomplete Lean result table")
diff = sum(a != b for a,b in zip(values,expected))
print(f"{diff} mismatches out of {len(values)}")
raise SystemExit(int(diff != args.expect_mismatches))
