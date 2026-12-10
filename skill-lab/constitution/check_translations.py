"""Run independent, criterion-specific Lean probes against each submitted public function."""
import itertools
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = sys.argv[1] if len(sys.argv) > 1 else "lean"


def boolean(b):
    return str(b).lower()


def checks(case):
    if case == "travel":
        return [
            [f"(travel {c}).1 = true" for c in ("true", "false")],
            ["(travel true).2 = true"],
            ["(travel false).2 = false"],
        ]
    if case == "extradition":
        groups = [[], [], [], []]
        for political, noncrime, law, treaty in itertools.product((False, True), repeat=4):
            args = " ".join(map(boolean, (political, noncrime, law, treaty)))
            e = f"(extradition {args})"
            if political:
                groups[0].append(e + ".1 = true")
            if noncrime:
                groups[1].append(e + ".1 = true")
            groups[2].append(f"{e}.2 = {boolean(law or treaty)}")
            groups[3].append(f"{e}.1 = {boolean(political or noncrime)}")
        return groups
    return [
        ["fkz 89 0 2 135 300 = true", "fkz 89 1 2 135 300 = false",
         "fkz 89 1 1 135 300 = true"],
        ["fkz 89 0 3 135 300 = false", "fkz 89 0 3 136 300 = true"],
        ["fkz 89 0 2 135 299 = false", "fkz 89 0 2 135 300 = true"],
        ["fkz 89 0 2 180 299 = false", "fkz 89 0 2 134 450 = false"],
    ]


def main():
    failures = 0
    for case in ("travel", "extradition", "fkz"):
        for cfg in ("old_skill", "new_skill"):
            run = ROOT/"law-to-lean-workspace"/"iteration-2"/("eval-"+case)/cfg/"run-1"
            model = (run/"outputs/Model.lean").read_text()
            with tempfile.TemporaryDirectory() as work:
                p = Path(work)/"Probe.lean"
                for index, terms in enumerate(checks(case), 1):
                    p.write_text(model + "\n" + "\n".join(f"example : {t} := by decide" for t in terms))
                    result = subprocess.run([LEAN,str(p)],text=True,capture_output=True)
                    print(case, cfg, index, "PASS" if result.returncode == 0 else "FAIL", len(terms))
                    if result.returncode:
                        print(result.stdout, result.stderr)
                        failures += 1
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
