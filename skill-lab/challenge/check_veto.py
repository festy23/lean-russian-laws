"""Compare a submitted veto function with an independently calculated outcome table."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile

SENATES = (178, 179, 180, 181)
DUMA = (299, 300, 450)
DAYS = (None, 1, 6, 7, 8)
COURT = (None, True, False)


def expected(same, total, yes, deputies, day, court):
    minimum = (2 * total + 2) // 3
    if not same or yes < minimum or deputies < 300:
        return 0
    if day is None or day > 7:
        return 1
    if court is None:
        return 2
    return 3 if court else 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    probe = """
#eval do
  for same in [false, true] do
    for total in [178,179,180,181] do
      let minYes := (2 * total + 2) / 3
      for yes in [minYes-1, minYes, minYes+1] do
        for deputies in [299,300,450] do
          for day in ([none, some 1, some 6, some 7, some 8] : List (Option Nat)) do
            for court in ([none, some true, some false] : List (Option Bool)) do
              IO.println s!"oracle-row {veto same total yes deputies day court}"
"""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"Probe.lean"
        path.write_text(args.model.read_text() + "\n" + probe)
        log = subprocess.check_output([args.lean, str(path)], text=True)
    actual = [int(s.split()[1]) for s in log.splitlines() if s.startswith("oracle-row ")]
    inputs = []
    for same, total in itertools.product((False,True), SENATES):
        boundary = (2 * total + 2) // 3
        for rest in itertools.product(range(boundary-1,boundary+2), DUMA, DAYS, COURT):
            inputs.append((same,total,*rest))
    if len(actual) != len(inputs):
        raise SystemExit(f"Expected {len(inputs)} outputs, got {len(actual)}")
    errors = [(case, expected(*case), y) for case,y in zip(inputs,actual) if expected(*case) != y]
    print(f"{len(inputs)-len(errors)}/{len(inputs)} outcomes match")
    if errors:
        raise SystemExit(f"First mismatch (inputs, expected, actual): {errors[0]}")

if __name__ == "__main__":
    main()
