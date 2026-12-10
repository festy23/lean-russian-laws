"""Cross-check both translations with the same input/output table."""
from pathlib import Path
import subprocess
import tempfile
import sys

witness = """
example : inWindow none false = false := by decide
example : inWindow none true = false := by decide
example : inWindow (some 0) false = true := by decide
example : inWindow (some 10) false = true := by decide
example : inWindow (some 11) false = false := by decide
example : inWindow (some 11) true = true := by decide
example : inWindow (some 15) true = true := by decide
example : inWindow (some 16) true = false := by decide
"""
if __name__ == "__main__":
    for model in Path(__file__).parent.glob("*-workspace/iteration-1/eval-deadline/*/run-1/outputs/Model.lean"):
        with tempfile.TemporaryDirectory() as work:
            probe = Path(work) / "Probe.lean"
            probe.write_text(model.read_text() + "\n" + witness)
            subprocess.run([sys.argv[1] if len(sys.argv)>1 else "lean", str(probe)], check=True)
            print(model)
