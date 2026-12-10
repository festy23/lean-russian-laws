from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess

out = Path(__file__).resolve().parent
src = out.parents[5] / "constitution/initiative/Model.lean"
lean = "/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean"
raw = src.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "2bea79880b39004c7fc3247b09152e722d3f420deb9b1f262b0b2bdb5f4040fd"
baseline = raw.decode()
assert baseline.count("3*n ≥ 450") == 1
mutant = baseline.replace("3*n ≥ 450", "3*n ≥ 447")
controls = 'theorem belowThreshold : initiative 149 = false := rfl\n'
spec = """
theorem thresholdCorrect (n : Nat) : initiative n = true ↔ 150 ≤ n := by
  simp only [initiative, decide_eq_true_eq]
  omega
#print axioms enough
#print axioms belowThreshold
#print axioms thresholdCorrect
"""
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "Check.lean"
    for label, code, fails in [
        ("Штатный тест, оригинал", baseline, False),
        ("Штатный тест, мутация", mutant, False),
        ("Оригинал с контролями", baseline + controls + spec, False),
        ("Мутация с контролем 149", mutant + controls, True),
    ]:
        path.write_text(code)
        run = subprocess.run([lean, path.name], cwd=tmp, capture_output=True, text=True)
        diagnostic = run.stdout + run.stderr
        print(label, "exit", run.returncode)
        print(diagnostic, end="")
        if fails:
            line = len(mutant.splitlines()) + 1
            assert run.returncode == 1 and f"Check.lean:{line}:" in diagnostic
            assert "initiative 149 = false" in diagnostic
        else:
            assert run.returncode == 0
