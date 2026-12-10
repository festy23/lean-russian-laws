from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

out = Path(__file__).resolve().parent
src = next(p for p in out.parents if p.name == "skill-lab") / "constitution/district/Model.lean"
lean = "/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean"
model = src.read_text()
old = "!(special .appoint || special .dismiss)"
assert model.count(old) == 1
cases = (out / "Cases.lean").read_text()
expected = (out / "Expected.lean").read_text()
observed = (out / "Observed.lean").read_text()
with TemporaryDirectory() as work:
    def run(name, body, failures=()):
        p = Path(work) / (name + ".lean")
        p.write_text(body)
        result = subprocess.run([lean, str(p)], capture_output=True, text=True)
        log = result.stdout + result.stderr
        print(name, result.returncode, log, flush=True)
        lines = body.splitlines()
        for theorem in failures:
            line = next(i for i, s in enumerate(lines, 1) if s.startswith("theorem " + theorem + " "))
            assert f".lean:{line}:" in log
        assert log.count("error:") == len(failures)
        assert result.returncode == int(bool(failures))

    run("Original", model)
    run("Observed", model + cases + observed)
    run("Expected", model + cases + expected, ("dismissalRetained", "appointmentRetained"))
    fixed = model.replace(old, "!(special _a)")
    run("Fixed", fixed + cases + expected)
    mutant = model.replace(old, "!(special .appoint && special .dismiss)")
    run("MutantStock", mutant)
    run("Mutant", mutant + cases + expected, ("appointmentOverridden", "dismissalOverridden"))
