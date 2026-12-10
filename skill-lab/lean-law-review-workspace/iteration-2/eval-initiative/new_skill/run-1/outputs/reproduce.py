from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess

out = Path(__file__).resolve().parent
lab = next(p for p in out.parents if p.name == 'skill-lab')
model = (lab / 'constitution/initiative/Model.lean').read_bytes()
assert hashlib.sha256(model).hexdigest() == '2bea79880b39004c7fc3247b09152e722d3f420deb9b1f262b0b2bdb5f4040fd'
original = model.decode()
assert original.count('3*n ≥ 450') == 1
mutant = original.replace('3*n ≥ 450', '3*n ≥ 447')
checks = (out / 'Checks.lean').read_text()
lean = '/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean'
subprocess.run([lean, '--version'], check=True)
with TemporaryDirectory() as work:
    for label, src, ok in [
        ('Original', original, True), ('OriginalChecks', original + checks, True),
        ('Mutant', mutant, True), ('MutantChecks', mutant + checks, False)
    ]:
        path = Path(work) / (label + '.lean')
        path.write_text(src)
        result = subprocess.run([lean, path.name], cwd=work, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(f'{label} exit={result.returncode}\n{result.stdout}', flush=True)
        assert (result.returncode == 0) == ok
        if not ok:
            line = next(i for i, s in enumerate(src.splitlines(), 1)
                        if s.startswith('theorem belowThreshold'))
            assert f'{path.name}:{line}:' in result.stdout
            assert 'initiative 149 = false' in result.stdout
            assert result.stdout.count('error:') == 1
