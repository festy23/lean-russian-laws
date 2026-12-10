from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import os

root = Path(__file__).resolve().parent
lean = '/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean'
with TemporaryDirectory() as work:
    wd = Path(work)
    env = dict(os.environ, LEAN_PATH=work)

    def run(*args, expected_failure=None):
        p = subprocess.run([lean, *args], cwd=wd, env=env, capture_output=True, text=True)
        log = p.stdout + p.stderr
        if expected_failure:
            if p.returncode == 0 or f'error:' not in log or expected_failure not in log:
                raise RuntimeError(log)
        elif p.returncode:
            raise RuntimeError(log)
        print(log.strip())

    for file in ('Model.lean', 'Fixed.lean', 'Witness.lean', 'Regression.lean'):
        (wd / file).write_bytes((root / file).read_bytes())
    run('-o', 'Model.olean', 'Model.lean')
    run('Witness.lean')
    fixed = (wd / 'Fixed.lean').read_text()
    run('-o', 'Fixed.olean', 'Fixed.lean')
    run('Regression.lean')
    for old, new, name in [
        ('(c.directlyAffects target)', '(c.directlyAffects .left || c.directlyAffects .right)', 'relevanceIsLocal'),
        ('(c.exceptedByLaw target)', '(c.exceptedByLaw .left || c.exceptedByLaw .right)', 'exceptionIsLocal'),
    ]:
        assert fixed.count(old) == 1
        (wd / 'Fixed.lean').write_text(fixed.replace(old, new))
        run('-o', 'Fixed.olean', 'Fixed.lean')
        lines = (wd / 'Regression.lean').read_text().splitlines()
        start = next(i for i, line in enumerate(lines) if line.startswith('theorem ' + name))
        end = next(i for i in range(start, len(lines)) if ':= rfl' in lines[i])
        print('Проверка подмены:', name)
        run('Regression.lean', expected_failure=f'Regression.lean:{end+1}:')
