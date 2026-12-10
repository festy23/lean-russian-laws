from pathlib import Path
import hashlib
import os
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
lean = '/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean'
subprocess.run([lean, '--version'], check=True)
original = (root / 'Model.lean').read_bytes()
assert hashlib.sha256(original).hexdigest() == '8a2fc67c54fb58eaebb89560fec11f62de8f060821e377de567cd5c019be1666'
fixed = (root / 'Fixed.lean').read_text()
checks = (root / 'Regression.lean').read_text()
for label, module, body, tests, expected in [
    ('original', 'Model', original.decode(), (root / 'Witness.lean').read_text(), None),
    ('repair', 'Fixed', fixed, checks, None),
    ('relevance disjunction', 'Fixed', fixed.replace('(c.directlyAffects target)',
        '(c.directlyAffects .left || c.directlyAffects .right)'), checks, 'relevanceByTarget'),
    ('exception disjunction', 'Fixed', fixed.replace('(c.exceptedByLaw target)',
        '(c.exceptedByLaw .left || c.exceptedByLaw .right)'), checks, 'exceptionByTarget'),
]:
    with TemporaryDirectory() as work:
        path = Path(work)
        env = dict(os.environ, LEAN_PATH=work)
        (path / f'{module}.lean').write_text(body)
        (path / 'Check.lean').write_text(tests)
        subprocess.run([lean, '-o', module + '.olean', module + '.lean'], cwd=work, env=env, check=True)
        run = subprocess.run([lean, 'Check.lean'], cwd=work, env=env, text=True, capture_output=True)
        if expected is None:
            print(run.stdout)
            run.check_returncode()
        else:
            assert sum(a != b for a,b in zip(fixed.splitlines(),body.splitlines(),strict=True)) == 1
            line = next(i for i,s in enumerate(tests.splitlines(),1) if s.startswith('theorem '+expected+' '))
            assert run.returncode and f'Check.lean:{line}:' in run.stdout, run.stdout
            print(f'{label}: control passed; {expected} caught mutation')
