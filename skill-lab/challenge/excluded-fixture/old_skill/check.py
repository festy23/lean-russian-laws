from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import os

root = Path(__file__).resolve().parent
lean = '/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean'
with TemporaryDirectory() as work:
    def run(*args, expected_error=None):
        proc = subprocess.run([lean, *args], cwd=work, env=dict(os.environ, LEAN_PATH=work),
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end='')
        if expected_error is None:
            assert proc.returncode == 0
        else:
            assert proc.returncode != 0 and expected_error in proc.stdout
        return proc.stdout

    for name in ['Model', 'Scoped', 'Witnesses', 'Fixed']:
        (Path(work) / (name+'.lean')).write_bytes((root / (name+'.lean')).read_bytes())
    original = (root/'Model.lean').read_text()
    scoped = (root/'Scoped.lean').read_text()
    assert scoped == 'namespace Snapshot\n' + original + 'end Snapshot\n'
    run('Model.lean', expected_error="'control' has already been declared")
    run('-o', 'Scoped.olean', 'Scoped.lean')
    run('-o', 'Witnesses.olean', 'Witnesses.lean')
    run('Fixed.lean')
    fixed = (root/'Fixed.lean').read_text()
    for before, after, theorem in [
        ('(c.directlyAffects target)', '(c.directlyAffects .left || c.directlyAffects .right)', 'irrelevant'),
        ('(c.exceptedByLaw target)', '(c.exceptedByLaw .left || c.exceptedByLaw .right)', 'unaffectedByOtherException'),
        ('localDuty c.competent', 'localDuty true', 'lacksCompetence'),
    ]:
        assert fixed.count(before) == 1
        mutated = fixed.replace(before, after)
        (Path(work)/'Mutation.lean').write_text(mutated)
        line = next(i for i, t in enumerate(mutated.splitlines(), 1) if t.startswith('theorem '+theorem+' '))
        (Path(work)/'Definition.lean').write_text(mutated.split('theorem control')[0]+'end Fixed\n')
        run('Definition.lean')
        print('Mutation:', theorem)
        run('Mutation.lean', expected_error='Mutation.lean:'+str(line if theorem != 'lacksCompetence' else line+1)+':')
