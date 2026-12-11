"""Run single-site semantic mutations against named Lean checks in isolated copies."""
from pathlib import Path
import re
import subprocess
import tempfile


def run_mutations(model_file, mutations):
    source = model_file.read_text()
    root = Path(__file__).resolve().parents[1]
    imports = re.findall(r"^import ([\w.]+)$", source, re.M)
    compiler = ["lean"]
    if imports:
        subprocess.run(["lake", "build", *imports], cwd=root, check=True)
        compiler = ["lake", "env", "lean"]
    with tempfile.TemporaryDirectory() as work:
        model = Path(work) / model_file.name
        model.write_text(source)
        subprocess.run([*compiler, str(model)], cwd=root, check=True)
        for old, new, witness in mutations:
            if source.count(old) != 1:
                raise ValueError(f"Место замены для {witness} отсутствует или неоднозначно")
            changed = source.replace(old, new)
            model.write_text(changed)
            run = subprocess.run([*compiler, str(model)], cwd=root, text=True, capture_output=True)
            errors = re.findall(r":(\d+):\d+: error:", run.stdout + run.stderr)
            owners = []
            for line in errors:
                before = "\n".join(changed.splitlines()[:int(line)])
                owners.append(re.findall(r"^(?:def|theorem|inductive|structure|namespace|end)\s+(\w+)", before, re.M)[-1])
            if not run.returncode or witness not in owners or any(
                not re.search(rf"^theorem {name}\b", changed, re.M) for name in owners
            ):
                raise ValueError(f"Неожиданный результат для {witness}: {run.stdout}{run.stderr}")
            print(f"{witness}: подмена обнаружена")
