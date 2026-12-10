from pathlib import Path
import hashlib
import subprocess
import tempfile

root = Path(__file__).resolve().parent
lean = "/private/tmp/lean-4.19.0-darwin_aarch64/bin/lean"
model = root / "Model.lean"
source = root.parents[5] / "inputs/documents/Source.txt"


def run(*args):
    print("$", lean, *args)
    result = subprocess.run([lean, *args], cwd=root, text=True, capture_output=True)
    print(result.stdout + result.stderr, end="")
    print("Код завершения", result.returncode)
    return result


for path in (source, model):
    print("SHA-256", path.name, hashlib.sha256(path.read_bytes()).hexdigest())
run("--version").check_returncode()
run("Model.lean").check_returncode()

original = model.read_text()
expression = "f.holds a d && f.concerns d p && !f.classified d"
assert original.count(expression) == 1
with tempfile.TemporaryDirectory(dir=root) as temp:
    mutant = Path(temp) / "Mutation.lean"
    mutant.write_text(original.replace(expression, "f.holds a d && f.concerns d p"))
    result = run(str(mutant.relative_to(root)))
    line = next(i for i, s in enumerate(original.splitlines(), 1)
                if s.startswith("theorem archiveAnnex "))
    assert result.returncode != 0 and f"Mutation.lean:{line}:" in result.stdout + result.stderr
    print("Удаление исключения обнаружил пример Article2.archiveAnnex.")
