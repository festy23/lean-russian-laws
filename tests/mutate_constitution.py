"""Mutation tests for the publication rules in article 15(3)."""
import argparse
from pathlib import Path
from model_paths import model_path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODEL = model_path("Constitution")
MUTATIONS = [
    ("отключить обязанность публикации",
     "def mustPublishOfficially (a : Act) : Bool := a.isLaw",
     "def mustPublishOfficially (a : Act) : Bool := false"),
    ("потребовать оба основания запрета", ") ||\n  (a.isNormative", ") &&\n  (a.isNormative"),
    ("исключить условие затрагивания прав",
     "a.isNormative && a.affectsRightsFreedomsOrDuties", "a.isNormative"),
    ("исключить условие нормативности",
     "a.isNormative && a.affectsRightsFreedomsOrDuties", "a.affectsRightsFreedomsOrDuties"),
    ("считать достаточной любую официальную публикацию",
     "!a.officiallyPublishedForPublic)", "!a.officiallyPublished)"),
    ("считать любое из предписаний конфликтом", "requires a && forbids a", "requires a || forbids a"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="путь к Lean из lean-toolchain")
    lean = parser.parse_args().lean
    source = MODEL.read_text(encoding="utf-8")
    subprocess.run([lean, str(MODEL)], cwd=ROOT, check=True)
    implementation, separator, proofs = source.partition("namespace Regression")
    if not separator:
        raise ValueError("Отсутствует раздел Regression")
    killed = 0
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / MODEL.name
        for label, old, new in MUTATIONS:
            if implementation.count(old) != 1:
                raise ValueError(f"Обновите место мутации: {label}")
            changed = implementation.replace(old, new) + separator + proofs
            path.write_text(changed, encoding="utf-8")
            run = subprocess.run([lean, str(path)], cwd=ROOT, capture_output=True, text=True)
            errors = re.findall(r":(\d+):\d+: error:", run.stdout + run.stderr)
            # Учитываем только ошибки в доказательствах после изменённого определения.
            after = changed[:changed.index(new, source.index(old)) + len(new)].count("\n") + 1
            if run.returncode and errors and all(int(n) > after for n in errors):
                killed += 1
                print(f"Обнаружена: {label} (строка {errors[0]})")
            elif run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            else:
                print(f"Выжила: {label}")
    print(f"Обнаружено {killed} из {len(MUTATIONS)}")
    return int(killed != len(MUTATIONS))


if __name__ == "__main__":
    raise SystemExit(main())
