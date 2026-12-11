"""Сверяет нумерацию с текстом главы и проверяет зависимости всех именованных теорем."""
from pathlib import Path
from model_paths import model_path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = ("Civil", "Social", "Justice", "Checks")


def source_units():
    source = (ROOT / "sources/constitution-ru.txt").read_text()
    chapter = source.split("\nГЛАВА 2.\n", 1)[1].split("\nГЛАВА 3.\n", 1)[0]
    sections = re.split(r"^Статья (\d+)$", chapter, flags=re.M)
    units = []
    for article, body in zip(sections[1::2], sections[2::2]):
        parts = re.findall(r"^(\d+)\. ", body, flags=re.M)
        units.extend((f"A{article}", f"p{part}") for part in parts)
        if not parts:
            units.append((f"A{article}", "article"))
    return units


def check():
    units, theorems = [], []
    for module in MODULES:
        scope = []
        for line in (model_path(f"ChapterTwo/{module}")).read_text().splitlines():
            if match := re.match(r"^namespace ([\w.]+)$", line):
                scope.append(match[1])
            elif re.match(r"^end(?: |$)", line):
                scope.pop()
            elif match := re.match(r"^def (article|p\d+)\b", line):
                units.append((scope[-1], match[1]))
            elif match := re.match(r"^theorem (\w+)\b", line):
                theorems.append(".".join([*scope, match[1]]))
    expected = source_units()
    if sorted(expected) != sorted(units):
        raise ValueError(f"Расхождение с TXT: {set(expected) ^ set(units)} (проверьте также повторы)")
    subprocess.run(["lake", "build", "ChapterTwo"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as work:
        audit = Path(work) / "Audit.lean"
        audit.write_text("import ChapterTwo\n" + "\n".join(f"#print axioms {n}" for n in theorems))
        log = subprocess.check_output(["lake", "env", "lean", str(audit)], cwd=ROOT, text=True)
    print(log, end="")
    if "sorryAx" in log or any(f"'{n}'" not in log for n in theorems):
        raise ValueError("Неполная проверка зависимостей")
    print(f"Положений по TXT и Lean: {len(units)}. Именованных теорем: {len(theorems)}.")


if __name__ == "__main__":
    check()
