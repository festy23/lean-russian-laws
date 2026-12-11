"""Verify the edition, textual inventory, hyperlinks, imports and proof dependencies."""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from model_paths import model_path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TXT = ROOT / "sources/constitution-ru.txt"
PDF = TXT.with_suffix(".pdf")
REGISTRY = ROOT / "CONSTITUTION-COVERAGE.md"
MODULES = ["ChapterOne", "ChapterTwo", "Federation", "President", "Parliament",
           "Government", "Judiciary", "Municipal", "Amendments"]
FILES = ["Constitution", "ChapterOne", "ChapterOneChecks", "ChapterTwo/Civil",
         "ChapterTwo/Social", "ChapterTwo/Justice", "ChapterTwo/Checks",
         *MODULES[2:], "Framing", "ParliamentCrossChecks", "WholeConstitution",
         "CollisionRights", "CollisionInstitutions", "CollisionFraming"]
LATIN = dict(zip("абвгдежзиклм", "a b v g d e zh z i k l m".split()))


def check_edition():
    for path, digest in [(TXT, "dc9b29dd2a45628998351ad748eeeebff7a4400d84547714ddbfa47b4bbfbadf"),
                         (PDF, "ea46f972e8c26093bf7eda50e5a9742e3a52c78beaa2e33855ae0a0a30543c05")]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Другая редакция {path}")
    extracted = subprocess.check_output(["pdftotext", "-layout", str(PDF), "-"], text=True)
    words = []
    pages = [page for page in extracted.split("\f") if page.strip()]
    for n, page in enumerate(pages, 1):
        lines = [line.strip() for line in page.splitlines() if line.strip()]
        if lines[0] != '"Конституция Российской Федерации"' or lines[-1] != f"Страница {n} из {len(pages)}":
            raise ValueError(f"Неизвестный колонтитул, страница {n}")
        words.extend(" ".join(lines[3:-1]).split())
    if words != TXT.read_text().split():
        raise ValueError("TXT отличается от текстового слоя PDF")


@dataclass(frozen=True)
class Unit:
    chapter: int
    article: str
    part: str
    point: str
    line: int
    text: str


def inventory():
    rows = []
    chapter, article, part = 0, "", ""
    note = False
    for n, text in enumerate(TXT.read_text().splitlines(), 1):
        if text.startswith("ГЛАВА "):
            chapter = int(text.split()[1].rstrip("."))
            article, part, note = "", "", False
        elif text.startswith("Статья "):
            article = text.split()[1]
            part, note = "", False
            rows.append(Unit(chapter, article, "", "", n, text))
        elif text == "РАЗДЕЛ ВТОРОЙ":
            chapter, article, part, note = 10, "", "", False
        elif text.startswith("-----") or text == "Примечание.":
            note = True
        elif (m := re.match(r"^(\d+(?:\.\d+)?)\. (.*)", text)) and (article or chapter == 10):
            part, note = m[1], False
            rows.append(Unit(chapter, article, part, "", n, m[2]))
        elif not note and (m := re.match(r"^([а-яё](?:\.\d+)?)\) (.*)", text)):
            rows.append(Unit(chapter, article, part, m[1], n, m[2]))
        elif not chapter and text.startswith("Мы,"):
            rows.append(Unit(0, "", "", "", n, text))
    return rows


def declarations():
    names, theorems = {}, []
    for stem in FILES:
        path = model_path(stem).relative_to(ROOT)
        scopes = []
        for n, line in enumerate((ROOT / path).read_text().splitlines(), 1):
            if m := re.fullmatch(r"namespace ([\w.]+)", line):
                scopes.append(m[1])
            elif re.fullmatch(r"end(?: [\w.]+)?", line):
                scopes.pop()
            elif m := re.match(r"^(def|abbrev|theorem) (\w+(?:\.\w+)*|«[^»]+»)", line):
                full = ".".join([*scopes, m[2]])
                names[full] = (path, n)
                if m[1] == "theorem":
                    theorems.append(full)
    return names, theorems


def targets(row, has_parts, has_points):
    if row.chapter == 0:
        return ["Constitution.Preamble.article"]
    if row.chapter == 10:
        return ["Constitution.Transitional.p" + row.part]
    a = row.article.replace(".", "_")
    if row.chapter == 1:
        a = a.zfill(2)
    scope = f"Constitution.{MODULES[row.chapter-1]}.A{a}."
    if row.article == "15" and row.part == "3":
        return [scope + n for n in ("p3Duty", "p3Bar")]
    if row.point and row.article in ("71", "72"):
        return [scope + "«point_" + row.point.replace(".", "_") + "»"]
    if row.article in ("83", "84", "86", "89") and row.point:
        return [scope + LATIN[row.point[0]] + row.point[1:].replace(".", "")]
    if row.article == "125" and row.point:
        return [scope + "p" + row.part.replace(".", "_") + LATIN[row.point]]
    if row.part:
        return [scope + "p" + row.part.replace(".", "_")]
    if not row.point and (row.article in has_parts or row.article in has_points):
        return []
    return [scope + "article"]


def render(rows, names):
    has_parts = {r.article for r in rows if r.part}
    has_points = {r.article for r in rows if r.point}
    text = ["# Реестр Конституции РФ", "",
            "Редакция официальной публикации от 6 октября 2022 г. Каждая ссылка слева ведёт к полному тексту положения. "
            "Буквенные пункты, представленные конструкторами одного типа, ссылаются на применяющее его правило. "
            "Общий вердикт, хеши и ограничения указаны в [отчёте](CONSTITUTION-FULL-REVIEW.md).", ""]
    seen = set()
    previous_chapter = None
    # These articles have both a contextual encoding and an isolated textual reading.
    alternatives = {
        ("32", "2"): ("первое предписание без исключения из ч. 3", "Constitution.CollisionRights.Voting.partTwoInIsolation"),
        ("76", "5"): ("второе предложение без оговорки ч. 6", "Constitution.CollisionRights.Priority.partFiveSentenceTwo"),
        ("98", "1"): ("препятствие с учётом решения по ч. 2", "Constitution.Parliament.A98.immunityBar"),
        ("105", "4"): ("основания одобрения в первом предложении до судебного толкования", "Constitution.CollisionInstitutions.approvalGround105"),
        ("135", "2"): ("раздельный и совокупный подсчёт", "Constitution.Amendments.A135.reachesThreeFifths"),
    }
    for r in rows:
        key = (r.chapter, r.article, r.part, r.point)
        if key in seen:
            raise ValueError(f"Повтор номера {key}")
        seen.add(key)
        if r.chapter != previous_chapter:
            title = {0:"Преамбула", 10:"Раздел второй"}.get(r.chapter, f"Глава {r.chapter}")
            text += ["", f"## {title}", "", "| Источник | Lean |", "| --- | --- |"]
        previous_chapter = r.chapter
        label = "Преамбула" if not r.chapter else ("Ст. " + r.article if r.article else "Раздел II")
        if r.part:
            label += (", ч. " if r.article else ", п. ") + r.part
        if r.point:
            label += ", п. " + r.point
        links = []
        for name in targets(r, has_parts, has_points):
            if name not in names:
                raise ValueError(f"{label} → отсутствует {name}")
            path, n = names[name]
            links.append(f"[{name.removeprefix('Constitution.')}]({path}#L{n})")
        if alternative := alternatives.get((r.article, r.part)):
            label_alt, name = alternative
            path, n = names[name]
            links.append(f"[{label_alt}]({path}#L{n})")
        status = " · ".join(links) or "См. части и пункты ниже"
        if r.article == "127":
            status += " (исключена)"
        text.append(f"| [{label}](sources/constitution-ru.txt#L{r.line}) | {status} |")
    return "\n".join(text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-registry", action="store_true")
    args = parser.parse_args()
    check_edition()
    rows = inventory()
    names, theorems = declarations()
    contents = render(rows, names)
    if args.write_registry:
        REGISTRY.write_text(contents)
    elif REGISTRY.read_text() != contents:
        raise ValueError("Реестр устарел: проверьте изменения и выполните --write-registry")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "constituion-rf/checks/ReviewRegressions.lean"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as work:
        audit = Path(work) / "Audit.lean"
        audit.write_text("import WholeConstitution\nimport CollisionRights\nimport CollisionInstitutions\nimport CollisionFraming\n" + "\n".join(f"#print axioms {n}" for n in theorems))
        log = subprocess.check_output(["lake", "env", "lean", str(audit)], cwd=ROOT, text=True)
    if "sorryAx" in log or any(f"'{n}'" not in log for n in theorems):
        raise ValueError(log)
    for line in log.splitlines():
        if " depends on axioms: " in line:
            print(line)
    print("Теоремы:", len(theorems), "Зависимости:", Counter(line.split(" depends on axioms: ")[-1]
          for line in log.splitlines() if " depends on axioms: " in line))
    print("Строки по разделам:", sorted(Counter(r.chapter for r in rows).items()))
    print("Заголовки статей:",sum(bool(r.article) and not r.part and not r.point for r in rows),
          "Части:",sum(bool(r.article and r.part and not r.point) for r in rows),
          "Буквенные пункты:",sum(bool(r.point) for r in rows))


if __name__ == "__main__":
    main()
