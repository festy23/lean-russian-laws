"""Build an isolated snapshot and audit the declarations for one assigned review unit."""
import argparse
import hashlib
from pathlib import Path
from model_paths import model_path
import shutil
import subprocess
import tempfile

from check_constitution import ROOT, declarations

# (file stem, namespace). Multiple entries may share one source module.
UNITS = {
    "pre": [("Framing", "Constitution.Preamble")],
    "transition": [("Framing", "Constitution.Transitional")],
    "ch01": [("Constitution", "Constitution.Article15Part3"),
             ("ChapterOne", "Constitution.ChapterOne"), ("ChapterOneChecks", "Constitution.ChapterOne.Checks")],
    "civil": [("ChapterTwo/Civil", "Constitution.ChapterTwo")],
    "social": [("ChapterTwo/Social", "Constitution.ChapterTwo")],
    "justice": [("ChapterTwo/Justice", "Constitution.ChapterTwo")],
    "ch02": [(f"ChapterTwo/{f}", "Constitution.ChapterTwo") for f in ("Civil","Social","Justice","Checks")],
    "ch06": [("Government", "Constitution.Government")],
    "ch08": [("Municipal", "Constitution.Municipal")],
    "ch09": [("Amendments", "Constitution.Amendments")],
}
for module, whole, pieces in [
    ("Federation", "ch03", [("fed",65,70),("powers",71,79)]),
    ("President", "ch04", [("presidency",80,84),("presidentialacts",85,93)]),
    ("Parliament", "ch05", [("chambers",94,103),("legislation",104,109)]),
    ("Judiciary", "ch07", [("courts",118,128),("prosecutors",129,129)]),
]:
    UNITS[whole] = [(module, f"Constitution.{module}")]
    for key, start, end in pieces:
        UNITS[key] = [(module, f"Constitution.{module}.A{a}") for a in range(start, end+1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=UNITS)
    args = parser.parse_args()
    pieces = UNITS[args.unit]
    names, all_theorems = declarations()
    def in_unit(name):
        return any(names[name][0] == model_path(stem).relative_to(ROOT) and
                   (name.startswith(ns + ".") or name.startswith(ns + "_"))
                   for stem, ns in pieces)
    selected = [n for n in all_theorems if in_unit(n)]
    stems = list(dict.fromkeys(stem for stem, _ in pieces))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for file in [*(ROOT / "constituion-rf").rglob("*.lean"),
                     ROOT/"lakefile.toml", ROOT/"lean-toolchain", ROOT/"lake-manifest.json"]:
            dest = work/file.relative_to(ROOT)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, dest)
        mods = [s.replace("/",".") for s in stems]
        subprocess.run(["lake","build",*mods], cwd=work, check=True)
        for stem in stems:
            p = work / model_path(stem).relative_to(ROOT)
            print(p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        if not selected:
            raise ValueError(f"{args.unit}: нет именованных контрольных теорем")
        audit = work/"UnitAudit.lean"
        audit.write_text("\n".join([*(f"import {m}" for m in mods),*(f"#print axioms {n}" for n in selected)])+"\n")
        log = subprocess.check_output(["lake","env","lean",audit.name],cwd=work,text=True)
        if "sorryAx" in log or any(f"'{n}'" not in log for n in selected):
            raise ValueError(log)
        print(log.strip())
        print(f"{args.unit}: {len(selected)} theorem(s)")


if __name__ == "__main__":
    main()
