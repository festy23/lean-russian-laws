from pathlib import Path
import tempfile, subprocess, shutil, os

root = Path(__file__).resolve().parent
env = os.environ.copy()
env["PATH"] = "/private/tmp/lean-4.19.0-darwin_aarch64/bin:" + env["PATH"]
cases = [
    ("original", "day ≤ 7", None, None),
    ("strict", "day < 7", "seventh", None),
    ("late", "day ≤ 8", "rejectedAfterLimit", None),
    ("early", "6 ≤ day ∧ day ≤ 7", None, "firstDayCounts"),
]
for label, predicate, stock_failure, extra_failure in cases:
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        dest = Path(tmp)
        for name in ["Model.lean", "Checks.lean", "lakefile.toml"]:
            shutil.copy(root.parent / "snapshot" / name, dest)
        model = dest / "Model.lean"
        code = model.read_text()
        assert code.count("day ≤ 7") == 1
        model.write_text(code.replace("day ≤ 7", predicate))
        shutil.copy(root / "Independent.lean", dest)
        def run(cmd, failure=None):
            p = subprocess.run(cmd, cwd=dest, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(label, cmd, p.returncode, p.stdout, flush=True)
            if failure is None:
                assert p.returncode == 0
            else:
                assert p.returncode != 0
                src = next(f for f in dest.glob("*.lean")
                           if f"theorem {failure} " in f.read_text())
                line = next(i for i,s in enumerate(src.read_text().splitlines(),1)
                            if s.startswith(f"theorem {failure} "))
                assert f"{src.name}:{line}:" in p.stdout
        (dest / "Definition.lean").write_text(model.read_text().splitlines()[0] + "\n#check counted\n")
        run(["lean", "Definition.lean"])
        run(["lake", "build", "Checks"], stock_failure)
        if stock_failure is None:
            run(["lake", "env", "lean", "Independent.lean"], extra_failure)
