"""Проверка выбранных смысловых подмен в статьях 17–64 (Lean из lean-toolchain)."""
from pathlib import Path
from model_paths import model_path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Каждая замена сохраняет тип определения и должна сломать указанное доказательство.
MUTATIONS = [
    ("Civil", "c.especiallyGraveCrimeAgainstLife && c.accusedOfferedJuryTrial",
     "c.especiallyGraveCrimeAgainstLife", "juryRightNecessary"),
    ("Civil", "elapsedSeconds ≤ 48 * 60 * 60", "elapsedSeconds < 48 * 60 * 60", "detentionBoundary"),
    ("Civil", "competentFor a r →", "True →", "onlyCompetentActorAndAffectedDocument"),
    ("Civil", "directlyAffectsPersonsRightsAndFreedoms x r →", "True →",
     "onlyCompetentActorAndAffectedDocument"),
    ("Civil", "federalStatutoryCase ∨ courtDecision", "federalStatutoryCase ∧ courtDecision",
     "eitherGroundIsEnoughForThisCondition"),
    ("Civil", "p.adjudicatedIncapable || p.imprisonedUnderCourtSentence",
     "p.adjudicatedIncapable && p.imprisonedUnderCourtSentence", "eitherElectoralExclusion"),
    ("Social", "d.compensationInAdvance && d.compensationEquivalent",
     "d.compensationInAdvance || d.compensationEquivalent", "priorEquivalentCompensationBoundary"),
    ("Social", "18 ≤ ageInCompletedYears", "18 < ageInCompletedYears", "careAtEighteenthBirthday"),
    ("Social", "eventTime c s ≤ t", "eventTime c s < t", "counselAtMomentOfCharge"),
    ("Justice", "provenUnderFederalProcedure && establishedByFinalCourtSentence",
     "provenUnderFederalProcedure || establishedByFinalCourtSentence", "nonfinalSentencePreservesPresumption"),
    ("Justice", "r.extentSpecified && r.durationSpecified", "r.extentSpecified", "timeLimitRequired"),
    ("Justice", "newTaxLaw || worsensTaxpayerPosition", "newTaxLaw && worsensTaxpayerPosition",
     "worseningAloneBarsRetroactivity"),
    ("Justice", "conflictsWithConvictions || conflictsWithReligion", "conflictsWithConvictions",
     "religionAloneGivesGround"),
    ("Justice", "18 ≤ completedYears", "18 < completedYears", "ageBoundary"),
]


def run():
    with tempfile.TemporaryDirectory() as directory:
        for module in dict.fromkeys(m[0] for m in MUTATIONS):
            original = (model_path(f"ChapterTwo/{module}")).read_text()
            path = Path(directory) / f"{module}.lean"
            path.write_text(original)
            subprocess.run(["lean", str(path)], cwd=ROOT, check=True)
            for name, old, new, witness in MUTATIONS:
                if name != module:
                    continue
                if original.count(old) != 1:
                    raise ValueError(f"{module}: требуется обновить место замены для {witness}")
                changed = original.replace(old, new)
                path.write_text(changed)
                proc = subprocess.run(["lean", str(path)], cwd=ROOT, text=True, capture_output=True)
                diagnostics = proc.stdout + proc.stderr
                errors = re.findall(r":(\d+):\d+: error:", diagnostics)
                owners = []
                for number in errors:
                    preceding = changed.splitlines()[:int(number)]
                    declarations = re.findall(
                        r"^(?:def|theorem|inductive|structure|namespace|end)\s+(\w+)",
                        "\n".join(preceding), re.M)
                    owners.append(declarations[-1])
                if not proc.returncode or witness not in owners or any(
                        int(n) <= changed[:changed.index(new, original.index(old))].count("\n")+1
                        for n in errors):
                    raise RuntimeError(f"{module}.{witness}: неожиданный результат\n{diagnostics}")
                print(f"{module}.{witness} обнаруживает подмену")
    print(f"Обнаружено {len(MUTATIONS)} из {len(MUTATIONS)}")


if __name__ == "__main__":
    run()
