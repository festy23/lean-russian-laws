"""Semantic mutation checks for chapters 3 and 7. Run with the pinned lean on PATH."""
from pathlib import Path
from model_paths import model_path
import json
import re
import subprocess
import tempfile

from lean_mutations import run_mutations

ROOT = Path(__file__).resolve().parents[1]
# Each tuple gives one unique expression in a definition, its type-correct
# replacement and the independently stated theorem expected to detect it.
MUTATIONS = {
    "Federation": [
        ("procedureSetByFKZ change ∧ followedThatProcedure change", "procedureSetByFKZ change ∧ True", "admissionRequiresCompliance"),
        ("changePermitted → consentFirst ∧ consentSecond", "changePermitted → consentFirst ∨ consentSecond", "bothSubjectsMustConsent"),
        ("a.borderWithAdjacentState && a.operation != .other", "a.operation != .other", "boundaryException"),
        ("subjectConsents ∧ conformsToFKZ", "True ∧ conformsToFKZ", "subjectConsentRequired"),
        ("| .ownRegionalProgram => false", "| .ownRegionalProgram => true", "federalAndRegionalProgramsDiffer"),
        ("nationalWorkingAgeSubsistence ≤ statutoryMinimum", "nationalWorkingAgeSubsistence < statutoryMinimum", "minimumBoundary"),
        ("30 ≤ c.completedYears", "30 < c.completedYears", "federalThreshold"),
        ("&& candidate.permanentlyResidentRF", "&& true", "subjectHeadPermanentResidence"),
        ("¬ limitsHumanOrCivilRights ∧", "True ∧", "limitingRightsBarsThisGround"),
    ],
    "Judiciary": [
        ("| .lawAdoptedUnder107part2 | .lawAdoptedUnder107part3 | .lawAdoptedUnder108part2 => !alreadySigned",
         "| .lawAdoptedUnder107part2 | .lawAdoptedUnder107part3 | .lawAdoptedUnder108part2 => true",
         "adoptedLawBeforeSignature"),
        ("¬ lawProvidesOtherwise p a →", "¬ lawProvidesOtherwise p .appoint →", "partialDistrictException"),
        ("¬ lawProvidesOtherwise p a →", "¬ lawProvidesOtherwise p .dismiss →", "partialDistrictException"),
        ("25 ≤ c.completedAge", "25 < c.completedAge", "thresholdPair"),
        ("5 ≤ c.legalProfessionYears", "5 < c.legalProfessionYears", "thresholdPair"),
        ("s.total ≤ 5 * s.signatories", "s.total < 5 * s.signatories", "oneFifthBoundary"),
        ("s.total == 450 && oneFifth s", "oneFifth s", "fiveSeatsAreNotTheDuma"),
        ("| .rfInternationalTreaty inForce => !inForce", "| .rfInternationalTreaty _ => true", "externalTreatyOnlyBeforeEntry"),
        ("appliedInThisCase && exhaustedAllOtherDomesticJudicialRemedies", "appliedInThisCase", "concreteReviewRoutes"),
        ("| .judicialOrArbitral _ duty conflict => duty && conflict", "| .judicialOrArbitral _ duty conflict => duty || conflict", "awardRequiresBoth"),
    ],
}


def check_federal_subject_names():
    text = (ROOT / "sources/constitution-ru.txt").read_text()
    article = text.split("\nСтатья 65\n", 1)[1]
    part = article.split("субъекты Российской Федерации:", 1)[1].split("\n2. ", 1)[0]
    part = re.sub(r"<\d+>", "", part)
    normalized = " ".join(part.split()).replace(" ,", ",").replace(" ;", ";")
    groups = normalized.removesuffix(".").split("; ")
    kinds = ("republic", "krai", "oblast", "federalCity", "autonomousOblast", "autonomousOkrug")
    examples = []
    for kind, group in zip(kinds, groups, strict=True):
        names = group.removesuffix(" - города федерального значения").split(", ")
        literal = json.dumps(names, ensure_ascii=False)
        examples.append(f"example : Constitution.Federation.A65.listed .{kind} = {literal} := by decide")
    source = (model_path("Federation")).read_text()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "CheckRoster.lean"
        path.write_text(source + "\n" + "\n".join(examples))
        subprocess.run(["lean", str(path)], cwd=ROOT, check=True)
    print("All subject names and groups agree with 65.1")


if __name__ == "__main__":
    check_federal_subject_names()
    for module, changes in MUTATIONS.items():
        run_mutations(model_path(module), changes)
    print(f"Detected {sum(map(len, MUTATIONS.values()))} semantic mutations")
