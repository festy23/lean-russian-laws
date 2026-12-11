"""Проверяет границы глав 6, 8, 9 и переходных положений."""
from pathlib import Path
from model_paths import model_path
from lean_mutations import run_mutations

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = {
    "Government": [
        ("governmentResignation => 14", "governmentResignation => 7", "chairAndCabinetDeadlines"),
        ("candidateSubmitted → dumaMustDecideWithinDaysOfSubmission 7",
         "dumaMustDecideWithinDaysOfSubmission 7", "decisionDueOnSubmission"),
        ("3 * v.vacant > v.eligiblePosts", "3 * v.vacant ≥ v.eligiblePosts", "exactThirdExcluded"),
        ("threeRejections111p4 ∨ dumaConstitutionallyDissolved",
         "threeRejections111p4 ∧ dumaConstitutionallyDissolved", "dissolvedAloneRequiresAppointment"),
        ("2 * yes > 450", "2 * yes ≥ 450", "tieInsufficient"),
    ],
    "Municipal": [
        ("d.financial == .sufficient", "d.financial != .absent", "partialResourcesInsufficient"),
        ("d.material == .sufficient", "d.material != .absent", "partialResourcesInsufficient"),
        ("exercisingTransferredPower → subjectToStateControl", "exercisingTransferredPower → True",
         "exerciseRequiresControl"),
        ("considersAffectedResidentsOpinion ∧ procedureUnderFederalLaw",
         "considersAffectedResidentsOpinion ∨ procedureUnderFederalLaw", "opinionRequired"),
        ("d.material == .sufficient && d.financial == .sufficient",
         "d.material == .sufficient || d.financial == .sufficient", "transferNeedsBothResources"),
    ],
    "Amendments": [
        ("5 * s.yes ≥ s.composition.total", "5 * s.yes > s.composition.total", "senateExactFifth"),
        ("3 * vote.yes ≥ 2 * vote.total", "3 * vote.yes > 2 * vote.total", "assemblyExactTwoThirds"),
        ("5 * sf.yes ≥ 3 * sf.composition.total", "5 * sf.yes > 3 * sf.composition.total",
         "exactSeparateThreshold"),
        ("3 * approvals.yes ≥",
         "3 * approvals.yes >", "exactTwoThirdsSufficientForThreshold"),
        ("¬ submittedToPeople ∧ ¬ adopted", "¬ submittedToPeople ∧ True", "confirmationExcludesAdoption"),
        ("5 * s.yes ≥ 450", "5 * s.yes > 450", "oneFifth"),
        ("2 * v.participants > v.electorate", "2 * v.participants ≥ v.electorate", "turnoutMustExceedHalf"),
        ("2 * v.yes > v.participants", "2 * v.yes ≥ v.participants", "turnoutMustExceedHalf"),
    ],
    "Framing": [
        ("∀ g, declaresGround g", "declaresGround .partOfWorldCommunity", "futureGenerationsIncluded"),
        ("conflict t p → constitutionPrevails t p",
         "(∃ q, conflict t q) → constitutionPrevails t p", "treatyConflictIsProvisionSpecific"),
        ("∀ d, entryDay ≤ d → namedGovernmentOfRF d", "namedGovernmentOfRF entryDay",
         "governmentNameContinues"),
        ("d < electedTermEnd j", "d + 1 < electedTermEnd j", "judgeKeepsPowersUntilOwnTermEnds"),
        ("daysAfterElectionUntilFirstCouncilSitting = 30", "daysAfterElectionUntilFirstCouncilSitting = 29",
         "firstCouncilDay"),
        ("liabilityForOfficialActOrOmission → ¬ deputyImmunityApplies",
         "¬ deputyImmunityApplies", "privateConductOutsideImmunityException"),
    ]
}

if __name__ == "__main__":
    for module, mutations in MUTATIONS.items():
        run_mutations(model_path(module), mutations)
