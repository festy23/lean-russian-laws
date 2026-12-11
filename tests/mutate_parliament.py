"""Semantic mutation checks of constitutional parliamentary procedures (Lean 4.19)."""
from pathlib import Path
from model_paths import model_path
from lean_mutations import run_mutations

ROOT = Path(__file__).resolve().parents[1]
MUTATIONS = [
    ("outcome = .rejected → afterConciliation", "outcome = .pending → afterConciliation", "rejectedLawRequiresReconsideration"),
    ("deemedApproved mandatoryReview outcome = true ↔ deemedApprovedByCouncil", "deemedApproved mandatoryReview outcome = true → deemedApprovedByCouncil", "budgetCannotBeDeemedApprovedBySilence"),
    ("2 * subjects65 + servingFormerPresidents", "subjects65 + servingFormerPresidents", "totalWithDeclinedFormerSeat"),
    ("!statutorySafetyOfOtherPeople", "!detainedAtCrimeScene", "inspectionExceptionHasOwnBasis"),
    ("measure && !lifted", "measure && true", "arrestAfterLifting"),
    ("dayAfterElection == 30", "dayAfterElection == 31", "day30AndEarlyCall"),
    ("| .constitutionalCourt | .supremeCourt => matterInCourtJurisdiction",
     "| .constitutionalCourt | .supremeCourt => true", "courtsNeedJurisdiction"),
    ("pmSubmission && !excluded", "pmSubmission", "specialMinisterExcluded"),
    ("3 * v.yes ≥ 2 * v.total", "3 * v.yes > 2 * v.total", "exactOverrideBoundary"),
    ("=> !mandatoryReview", "=> true", "noSilentApprovalOfBudget"),
    ("if day ≤ initialDays", "if day < initialDays", "seventhDayRequestStopsClock"),
    ("threeQuarters senators.tally && twoThirds deputies", "threeQuarters senators.tally || twoThirds deputies", "fkzNeedsBothChambers"),
    ("ground == .article117 && withinFirstYearAfterElection", "withinFirstYearAfterElection", "firstYearBarIsGroundSpecific"),
]


if __name__ == "__main__":
    run_mutations(model_path("Parliament"), MUTATIONS)
