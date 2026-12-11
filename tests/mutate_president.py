"""Подмены условий модели главы 4, контроль именованных теорем Lean."""
from pathlib import Path
from model_paths import model_path
from lean_mutations import run_mutations

ROOT = Path(__file__).resolve().parents[1]

MUTATIONS = [
    ("charge && Parliament.twoThirds councilDecisionVote.tally", "charge && (0 < councilDecisionVote.yes)", "oneSenatorCannotRemovePresident"),
    ("35 ≤ c.completedYears", "35 < c.completedYears", "ageAndResidenceBoundaries"),
    ("25 ≤ c.yearsOfPermanentResidenceInRF", "25 < c.yearsOfPermanentResidenceInRF", "ageAndResidenceBoundaries"),
    ("c.permanentlyResidentInRFNow = true", "True", "ageAndResidenceBoundaries"),
    ("courtHasDecided = false", "True", "courtDecisionEndsThisGround"),
    ("countedTermsIncludingProposed ≤ 2", "countedTermsIncludingProposed < 2", "twoSubsequentTerms"),
    ("¬ newlyAppointedPMSubmitsStructureProposal", "True", "proposalOmittedAfterDismissal"),
    ("presentsCandidate .federationCouncil .chair", "presentsCandidate .stateDuma .chair",
     "councilGetsAccountsChair"),
    ("aggressionAgainstRF ∨ immediateThreatOfAggression", "aggressionAgainstRF ∧ immediateThreatOfAggression",
     "threatRequiresDumaNotice"),
    ("r.immediatelyInformsCouncil ∧ r.immediatelyInformsDuma", "r.immediatelyInformsCouncil ∧ True",
     "bothChambersMustBeInformed"),
    ("| .removal => false", "| .removal => true", "exclusionLimitedToThisGround"),
    ("2*b.total ≤ 3*b.yes", "2*b.total < 3*b.yes", "twoThirdsBoundary"),
    ("supremeCourtFindsIndiciaOfCrime ∧ constitutionalCourtFindsProperChargeProcedure",
     "supremeCourtFindsIndiciaOfCrime ∨ constitutionalCourtFindsProperChargeProcedure",
     "bothCourtOpinionsRequired"),
]

if __name__ == "__main__":
    run_mutations(model_path("President"), MUTATIONS)
