import Fixed
namespace Regression
def onlyLeft : Case := ⟨true, (· == .left), fun _ => false⟩
def bothRelevant : Case := ⟨true, fun _ => true, fun _ => false⟩
def exceptRight : Case := { bothRelevant with exceptedByLaw := (· == .right) }
theorem relevanceByTarget : decision onlyLeft .left = true ∧ decision onlyLeft .right = false := by decide
theorem exceptionByTarget : decision exceptRight .left = true ∧ decision exceptRight .right = false := by decide
theorem beforeException : decision bothRelevant .left = true ∧ decision bothRelevant .right = true := by decide
theorem outsideDuty : decision { bothRelevant with competent := false } .right = false := rfl
theorem bySource (c : Case) (d : Doc) : decision c d = true ↔
    c.competent = true ∧ c.directlyAffects d = true ∧ c.exceptedByLaw d = false := by
  simp [decision, localDuty, Bool.and_eq_true, and_assoc]
#print axioms bySource
#print axioms twoDocumentControl
#print axioms relevanceByTarget
#print axioms exceptionByTarget
end Regression
