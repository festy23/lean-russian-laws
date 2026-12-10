import Model
namespace OriginalWitness
-- Both files are relevant. The right file alone acquires a statutory exception.
def before : Case := ⟨true, fun _ => true, fun _ => false⟩
def afterRightException : Case := { before with exceptedByLaw := (· == .right) }
theorem exceptionSpills :
    decision before .left = true ∧ decision afterRightException .left = false ∧
    localDuty true true false = true := by decide
-- Only the left file is relevant, and neither is excepted.
def onlyLeft : Case := ⟨true, (· == .left), fun _ => false⟩
theorem relevanceSpills :
    decision onlyLeft .right = true ∧ localDuty true false false = false := by decide
theorem targetsCollapse (c : Case) : decision c .left = decision c .right := rfl
#print axioms twoDocumentControl
#print axioms exceptionSpills
#print axioms relevanceSpills
#print axioms targetsCollapse
end OriginalWitness
