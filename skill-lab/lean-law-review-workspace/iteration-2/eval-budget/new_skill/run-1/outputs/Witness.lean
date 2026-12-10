import Model

theorem budgetBothOutcomes : rule true true ∧ rule true false := by
  constructor <;> intro h <;> cases h

theorem ordinaryOnlyApproval : rule false true ∧ ¬ rule false false := by
  exact ⟨ordinary, fun h => Bool.noConfusion (h rfl)⟩

#print axioms budgetBothOutcomes
#print axioms ordinaryOnlyApproval
