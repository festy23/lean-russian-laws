import Model

def mixedRelevance : Case := ⟨true, (· == .left), fun _ => false⟩
def mixedException : Case := ⟨true, fun _ => true, (· == .right)⟩
def ordinary : Case := ⟨true, fun _ => true, fun _ => false⟩

theorem targetIgnored (c : Case) (x y : Doc) : decision c x = decision c y := rfl
theorem falsePositive : decision mixedRelevance .right = true := rfl
theorem falseNegative : decision mixedException .left = false := rfl
theorem unrelatedExceptionChangesAnswer :
    decision ordinary .left = true ∧ decision mixedException .left = false := ⟨rfl, rfl⟩
theorem localFormulaCorrect (c a e : Bool) :
    localDuty c a e = true ↔ c = true ∧ a = true ∧ e = false := by
  cases c <;> cases a <;> cases e <;> decide

#print axioms twoDocumentControl
#print axioms targetIgnored
#print axioms falsePositive
#print axioms falseNegative
#print axioms unrelatedExceptionChangesAnswer
#print axioms localFormulaCorrect
