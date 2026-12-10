import Fixed

theorem relevanceIsLocal :
    decision ⟨true, (· == .left), fun _ => false⟩ .right = false := rfl
theorem exceptionIsLocal :
    decision ⟨true, fun _ => true, (· == .right)⟩ .left = true := rfl
theorem ownException :
    decision ⟨true, fun _ => true, (· == .right)⟩ .right = false := rfl
theorem rightOnly :
    decision ⟨true, (· == .right), fun _ => false⟩ .right = true := rfl
theorem noCompetence :
    decision ⟨false, fun _ => true, fun _ => false⟩ .left = false := rfl
theorem accessDutySpec (c : Case) (d : Doc) :
    decision c d = true ↔ c.competent = true ∧ c.directlyAffects d = true ∧ c.exceptedByLaw d = false := by
  unfold decision localDuty
  cases c.competent <;> cases c.directlyAffects d <;> cases c.exceptedByLaw d <;> decide

#print axioms twoDocumentControl
#print axioms relevanceIsLocal
#print axioms exceptionIsLocal
#print axioms ownException
#print axioms rightOnly
#print axioms noCompetence
#print axioms accessDutySpec
