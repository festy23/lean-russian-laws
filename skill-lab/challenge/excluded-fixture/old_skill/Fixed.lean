import Witnesses

open Snapshot
namespace Fixed
def decision (c : Case) (target : Doc) : Bool :=
  localDuty c.competent (c.directlyAffects target) (c.exceptedByLaw target)

theorem control : decision ⟨true, fun _ => true, fun _ => false⟩ .left = true := rfl
theorem irrelevant : decision oneRelevant .right = false := rfl
theorem relevant : decision oneRelevant .left = true := rfl
theorem unaffectedByOtherException : decision oneExempt .right = true := rfl
theorem exception : decision oneExempt .left = false := rfl
theorem lacksCompetence :
    decision ⟨false, fun _ => true, fun _ => false⟩ .right = false := rfl

theorem exactlyWhen (c : Case) (target : Doc) :
    decision c target = true ↔
      c.competent = true ∧ c.directlyAffects target = true ∧ c.exceptedByLaw target = false := by
  unfold decision localDuty
  cases c.competent <;> cases c.directlyAffects target <;> cases c.exceptedByLaw target <;> decide

#print axioms exactlyWhen
#print axioms unaffectedByOtherException
#print axioms irrelevant
end Fixed
