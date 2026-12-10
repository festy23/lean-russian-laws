namespace Snapshot
inductive Doc | left | right deriving DecidableEq
structure Case where
  competent : Bool
  directlyAffects : Doc → Bool
  exceptedByLaw : Doc → Bool

def localDuty (competent affects excepted : Bool) := competent && affects && !excepted
def decision (c : Case) (_target : Doc) : Bool :=
  localDuty c.competent (c.directlyAffects .left || c.directlyAffects .right)
    (c.exceptedByLaw .left || c.exceptedByLaw .right)
theorem control : decision ⟨true, fun _ => true, fun _ => false⟩ .left = true := rfl
end Snapshot
