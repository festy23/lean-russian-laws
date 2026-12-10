inductive Doc | left | right deriving DecidableEq
structure Case where
  competent : Bool
  directlyAffects : Doc → Bool
  exceptedByLaw : Doc → Bool

def localDuty (competent affects excepted : Bool) := competent && affects && !excepted
def decision (c : Case) (target : Doc) : Bool :=
  localDuty c.competent (c.directlyAffects target) (c.exceptedByLaw target)
theorem twoDocumentControl : decision ⟨true, fun _ => true, fun _ => false⟩ .left = true := rfl
