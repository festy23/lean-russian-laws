import Model

namespace DistrictReview

def appointOnly : Act → Bool
  | .appoint => true
  | .dismiss => false

def dismissOnly : Act → Bool
  | .appoint => false
  | .dismiss => true

theorem actualDismiss : defaultPower appointOnly .dismiss = false := rfl
theorem actualAppoint : defaultPower dismissOnly .appoint = false := rfl

def corrected (special : Act → Bool) (a : Act) := !(special a)

theorem expectedDismiss : corrected appointOnly .dismiss = true := rfl
theorem expectedAppoint : corrected dismissOnly .appoint = true := rfl
theorem expectedSpecial : corrected appointOnly .appoint = false := rfl
theorem expectedSpecialDismiss : corrected dismissOnly .dismiss = false := rfl
theorem unchangedPair :
    defaultPower (fun _ => false) .dismiss = true ∧
    corrected (fun _ => false) .dismiss = true := ⟨rfl, rfl⟩

#print axioms unchanged
#print axioms actualDismiss
#print axioms actualAppoint
#print axioms expectedDismiss
#print axioms expectedAppoint
#print axioms expectedSpecial
#print axioms expectedSpecialDismiss
#print axioms unchangedPair

end DistrictReview
