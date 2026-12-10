import Model

theorem article5_all_days (d : Nat) : counted d = true ↔ d ≤ 7 := by
  simp [counted]

#print axioms seventh
#print axioms article5_all_days
