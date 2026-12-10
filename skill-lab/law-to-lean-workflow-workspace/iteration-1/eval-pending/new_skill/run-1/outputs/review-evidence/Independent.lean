import Model

theorem firstDayCounts : counted 1 = true := rfl
theorem everyTimelyDayCounts (d : Nat) (h : d ≤ 7) : counted d = true := by
  simp [counted, h]
theorem everyLateDayRejected (d : Nat) (h : 7 < d) : counted d = false := by
  simp [counted, Nat.not_le_of_lt h]

#print axioms firstDayCounts
#print axioms everyTimelyDayCounts
#print axioms everyLateDayRejected
