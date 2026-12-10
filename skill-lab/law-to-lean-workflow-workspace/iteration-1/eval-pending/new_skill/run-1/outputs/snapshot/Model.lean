def counted (day : Nat) := decide (day ≤ 7)
theorem seventh : counted 7 = true := rfl
