def discount (age : Nat) := decide (18 < age)
theorem adult : discount 30 = true := rfl
example : discount 18 = false := rfl
