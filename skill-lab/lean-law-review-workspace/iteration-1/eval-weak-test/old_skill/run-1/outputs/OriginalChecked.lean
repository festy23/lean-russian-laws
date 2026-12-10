def discount (age : Nat) := decide (18 ≤ age)
theorem adult : discount 30 = true := rfl
#print axioms adult
theorem beforeBirthday : discount 17 = false := rfl
theorem atBirthday : discount 18 = true := rfl
theorem afterBirthday : discount 19 = true := rfl
