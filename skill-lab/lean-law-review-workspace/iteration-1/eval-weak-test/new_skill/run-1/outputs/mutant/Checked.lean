def discount (age : Nat) := decide (18 < age)
theorem adult : discount 30 = true := rfl
#eval discount 18
theorem beforeThreshold : discount 17 = false := rfl
theorem atThreshold : discount 18 = true := rfl
theorem afterThreshold : discount 19 = true := rfl
#print axioms adult
#print axioms beforeThreshold
#print axioms atThreshold
#print axioms afterThreshold
