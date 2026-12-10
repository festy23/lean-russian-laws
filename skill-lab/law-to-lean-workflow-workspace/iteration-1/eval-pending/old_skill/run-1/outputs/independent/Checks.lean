import Model
theorem beforeDeadline : counted 6 = true := rfl
theorem atDeadline : counted 7 = true := rfl
theorem afterDeadline : counted 8 = false := rfl
#print axioms seventh
#print axioms beforeDeadline
#print axioms atDeadline
#print axioms afterDeadline
