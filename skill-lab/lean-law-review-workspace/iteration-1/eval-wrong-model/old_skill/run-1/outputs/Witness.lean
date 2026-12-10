import Model

#print axioms both

theorem firstAloneApproved : approved true false = true := rfl
theorem secondAloneApproved : approved false true = true := rfl
example : approved false false = false := rfl
example : approved true true = true := both
#print axioms firstAloneApproved
#print axioms secondAloneApproved
