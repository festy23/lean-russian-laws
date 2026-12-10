theorem originalDropsBoth (a : Act) :
    defaultPower (fun x => decide (x = .appoint)) a = false := by cases a <;> rfl
#print axioms originalDropsBoth
#print axioms unchanged
