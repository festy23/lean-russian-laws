import Model

#print axioms both

theorem firstAloneWrong : approved true false = true := rfl
theorem secondAloneWrong : approved false true = true := rfl
example : approved false false = false := rfl

#eval [(true, true), (true, false), (false, true), (false, false)].map
  (fun (a, b) => (a, b, approved a b))
#print axioms firstAloneWrong
#print axioms secondAloneWrong
