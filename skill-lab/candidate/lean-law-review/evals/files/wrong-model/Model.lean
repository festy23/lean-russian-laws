def approved (a b : Bool) := a || b
theorem both : approved true true = true := rfl
