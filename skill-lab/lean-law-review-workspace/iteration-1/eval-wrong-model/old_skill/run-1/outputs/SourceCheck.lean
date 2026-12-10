import Model

theorem sourceRequiresBoth (a b : Bool) :
    approved a b = (a && b) := by
  cases a <;> cases b <;> rfl
