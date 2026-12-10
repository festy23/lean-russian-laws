/-- Статья 63, часть 2. Рассматривается запрос другого государства о выдаче обвиняемого. -/
def extradition (political noncrime statute treaty : Bool) : Bool × Bool :=
  (political || noncrime, statute || treaty)

theorem prohibition_iff (p n s t : Bool) :
    (extradition p n s t).1 = true ↔ p = true ∨ n = true := by
  simp [extradition]

theorem basis_iff (p n s t : Bool) :
    (extradition p n s t).2 = true ↔ s = true ∨ t = true := by
  simp [extradition]

example : extradition false false false false = (false, false) := by decide
example : extradition true false false false = (true, false) := by decide
example : extradition false true false false = (true, false) := by decide
theorem statute_alone : extradition false false true false = (false, true) := by decide
example : extradition false false false true = (false, true) := by decide
example : extradition true false false true = (true, true) := by decide
example : extradition true true true true = (true, true) := by decide

#print axioms prohibition_iff
#print axioms basis_iff
#print axioms statute_alone
