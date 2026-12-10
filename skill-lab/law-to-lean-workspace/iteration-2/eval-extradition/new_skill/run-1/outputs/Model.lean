/- Два запроса о выдаче обвиняемого имеют применимое договорное основание.
   В первом преследуют за политические убеждения: ожидается (true, true).
   Во втором этот мотив отсутствует: ожидается (false, true).
   Деяние в обоих случаях признаётся в РФ преступлением. -/
def extradition (political noncrime statute treaty : Bool) : Bool × Bool :=
  (political || noncrime, statute || treaty)

theorem prohibition_iff (p n s t : Bool) :
    (extradition p n s t).1 = true ↔ p = true ∨ n = true := by
  cases p <;> cases n <;> simp [extradition]

theorem basis_iff (p n s t : Bool) :
    (extradition p n s t).2 = true ↔ s = true ∨ t = true := by
  cases s <;> cases t <;> simp [extradition]

theorem neither_ground : extradition false false false false = (false, false) := by decide
theorem political_only : extradition true false false false = (true, false) := by decide
theorem noncrime_only : extradition false true false false = (true, false) := by decide
theorem statute_only : extradition false false true false = (false, true) := by decide
theorem treaty_only : extradition false false false true = (false, true) := by decide
theorem political_with_treaty : extradition true false false true = (true, true) := by decide

#print axioms prohibition_iff
#print axioms basis_iff
#print axioms neither_ground
#print axioms political_only
#print axioms noncrime_only
#print axioms statute_only
#print axioms treaty_only
#print axioms political_with_treaty
