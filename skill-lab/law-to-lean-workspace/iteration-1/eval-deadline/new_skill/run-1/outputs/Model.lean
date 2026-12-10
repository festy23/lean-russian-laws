/-- Подтверждено попадание в начавшийся срок подачи возражения. -/
def inWindow (elapsed : Option Nat) (extension : Bool) : Bool :=
  match elapsed with
  | none => false
  | some day => if extension then decide (day ≤ 15) else decide (day ≤ 10)

/-- Существует установленная отметка дня и применимо одно из двух оснований. -/
def WithinStartedPeriod (elapsed : Option Nat) (extension : Bool) : Prop :=
  ∃ day, elapsed = some day ∧ (day ≤ 10 ∨ (extension = true ∧ day ≤ 15))

theorem inWindow_iff (elapsed : Option Nat) (extension : Bool) :
    inWindow elapsed extension = true ↔ WithinStartedPeriod elapsed extension := by
  cases elapsed with
  | none => simp [inWindow, WithinStartedPeriod]
  | some day =>
    cases extension <;> simp [inWindow, WithinStartedPeriod] <;> omega

#print axioms inWindow_iff
