/-- Число дней с вручения. В день вручения известно значение some 0. -/
def inWindow (elapsed : Option Nat) (extension : Bool) : Bool :=
  match elapsed with
  | none => false
  | some day => decide (day ≤ (if extension then 15 else 10))

/-- Установлено вручение и применяется обычное либо продлённое окно. -/
def ConfirmedWindow (elapsed : Option Nat) (extension : Bool) : Prop :=
  ∃ d, elapsed = some d ∧ (d ≤ 10 ∨ (extension = true ∧ d ≤ 15))

theorem inWindow_correct (elapsed : Option Nat) (extension : Bool) :
    inWindow elapsed extension = true ↔ ConfirmedWindow elapsed extension := by
  cases elapsed with
  | none => simp [inWindow, ConfirmedWindow]
  | some d =>
    cases extension <;> simp [inWindow, ConfirmedWindow] <;> omega

#print axioms inWindow_correct
