import Std

/-- Ст. 95 ч. 2–3. Оба последних слагаемых учитывают осуществляемые полномочия. -/
def senateTotal (subjects former appointed : Nat) : Nat :=
  2 * subjects + former + appointed

/-- Выполнено условие одобрения ФКЗ обеими палатами (ст. 108 ч. 2, предложение 1). -/
def fkz (subjects former appointed yesSF yesGD : Nat) : Bool :=
  decide (3 * senateTotal subjects former appointed ≤ 4 * yesSF) &&
  decide (2 * 450 ≤ 3 * yesGD)

/-- Минимум целых голосов в СФ после округления вверх, в ГД — ровно 300. -/
def meetsThresholds (subjects former appointed yesSF yesGD : Nat) : Prop :=
  (3 * (subjects * 2 + former + appointed) + 3) / 4 ≤ yesSF ∧ 300 ≤ yesGD

theorem fkz_correct (subjects former appointed yesSF yesGD : Nat) :
    fkz subjects former appointed yesSF yesGD = true ↔
      meetsThresholds subjects former appointed yesSF yesGD := by
  simp [fkz, senateTotal, meetsThresholds, Nat.mul_comm 2 subjects]
  omega

theorem roundedPass : fkz 89 1 2 136 300 = true := by decide
theorem roundedShort : fkz 89 1 2 135 300 = false := by decide
theorem dumaShort : fkz 89 1 2 136 299 = false := by decide
theorem senateExact : fkz 89 0 2 135 300 = true := by decide
theorem extraAppointment : fkz 89 0 3 135 300 = false := by decide
theorem fullAppointments : fkz 89 0 30 156 300 = true := by decide

#print axioms fkz_correct
