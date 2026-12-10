import Std

/-- Ст. 95 ч. 2–3. Последние два слагаемых учитывают осуществляющих полномочия. -/
def senators (subjects former appointed : Nat) : Nat :=
  2 * subjects + former + appointed

/-- Первое предложение ст. 108 ч. 2, при корректных исходных данных. -/
def fkz (subjects former appointed yesSF yesGD : Nat) : Bool :=
  decide (3 * senators subjects former appointed ≤ 4 * yesSF ∧ 300 ≤ yesGD)

/-- Округление минимального числа голосов вверх в обеих палатах. -/
def votingSpec (subjects former appointed yesSF yesGD : Nat) : Prop :=
  (3 * (subjects * 2 + former + appointed) + 3) / 4 ≤ yesSF ∧
  (2 * 450 + 2) / 3 ≤ yesGD

theorem fkz_correct (subjects former appointed yesSF yesGD : Nat) :
    fkz subjects former appointed yesSF yesGD = true ↔
      votingSpec subjects former appointed yesSF yesGD := by
  simp only [fkz, decide_eq_true_eq, senators, votingSpec]
  omega

-- Обе точные границы для 180 сенаторов и 450 депутатов.
example : fkz 89 1 1 135 300 = true := by decide
example : fkz 89 1 1 134 300 = false := by decide
example : fkz 89 1 1 135 299 = false := by decide

-- При 181 сенаторе 135 голосов недостаточно; требуется 136.
example : fkz 89 2 1 135 300 = false := by decide
example : fkz 89 1 2 135 300 = false := by decide
example : fkz 89 1 2 136 300 = true := by decide

#print axioms fkz_correct
