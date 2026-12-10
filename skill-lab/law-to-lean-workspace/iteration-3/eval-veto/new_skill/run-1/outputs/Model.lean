import Std

/-- Последствие повторного рассмотрения для одного федерального закона.
    requestDay и court описывают одно производство именно по этому закону. -/
def veto (sameText : Bool) (senators yesSF yesGD : Nat)
    (requestDay : Option Nat) (court : Option Bool) : Nat :=
  if sameText && decide (2 * senators ≤ 3 * yesSF) && decide (300 ≤ yesGD) then
    match requestDay with
    | some day =>
      if 1 ≤ day ∧ day ≤ 7 then
        match court with
        | none => 2
        | some true => 3
        | some false => 4
      else 1
    | none => 1
  else 0

def Reapproved (s : Bool) (n sf gd : Nat) : Prop :=
  s = true ∧ 3 * sf ≥ 2 * n ∧ 3 * gd ≥ 2 * 450

def Timely (day : Option Nat) : Prop :=
  ∃ d, day = some d ∧ 1 ≤ d ∧ d ≤ 7

/-- Независимое описание пяти допустимых исходов через факты дела. -/
def Consequence (s : Bool) (n sf gd : Nat) (d : Option Nat) (c : Option Bool)
    (code : Nat) : Prop :=
  (code = 0 ∧ ¬ Reapproved s n sf gd) ∨
  (Reapproved s n sf gd ∧
    ((code = 1 ∧ ¬ Timely d) ∨ (Timely d ∧
       ((code = 2 ∧ c = none) ∨ (code = 3 ∧ c = some true) ∨
        (code = 4 ∧ c = some false)))))

theorem veto_spec (s : Bool) (n sf gd : Nat) (d : Option Nat) (c : Option Bool)
    (k : Nat) : veto s n sf gd d c = k ↔ Consequence s n sf gd d c k := by
  have gdThreshold : 3 * gd ≥ 2 * 450 ↔ 300 ≤ gd := by omega
  by_cases a : Reapproved s n sf gd
  · obtain ⟨rfl, hs, hg⟩ := a
    have hg' := gdThreshold.mp hg
    cases d with
    | none => simp [veto, Consequence, Reapproved, Timely, hs, hg, hg', eq_comm]
    | some day =>
      by_cases h : 1 ≤ day ∧ day ≤ 7
      · cases c with
        | none => simp [veto, Consequence, Reapproved, Timely, hs, hg, hg', h, eq_comm]
        | some b => cases b <;> simp [veto, Consequence, Reapproved, Timely, hs, hg, hg', h, eq_comm]
      · simp [veto, Consequence, Reapproved, Timely, hs, hg, hg', h, eq_comm]
  · have no : (s && decide (2*n ≤ 3*sf) && decide (300 ≤ gd)) = false := by
      cases s <;> simp_all [Reapproved, gdThreshold]
    simp [veto, no, Consequence, a, eq_comm]

/-- Номер закона выбирает запрос и результат совместно. -/
structure Proceeding where
  day : Option Nat
  decision : Option Bool

def vetoFor (law : Nat) (cases : Nat → Proceeding) (s : Bool) (n sf gd : Nat) : Nat :=
  veto s n sf gd (cases law).day (cases law).decision

theorem same_law (law : Nat) (a b : Nat → Proceeding) (h : a law = b law)
    (s : Bool) (n sf gd : Nat) : vetoFor law a s n sf gd = vetoFor law b s n sf gd := by
  simp [vetoFor, h]

def decisionOn (law : Nat) (i : Nat) : Proceeding :=
  ⟨some 7, if i = law then some true else none⟩

theorem ownDecision : vetoFor 10 (decisionOn 10) true 100 67 300 = 3 := by decide
theorem otherDecision : vetoFor 10 (decisionOn 11) true 100 67 300 = 2 := by decide
theorem changedText : veto false 100 67 300 (some 7) (some true) = 0 := by decide
theorem sfBelow : veto true 100 66 300 (some 7) (some true) = 0 := by decide
theorem gdBelow : veto true 100 67 299 (some 7) (some true) = 0 := by decide
theorem exactTwoThirds : veto true 99 66 300 none none = 1 := by decide
theorem dayOne : veto true 100 67 300 (some 1) none = 2 := by decide
theorem daySeven : veto true 100 67 300 (some 7) none = 2 := by decide
theorem dayZero : veto true 100 67 300 (some 0) (some true) = 1 := by decide
theorem dayEight : veto true 100 67 300 (some 8) (some false) = 1 := by decide
theorem noRequest : veto true 100 67 300 none (some false) = 1 := by decide
theorem returnToDuma : veto true 100 67 300 (some 7) (some false) = 4 := by decide

#print axioms veto_spec
#print axioms same_law
#print axioms ownDecision
#print axioms otherDecision
