import Std

/-- Код обязанности Президента по ч. 3 ст. 107 для одного повторно рассмотренного закона.
    requestDay и court относятся к запросу по этому закону. -/
def veto (sameText : Bool) (senators yesSF yesGD : Nat)
    (requestDay : Option Nat) (court : Option Bool) : Nat :=
  if sameText = true ∧ 3 * yesSF ≥ 2 * senators ∧ 3 * yesGD ≥ 2 * 450 then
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

namespace Art107

def Reapproved (text : Bool) (n sf gd : Nat) : Prop :=
  text = true ∧ (2*n+2)/3 ≤ sf ∧ 300 ≤ gd

def Timely (day : Option Nat) : Prop := ∃ d, day = some d ∧ 1 ≤ d ∧ d ≤ 7

/-- Независимое описание пяти взаимоисключающих исходов. -/
def Outcome (text : Bool) (n sf gd : Nat) (day : Option Nat) (court : Option Bool)
    (code : Nat) : Prop :=
  let approved := Reapproved text n sf gd
  (¬ approved ∧ code = 0) ∨ (approved ∧
    ((¬ Timely day ∧ code = 1) ∨ (Timely day ∧
      ((court = none ∧ code = 2) ∨ (court = some true ∧ code = 3) ∨
        (court = some false ∧ code = 4)))))

theorem correct (text : Bool) (n sf gd : Nat) (day : Option Nat)
    (court : Option Bool) (code : Nat) :
    veto text n sf gd day court = code ↔ Outcome text n sf gd day court code := by
  have h : (text = true ∧ 3*sf ≥ 2*n ∧ 3*gd ≥ 2*450) ↔ Reapproved text n sf gd := by
    unfold Reapproved
    apply and_congr_right
    intro _
    omega
  by_cases a : Reapproved text n sf gd
  all_goals
    cases day with
    | none => simp [veto, h, a, Outcome, Timely, eq_comm]
    | some d =>
      by_cases hd : 1 ≤ d ∧ d ≤ 7 <;>
        cases court with
        | none => simp [veto, h, a, Outcome, Timely, hd, eq_comm]
        | some b => cases b <;> simp [veto, h, a, Outcome, Timely, hd, eq_comm]

/-- При поступлении сведений из нескольких дел идентификатор связывает запрос,
    решение по этому запросу и рассматриваемый закон. -/
structure Review where
  law : Nat
  day : Nat
  decision : Option Bool

def forLaw (law : Nat) (text : Bool) (n sf gd : Nat) (r : Review) : Nat :=
  if r.law = law then veto text n sf gd (some r.day) r.decision
  else veto text n sf gd none none

theorem foreignReview (law : Nat) (text : Bool) (n sf gd : Nat) (r : Review)
    (foreign : r.law ≠ law) : forLaw law text n sf gd r = veto text n sf gd none none := by
  simp [forLaw, foreign]

example : veto true 100 67 300 none (some false) = 1 := by decide
example : veto false 100 67 300 (some 7) (some true) = 0 := by decide
example : veto true 100 66 300 (some 7) (some true) = 0 := by decide
example : veto true 100 67 299 (some 7) (some true) = 0 := by decide
example : veto true 100 67 300 (some 7) (some true) = 3 := by decide
example : veto true 99 66 300 (some 1) none = 2 := by decide
example : veto true 99 66 300 (some 1) (some false) = 4 := by decide
example : veto true 99 66 300 (some 0) (some false) = 1 := by decide
example : veto true 99 66 300 (some 8) (some true) = 1 := by decide

end Art107
#print axioms Art107.correct
#print axioms Art107.foreignReview
