import WholeConstitution

/-! Независимые контрольные дела повторного ревью. -/

-- reviews/rerun/pre.md
namespace Constitution.Preamble
theorem allGroundsActualAdoption : article True (fun _ => True) :=
  ⟨trivial, fun _ => trivial⟩
theorem declarationNeedsPeoplesAdoption : ¬ article False (fun _ => True) :=
  fun h => h.1
end Constitution.Preamble

-- reviews/rerun/transition.md
namespace Constitution.Transitional
theorem transitionCouncilThreeYearsRejected :
    ¬ p7 (fun c => match c with | .stateDuma => 2 | .federationCouncil => 3) :=
  fun h => (by decide : (3 : Nat) ≠ 2) (h .federationCouncil)
theorem transitionDumaThreeYearsRejected :
    ¬ p7 (fun c => match c with | .stateDuma => 3 | .federationCouncil => 2) :=
  fun h => (by decide : (3 : Nat) ≠ 2) (h .stateDuma)
end Constitution.Transitional

-- reviews/rerun/ch01.md
open Constitution.ChapterOne
theorem ch01LandUseDoesNotDischargeProtection :
    ¬ A09.p1 (Territory := Unit) (fun r _ => r = .«земля»)
      (fun _ _ => True) (fun _ _ => False) :=
  fun h => (h .«земля» () rfl).2

-- reviews/rerun/civil.md
open Constitution.ChapterTwo
theorem civilReturnForCitizenOnly :
    A27.p2 (fun p : Bool => p = true) (fun _ => True) (fun p => p = true) :=
  ⟨fun _ => trivial, fun _ hc => hc⟩


-- reviews/rerun/social.md
open Constitution.ChapterTwo
theorem treatyAloneLeavesPetitionOpen :
    @A46.p3 Unit (fun _ => True) (fun _ => False) (fun _ => False) :=
  fun _ _ missing => missing.elim
theorem bothGroundsRequirePetition :
    ¬ @A46.p3 Unit (fun _ => True) (fun _ => True) (fun _ => False) :=
  fun h => h () trivial trivial

-- reviews/rerun/justice.md
open Constitution.ChapterTwo
theorem noncriminalOmissionWithTreaty :
  (A63.p2 false true .extraditionOfAccused false true).extraditionForbidden = true ∧
  (A63.p2 false true .extraditionOfAccused false true).requestedProcessHasLegalBasis = true ∧
  (A63.p2 false false .extraditionOfAccused false true).extraditionForbidden = false := by decide

-- reviews/rerun/fed.md
namespace ReviewCases.fed
open Constitution.Federation
def bothVenuesOnly (_ : Unit) : A68.Venue → Prop
  | .stateInstitution => False
  | _ => True
theorem stateInstitutionAlsoRequired :
    ¬ A68.p2 True (fun (_ : Unit) => True) bothVenuesOnly :=
  fun h => h.2 () trivial .stateInstitution
theorem formationBreach : ¬ A65.p2 .formation (fun _ => True) (fun _ => False) :=
  fun h => h.2
def missingMoral : A67_1.ChildGoal → Prop
  | .moral => False
  | _ => True
theorem missingMoralConditionsRejected :
    ¬ A67_1.p4 True True missingMoral (fun (_ : Unit) => False) (fun _ => False) :=
  fun h => h.2.1 .moral
end ReviewCases.fed

-- reviews/rerun/powers.md
namespace ReviewCases.powers
open Constitution.Federation
theorem serviceRestrictionForNature :
    ¬ A74.barredInCase .services True True True (fun a => a = .nature) :=
  fun h => h.2 ⟨trivial, Or.inr rfl, trivial, .nature, rfl⟩
theorem financialRestrictionForNature :
    A74.barredInCase .financialResources True True True (fun a => a = .nature) :=
  ⟨trivial, fun h => A74.financialResourcesOutsideException _ _ h.2⟩
end ReviewCases.powers

-- reviews/rerun/presidency.md
namespace ReviewCases.presidency
open Constitution.President
namespace PresidencyRerun
theorem otherGroundAlone (propose : Unit → Prop)
    (h : A83.e3 (fun _ c r => c = .appeal ∧ r = .deputyChair)
      (fun _ => False) (fun _ => True) propose) : propose () :=
  h () .appeal .deputyChair ⟨rfl, rfl⟩ (Or.inr trivial)
theorem groundsReachable : A83.e3 (fun (_ : Unit) c r => c = .appeal ∧ r = .deputyChair)
    (fun _ => False) (fun _ => True) (fun _ => True) := fun _ _ _ _ _ => trivial
theorem noCurrentResidence :
    ¬ A81.candidateConditions (S := Unit) ⟨true,35,false,25,false,fun _ => False,
      fun _ => False, fun _ => False,false⟩ := fun h => Bool.noConfusion h.2.2.1
end PresidencyRerun
end ReviewCases.presidency

-- reviews/rerun/ch02.md
namespace ReviewCases.ch02
open Constitution.ChapterTwo

theorem emergencyTelephoneNeedsCourt :
    A56.p1 ⟨true,true,true,true,true,true⟩ = true ∧ A56.p3 23 2 = false ∧
    ¬ A23.p2 (fun (_ : Unit) _ => True) (fun _ m => m = .telephone)
      (fun _ _ => False) :=
  ⟨rfl, rfl, fun h => h.2 () .telephone rfl⟩
end ReviewCases.ch02

-- reviews/rerun/ch03.md
namespace ReviewCases.ch03
open Constitution.Federation
theorem jointExecutiveBoundary :
    (A73.article False True False ∧ ¬ A77.p2 False True False) ∧
    (¬ A73.article False False False ∧ A77.p2 False False False) := by
  simp [A73.article, A77.p2]
end ReviewCases.ch03

-- reviews/rerun/presidentialacts.md
namespace ReviewCases.presidentialacts
open Constitution.President
theorem initiativeBelowThird :
    A93.p2 .dumaCharge ⟨450,149,by decide,by decide⟩ ⟨450,450,by decide,by decide⟩
      ⟨⟨0,2,by decide⟩,0,by decide⟩ true = false := by decide
end ReviewCases.presidentialacts

-- reviews/rerun/chambers.md
namespace ReviewCases.chambers
open Constitution.Parliament
theorem terminationNeedsFKZProcedure :
    A102.p1 ⟨true,true,false,true⟩ (.terminateJudge .appeal .judge) = true ∧
    A102.p1 ⟨true,false,false,true⟩ (.terminateJudge .appeal .judge) = false := by decide
open Constitution.President
def result (v : Constitution.Parliament.CouncilVote) :=
  A93.p2 .councilDecision ⟨450,150,by decide,by decide⟩ ⟨450,300,by decide,by decide⟩ v true
theorem independentCouncilQuota :
  result ⟨⟨0,0,by decide⟩,1,by decide⟩ = false ∧
  result ⟨⟨0,0,by decide⟩,118,by decide⟩ = false ∧
  result ⟨⟨0,0,by decide⟩,119,by decide⟩ = true := by decide
end ReviewCases.chambers

-- reviews/rerun/legislation.md
namespace ReviewCases.legislation
open Constitution.Parliament
theorem onlyOrdinaryBillCanPassBySilence :
  ¬ A105.p4 (A106.article true [.federalBudget]) .notConsideredIn14Days True False False False ∧
  A105.p4 (A106.article true [.other]) .notConsideredIn14Days True False False False := by
  constructor
  · intro h
    exact Bool.noConfusion (h.1.mpr trivial)
  · simp [A105.p4, A105.deemedApproved, A106.article, A106.requiresConsideration]
open Constitution.Parliament
theorem fkzNeedsThreeHundredDeputies :
  A108.adopted ⟨⟨0,2,by decide⟩,135,by decide⟩ ⟨299,450,by decide,by decide⟩ = false ∧
  A108.adopted ⟨⟨0,2,by decide⟩,135,by decide⟩ ⟨300,450,by decide,by decide⟩ = true := by decide
end ReviewCases.legislation

-- reviews/rerun/ch04.md
namespace ReviewCases.ch04
open Constitution.President
def thresholdCase (s : Constitution.Parliament.CouncilVote) :=
  A93.p2 .councilDecision ⟨450,150,by decide,by decide⟩ ⟨450,300,by decide,by decide⟩ s true
theorem formerSenatorChangesThreshold :
    thresholdCase ⟨⟨0,0,by decide⟩,119,by decide⟩ = true ∧
    thresholdCase ⟨⟨1,0,by decide⟩,119,by decide⟩ = false := by decide
end ReviewCases.ch04

-- reviews/rerun/courts.md
namespace ReviewCases.courts
open Constitution.Judiciary.A125
theorem regionalOrdinaryLawNeedsCoveredField :
    p2 .president (.regional .law .joint) = true ∧
    p2 .president (.regional .law .outsideBoth) = false := by decide
end ReviewCases.courts

-- reviews/rerun/ch06.md
namespace ReviewCases.ch06
open Constitution.Government
theorem appointmentYearBlocksBothInitiatives :
    A117.p6 False False False True False False ∧
    ¬ A117.p6 False False False True True False ∧
    ¬ A117.p6 False False False True False True := by
  simp [A117.p6]
end ReviewCases.ch06

-- reviews/rerun/ch05.md
namespace ReviewCases.ch05
open Constitution.Parliament
theorem seatChangesFKZThreshold :
    A102.p3 ⟨⟨0,3,by decide⟩,135,by decide⟩ none = true ∧
    A108.adopted ⟨⟨0,2,by decide⟩,135,by decide⟩ ⟨300,450,by decide,by decide⟩ = true ∧
    A108.adopted ⟨⟨0,3,by decide⟩,135,by decide⟩ ⟨300,450,by decide,by decide⟩ = false := by decide
end ReviewCases.ch05

-- reviews/rerun/prosecutors.md
namespace ReviewCases.prosecutors
open Constitution.Judiciary.A129
theorem equivalentMilitaryConsultation :
    ¬ p4 (fun post => ⟨match post with | .equivalentMilitary => False | _ => True, True⟩) := by
  intro h
  exact (h .equivalentMilitary).1
end ReviewCases.prosecutors

-- reviews/rerun/ch08.md
namespace ReviewCases.ch08
open Constitution.Municipal
theorem ch08JudicialProtectionIndependent :
    ¬ A133.article False False False True :=
  fun h => h.1
theorem ch08NoExpense :
    A133.article True False False True :=
  ⟨trivial, id, trivial⟩
end ReviewCases.ch08

-- reviews/rerun/ch09.md
namespace ReviewCases.ch09
open Constitution.Amendments
theorem surplusCannotTriggerConvening :
    A135.p2 .nine ⟨⟨0,2,by decide⟩,107,by decide⟩ ⟨271,by decide⟩ False :=
  fun _ => by decide
end ReviewCases.ch09

-- reviews/rerun/ch07.md
namespace ReviewCases.ch07
open Constitution.Judiciary
theorem foreignPermitBlocksBothOffices :
    let s : Citizenship := ⟨true, false, true, false⟩
    let j : A119.Candidate := ⟨s, 25, true, 5, true⟩
    (¬ A119.article j True (fun _ => True) True) ∧
    (¬ A129.p2 s True (fun _ => True)) := by
  constructor <;> intro h <;> exact Bool.noConfusion (h.1 trivial)
end ReviewCases.ch07
