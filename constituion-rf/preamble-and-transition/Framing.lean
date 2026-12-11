/-! Преамбула и раздел второй. Дни измеряются в одной календарной шкале;
день официального опубликования по результатам голосования передаётся как факт.
Исторические полномочия относятся к указанным лицам и созывам. -/
namespace Constitution.Preamble
inductive Ground
  | commonDestinyOnOurLand | affirmHumanRightsAndFreedoms | civilPeaceAndConcord
  | preserveHistoricalStateUnity | generallyRecognizedPrinciplesOfEqualityAndSelfDeterminationOfPeoples
  | honourAncestorsLoveAndRespectForFatherlandFaithInGoodAndJustice
  | reviveSovereignStatehood | affirmInviolabilityOfDemocraticBasis
  | seekWelfareAndProsperity | responsibilityToPresentAndFutureGenerations | partOfWorldCommunity
def article (multinationalPeopleAdoptRFConstitution : Prop) (declaresGround : Ground → Prop) :=
  multinationalPeopleAdoptRFConstitution ∧ ∀ g, declaresGround g
theorem futureGenerationsIncluded {a g} (h : article a g) : g .responsibilityToPresentAndFutureGenerations := h.2 _
end Constitution.Preamble

namespace Constitution.Transitional
inductive Treaty | federalRepublics | federalTerritoriesRegionsMoscowPetersburg
  | federalAutonomousRegionAndDistricts | otherFederalRegional | betweenRegionalBodies
structure CivilDate where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq
def p1 {Provision : Treaty → Type} (voteDay publicationAfterVoteDay entryDay endOf1978ConstitutionDay : CivilDate)
    (recognizedAdoptionDay : CivilDate)
    (conflict constitutionPrevails : (t : Treaty) → Provision t → Prop) :=
  entryDay = publicationAfterVoteDay ∧ voteDay = ⟨1993,12,12⟩ ∧ recognizedAdoptionDay = voteDay ∧
  endOf1978ConstitutionDay = entryDay ∧ ∀ t p, conflict t p → constitutionPrevails t p
inductive PreExistingAct | law | otherLegalAct
-- Параметр provision относится к отдельному положению прежнего акта.
def p2 {Provision : Type} (previouslyInForceInRF : PreExistingAct → Provision → Prop)
    (compatible applicableUnderTransition : Provision → Prop) :=
  ∀ k p, previouslyInForceInRF k p → (applicableUnderTransition p ↔ compatible p)
def p3 (presidentElectedUnderOldConstitution : Prop) (entryDay originalTermEnd : Nat)
    (exercisesNewConstitutionalPowers : Nat → Prop) :=
  presidentElectedUnderOldConstitution → ∀ d, entryDay ≤ d → d < originalTermEnd →
    exercisesNewConstitutionalPowers d
inductive Succession | governmentRights | governmentDuties | governmentLiability
def p4 (entryDay : Nat) (formerCouncilOfMinistersAcquires : Nat → Succession → Prop)
    (namedGovernmentOfRF : Nat → Prop) :=
  (∀ effect, formerCouncilOfMinistersAcquires entryDay effect) ∧
  ∀ d, entryDay ≤ d → namedGovernmentOfRF d
-- SittingJudge — судьи всех судов РФ, занимавшие должность при вступлении в силу.
def p5 {SittingJudge : Type} (courtsAdministerJusticeWithinConstitutionalPowers : Prop)
    (entryDay : Nat) (electedTermEnd : SittingJudge → Nat)
    (sittingJudgeRetainsPowers : SittingJudge → Nat → Prop) (vacancyFilledUnderConstitution : Prop) :=
  courtsAdministerJusticeWithinConstitutionalPowers ∧
  (∀ j d, entryDay ≤ d → d < electedTermEnd j → sittingJudgeRetainsPowers j d) ∧ vacancyFilledUnderConstitution
inductive CustodyProcedure | arrest | keepingInCustody | detentionOfSuspects
def p6 (federalJuryProcedureInForce criminalProcedureConforms : Prop)
    (oldProcedureForJuryCases : Prop) (oldProcedureForSuspects : CustodyProcedure → Prop) :=
  (¬ federalJuryProcedureInForce → oldProcedureForJuryCases) ∧
  (¬ criminalProcedureConforms → ∀ m, oldProcedureForSuspects m)
inductive Chamber | federationCouncil | stateDuma
def p7 (firstElectedTermInYears : Chamber → Nat) := ∀ chamber, firstElectedTermInYears chamber = 2
def p8 (daysAfterElectionUntilFirstCouncilSitting : Nat) (presidentOpensFirstCouncilSitting : Prop) :=
  daysAfterElectionUntilFirstCouncilSitting = 30 ∧ presidentOpensFirstCouncilSitting
def p9 (mayCombineFirstDumaDeputyAndGovernmentMembership : Prop)
    (firstDumaDeputyInGovernment liabilityForOfficialActOrOmission deputyImmunityApplies : Prop)
    (firstCouncilDeputiesExercisePowersNonPermanently : Prop) :=
  mayCombineFirstDumaDeputyAndGovernmentMembership ∧
  (firstDumaDeputyInGovernment → liabilityForOfficialActOrOmission → ¬ deputyImmunityApplies) ∧
  firstCouncilDeputiesExercisePowersNonPermanently
theorem constitutionPrevailsForConflictingProvision {v pub e old adopted}
    {conflict prevails : (t : Treaty) → Bool → Prop}
    (h : p1 v pub e old adopted conflict prevails) {t p} (hc : conflict t p) :
    prevails t p := h.2.2.2.2 t p hc

-- У одного договора два положения. Приоритет по п. 1 нужен только при коллизии.
theorem treatyConflictIsProvisionSpecific :
    p1 ⟨1993,12,12⟩ ⟨1993,12,25⟩ ⟨1993,12,25⟩ ⟨1993,12,25⟩ ⟨1993,12,12⟩
      (fun _ (p : Bool) => p = true) (fun _ p => p = true) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ hc => hc⟩

theorem governmentNameContinues :
    ¬ p4 1 (fun _ _ => True) (fun d => d = 1) :=
  fun h => (by decide : 2 ≠ 1) (h.2 2 (by decide))

theorem judgeKeepsPowersUntilOwnTermEnds :
    ¬ p5 True 1 (fun j : Bool => if j then 3 else 2)
      (fun _ d => d < 2) True :=
  fun h => (by decide : ¬ 2 < 2) (h.2.1 true 2 (by decide) (by decide))

theorem twoIndependentTransitions : p6 True False False (fun _ => True) :=
  ⟨fun h => h trivial, fun _ _ => trivial⟩
theorem firstCouncilDay : ¬ p8 29 True := fun h => (by decide : 29 ≠ 30) h.1
theorem privateConductOutsideImmunityException : p9 True True False True True :=
  ⟨trivial, fun _ h => h.elim, trivial⟩
end Constitution.Transitional
