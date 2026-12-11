/-! Глава 6. Предикаты must/may относятся к одной процедуре, лицу и дате.
Запреты на роспуск и на инициативы о доверии учитываются в ст. 109 и 117.6. -/
namespace Constitution.Government
inductive Member | chair | deputyChair | federalMinister
inductive PresidentAct | decree | order | instruction
namespace A110
def p1 (governmentExercisesExecutivePower presidentProvidesGeneralDirection : Prop) :=
  governmentExercisesExecutivePower ∧ presidentProvidesGeneralDirection
def p2 {Person : Type} (inGovernment : Person → Prop) (holds : Person → Member → Prop) :=
  ∀ p, inGovernment p ↔ ∃ m, holds p m
def p3 {Body : Type} (federalExecutive headedByPresident governmentMustDirect : Body → Prop) :=
  ∀ b, federalExecutive b → ¬ headedByPresident b → governmentMustDirect b
inductive Post | member (m : Member) | otherFederalExecutiveHead
inductive BankAct | openAccountOrDeposit | holdAccountOrDeposit | keepCash | keepValuables
def p4 (post : Post) (russianCitizen : Bool) (age : Nat)
    (foreignNationality foreignPermanentResidenceDocument : Bool) (appointmentAllowed : Prop)
    (forbiddenInForeignBanksAbroadUnderFederalLaw : Post → BankAct → Prop) :=
  (appointmentAllowed → russianCitizen = true ∧ age ≥ 30 ∧ foreignNationality = false ∧
    foreignPermanentResidenceDocument = false) ∧ ∀ a, forbiddenInForeignBanksAbroadUnderFederalLaw post a
end A110
namespace A111
-- Обычный порядок ч.1 отдельно от особой ветви трёх отказов в ч.4.
def p1 (ordinaryAppointmentByPresident priorDumaApproval : Prop) :=
  ordinaryAppointmentByPresident → priorDumaApproval
inductive Event | electedPresidentTakesOffice | governmentResignation | candidateRejected
  | chairDismissed | chairResigned
def limitDays : Event → Nat
  | .electedPresidentTakesOffice | .governmentResignation => 14
  | _ => 7
def p2 (e : Event) (presidentMustSubmitToDumaWithinDays : Nat → Prop) :=
  presidentMustSubmitToDumaWithinDays (limitDays e)
def p3 (presidentialSubmission : Prop) (dumaMustConsiderWithinDaysOfSubmission : Nat → Prop) :=
  presidentialSubmission → dumaMustConsiderWithinDaysOfSubmission 7
def p4 (threeCandidateRejections presidentMustAppointChair dissolutionAndElectionGroundUnder111 : Prop) :=
  threeCandidateRejections → presidentMustAppointChair ∧ dissolutionAndElectionGroundUnder111
theorem chairAndCabinetDeadlines : limitDays .chairResigned = 7 ∧ limitDays .governmentResignation = 14 := by decide
end A111
namespace A112
def p1 (predecessorDismissedByPresident : Prop) (chairMustProposeStructureToPresidentWithinDays : Nat → Prop) :=
  ¬ predecessorDismissedByPresident → chairMustProposeStructureToPresidentWithinDays 7
inductive Office | deputyChair | ordinaryMinister | minister83d1
def onDumaRoute : Office → Bool | .minister83d1 => false | _ => true
def p2 (office : Office) (chairMustSubmitCandidateToDuma candidateSubmitted : Prop)
    (dumaMustDecideWithinDaysOfSubmission : Nat → Prop) :=
  onDumaRoute office = true →
    chairMustSubmitCandidateToDuma ∧ (candidateSubmitted → dumaMustDecideWithinDaysOfSubmission 7)
theorem decisionDueOnSubmission :
    p2 .deputyChair True False (fun _ => False) ∧
    ¬ p2 .deputyChair True True (fun _ => False) ∧
    p2 .deputyChair True True (fun days => days = 7) := by
  simp [p2, onDumaRoute]
def p3 (office : Office) (approvedByDuma presidentMustAppoint presidentMayRefuse : Prop) :=
  onDumaRoute office = true → approvedByDuma → presidentMustAppoint ∧ ¬ presidentMayRefuse
structure Vacancies where
  eligiblePosts : Nat -- без должностей министров 83.д.1
  vacant : Nat
  valid : vacant ≤ eligiblePosts
def overThird (v : Vacancies) : Bool := 3 * v.vacant > v.eligiblePosts
-- Оба полномочия ограничены этой частью. Общие запреты роспуска устанавливает ст. 109.
def p4 (office : Office) (v : Vacancies) (threeRejectionsUnderPartTwo candidateProposedByChair
    mayAppointThatCandidateUnderPartFour dissolutionGroundUnderPartFour : Prop) :=
  (mayAppointThatCandidateUnderPartFour ↔
    threeRejectionsUnderPartTwo ∧ onDumaRoute office = true ∧ candidateProposedByChair) ∧
  (dissolutionGroundUnderPartFour ↔ threeRejectionsUnderPartTwo ∧ overThird v = true)
def p5 (office : Office) (threeRejections111p4 dumaConstitutionallyDissolved
    candidateProposedByChair presidentMustAppoint : Prop) :=
  onDumaRoute office = true → (threeRejections111p4 ∨ dumaConstitutionallyDissolved) →
    candidateProposedByChair → presidentMustAppoint
theorem exactThirdExcluded : overThird ⟨9,3,by decide⟩ = false ∧ overThird ⟨9,4,by decide⟩ = true := by decide
theorem noAppointmentOfUnproposedCandidate {appointment ground}
    (h : p4 .ordinaryMinister ⟨9,4,by decide⟩ True False appointment ground) : ¬ appointment :=
  fun allowed => (h.1.mp allowed).2.2
theorem specialMinisterOutsidePartFour {appointment ground}
    (h : p4 .minister83d1 ⟨9,4,by decide⟩ True True appointment ground) : ¬ appointment :=
  fun allowed => Bool.noConfusion (h.1.mp allowed).2.1
theorem exactThirdGivesNoGround {office appointment ground}
    (h : p4 office ⟨9,3,by decide⟩ True True appointment ground) : ¬ ground :=
  fun power => Bool.noConfusion (h.2.mp power).2
theorem dissolvedAloneRequiresAppointment : ¬ p5 .deputyChair False True True False := by
  simp [p5, onDumaRoute]
end A112
inductive Basis | constitution | federalLaw | presidential (act : PresidentAct)
namespace A113
def article (chairOrganizesGovernmentInAccordanceWith : Basis → Prop)
    (chairPersonallyResponsibleToPresidentForGovernmentPowers : Prop) :=
  (∀ b, chairOrganizesGovernmentInAccordanceWith b) ∧ chairPersonallyResponsibleToPresidentForGovernmentPowers
end A113
namespace A114
inductive Duty
  | draftFederalBudget | submitBudgetToDuma | ensureBudgetExecution | reportExecutionToDuma
  | reportResultsAnnuallyToDumaIncludingItsQuestions -- а
  | unifiedFinancialPolicy | unifiedCreditPolicy | unifiedMonetaryPolicy -- б
  | culture | science | education | healthcare | socialSecurity | supportStrengthenProtectFamily
  | preserveTraditionalFamilyValues | environmentalProtection -- в: единая социально ориентированная политика
  | stateSupportScienceTechnology | preserveAndDevelopScientificPotential -- в.1
  | disabilityProtectionSystemFullEqualRights | nondiscriminatoryIntegration
  | accessibleEnvironment | improveQualityOfLifeForDisabled -- в.2
  | manageFederalProperty -- г
  | ensureDefence | stateSecurity | implementForeignPolicy -- д
  | ensureLegality | citizensRightsAndFreedoms | protectProperty | publicOrder | combatCrime -- е
  | supportCivilSocietyIncludingNGOs | ensureParticipationInMakingAndImplementingPolicy -- е.1
  | supportVolunteering | fosterEnterpriseAndPrivateInitiative -- е.2, е.3
  | socialPartnershipInLabourAndDirectlyRelatedRelations -- е.4
  | favourableLivingConditions | reduceEnvironmentalImpactOfEconomicAndOtherActivity
  | preserveUniqueNaturalAndBiologicalDiversity | fosterResponsibleTreatmentOfAnimals -- е.5
  | developEnvironmentalEducation | fosterEcologicalCulture -- е.6
inductive OtherSource | constitution | federalLaw | presidentialDecree
def p1 {Power : Type} (owes : Duty → Prop) (assigned : OtherSource → Power → Prop)
    (mustExercise : Power → Prop) := (∀ d, owes d) ∧ ∀ s p, assigned s p → mustExercise p
def p2 (procedureOfGovernmentActivitySetByFKZ : Prop) := procedureOfGovernmentActivitySetByFKZ
theorem volunteerSupport {P : Type} {owes assigned exercise} (h : @p1 P owes assigned exercise) :
    owes .supportVolunteering := h.1 _
end A114
namespace A115
inductive Form | resolution | order
/-- Форма изданного Правительством акта. none означает отсутствие такого издания. -/
structure Acts (Act : Type) where
  issuedForm : Act → Option Form

def p1 {Act : Type} (acts : Acts Act) (governmentIssuesForms : Form → Prop)
    (basedOnAndImplements : Act → Basis → Prop) (governmentEnsuresExecution : Act → Prop) :=
  (∀ f, governmentIssuesForms f) ∧
  ∀ a f, acts.issuedForm a = some f → (∃ b, basedOnAndImplements a b) ∧ governmentEnsuresExecution a
def p2 {Act : Type} (acts : Acts Act) (bindingWithinRF : Act → Prop) :=
  ∀ a f, acts.issuedForm a = some f → bindingWithinRF a
inductive CancellationBasis | constitution | federalLaw | presidentialDecree | presidentialOrder
def p3 {Act : Type} (acts : Acts Act)
    (contradicts : Act → CancellationBasis → Prop) (presidentMayCancel : Act → Prop) :=
  ∀ a f b, acts.issuedForm a = some f → contradicts a b → presidentMayCancel a
def article {Act : Type} (acts : Acts Act) (issues : Form → Prop) (based : Act → Basis → Prop)
    (execution binding : Act → Prop) (conflict : Act → CancellationBasis → Prop) (cancel : Act → Prop) :=
  p1 acts issues based execution ∧ p2 acts binding ∧ p3 acts conflict cancel
theorem issuedActExecutedAndBinding {Act : Type} {acts : Acts Act} {issues based execution binding conflict cancel}
    (h : article acts issues based execution binding conflict cancel) {a f} (issued : acts.issuedForm a = some f) :
    execution a ∧ binding a := ⟨(h.1.2 a f issued).2, h.2.1 a f issued⟩
theorem cancellationSpecificToAct :
    @p3 Bool ⟨fun _ => some .order⟩ (fun a _ => a = true) (fun a => a = true) :=
  fun _ _ _ _ conflict => conflict
end A115
namespace A116
def article (newlyElectedPresident governmentMustLayDownPowersBeforePresident : Prop) :=
  newlyElectedPresident → governmentMustLayDownPowersBeforePresident
end A116
namespace A117
def p1 (governmentMayResign submitted presidentAccepts presidentRejects : Prop) :=
  governmentMayResign ∧ (submitted → (presidentAccepts ∨ presidentRejects) ∧ ¬ (presidentAccepts ∧ presidentRejects))
def p2 (presidentMayDismissGovernment : Prop) := presidentMayDismissGovernment
def majorityOfAllDeputies (yes : Nat) : Bool := yes ≤ 450 && 2 * yes > 450
structure MandatoryChoice where
  dismissGovernment : Prop
  dissolveAndCallNewElection : Prop
def MandatoryChoice.satisfied (choice : MandatoryChoice) :=
  (choice.dismissGovernment ∨ choice.dissolveAndCallNewElection) ∧
  ¬ (choice.dismissGovernment ∧ choice.dissolveAndCallNewElection)
def p3 (dumaMayExpressNoConfidenceWhenEligible resolutionAdopted : Prop) (yes : Nat)
    (afterNoConfidence mayDismiss mayDisagree repeatedValidNoConfidenceWithinThreeMonths : Prop)
    (choice : MandatoryChoice) :=
  dumaMayExpressNoConfidenceWhenEligible ∧ (resolutionAdopted → majorityOfAllDeputies yes = true) ∧
  (afterNoConfidence → mayDismiss ∧ mayDisagree) ∧
  (repeatedValidNoConfidenceWithinThreeMonths → choice.satisfied)
def p4 (chairMayAskWhenEligible asked refusal mayDecideDismissalOrDissolutionAndElectionsWithinSevenDays
    renewedRequestWithinThreeMonthsAndRefusal : Prop)
    (dumaMustConsiderWithinDays : Nat → Prop) (choice : MandatoryChoice) :=
  chairMayAskWhenEligible ∧ (asked → dumaMustConsiderWithinDays 7) ∧
  (refusal → mayDecideDismissalOrDissolutionAndElectionsWithinSevenDays) ∧
  (renewedRequestWithinThreeMonthsAndRefusal → choice.satisfied)
def p4_1 (m : Member) (mayResign submitted accepts rejects : Member → Prop) :=
  mayResign m ∧ (submitted m → (accepts m ∨ rejects m) ∧ ¬ (accepts m ∧ rejects m))
def p5 (governmentResignedOrLaidDownPowers presidentialInstruction continuesUntilNewGovernment
    memberResignedOrDismissedByPresident : Prop)
    (mayInstructSamePersonUntilAppointment mayAssignOtherPersonUntilAppointment : Prop) :=
  ((governmentResignedOrLaidDownPowers ∧ presidentialInstruction) → continuesUntilNewGovernment) ∧
  (memberResignedOrDismissedByPresident →
    mayInstructSamePersonUntilAppointment ∧ mayAssignOtherPersonUntilAppointment)
def p6 (bar109p3 bar109p4 bar109p5 withinYearOfAppointmentUnder111p4
    dumaMayExpressNoConfidence chairMayAskConfidence : Prop) :=
  (bar109p3 ∨ bar109p4 ∨ bar109p5 ∨ withinYearOfAppointmentUnder111p4) →
    ¬ dumaMayExpressNoConfidence ∧ ¬ chairMayAskConfidence
theorem tieInsufficient : majorityOfAllDeputies 225 = false ∧ majorityOfAllDeputies 226 = true := by decide
end A117
end Constitution.Government
