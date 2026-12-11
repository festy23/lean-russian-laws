import Parliament

/- Глава 4. Все полномочия ниже относятся к Президенту РФ, если прямо не назван
иной орган. Аргументы Prop задают содержание нормативных полномочий и обязанностей.
Оценочные обстоятельства, назначение календарных сроков и отраслевые процедуры
проверяются по внешним источникам. Имена в A83 соответствуют русским буквам
латинской транслитерацией (zh = ж, z = з, i = и, k = к, l = л, m = м). -/
namespace Constitution.President

namespace A80
def p1 (headOfState : Prop) := headOfState
inductive Guarantee | constitution | humanAndCitizenRightsAndFreedoms
inductive Protection | sovereignty | independence | territorialIntegrity
def p2 (guarantees : Guarantee → Prop) (constitutionalProtectionMeasures : Protection → Prop)
    (maintainsCivilPeaceAndConcord ensuresCoordinatedFunctioningAndInteractionOfUnifiedPublicAuthorities : Prop) :=
  (∀ g, guarantees g) ∧ (∀ p, constitutionalProtectionMeasures p) ∧
  maintainsCivilPeaceAndConcord ∧ ensuresCoordinatedFunctioningAndInteractionOfUnifiedPublicAuthorities
inductive Policy | domestic | foreign
def p3 (setsMainDirectionsUnderConstitutionAndFederalLaws : Policy → Prop) :=
  ∀ p, setsMainDirectionsUnderConstitutionAndFederalLaws p
inductive Sphere | domestic | international
def p4 (representsRFAsHeadOfState : Sphere → Prop) := ∀ s, representsRFAsHeadOfState s
theorem foreignPolicyIncluded {direction} (h : p3 direction) : direction .foreign := h _
end A80

namespace A81
def p1 (termYears : Nat) (electedByRFCitizens universal equal direct secretBallot : Prop) :=
  termYears = 6 ∧ electedByRFCitizens ∧ universal ∧ equal ∧ direct ∧ secretBallot
structure Candidate (State : Type) where
  rfCitizen : Bool
  completedYears : Nat
  permanentlyResidentInRFNow : Bool
  yearsOfPermanentResidenceInRF : Nat
  currentlyForeignCitizen : Bool
  formerCitizenship : State → Prop
  stateOrItsPartAdmittedUnderFKZ : State → Prop
  livedPermanentlyOnItsAdmittedTerritory : State → Prop
  hasOrHadForeignResidencePermitOrOtherPermanentResidenceDocument : Bool
-- Учитываем по отдельности каждое прежнее гражданство. Исключение прочитано
-- как касающееся именно прежнего гражданства принятого государства/его части.
def candidateConditions {S : Type} (c : Candidate S) : Prop :=
  c.rfCitizen = true ∧ 35 ≤ c.completedYears ∧ c.permanentlyResidentInRFNow = true ∧
  25 ≤ c.yearsOfPermanentResidenceInRF ∧
  c.currentlyForeignCitizen = false ∧ (∀ s, c.formerCitizenship s →
    c.stateOrItsPartAdmittedUnderFKZ s ∧ c.livedPermanentlyOnItsAdmittedTerritory s) ∧
  c.hasOrHadForeignResidencePermitOrOtherPermanentResidenceDocument = false
inductive Banking | openAccountOrDeposit | holdAccountOrDeposit | storeCash | storeValuables
def p2 {S : Type} (c : Candidate S) (eligible : Prop)
    (incumbentForbiddenInForeignBankOutsideRFUnderFederalLaw : Banking → Prop) :=
  (eligible → candidateConditions c) ∧ ∀ b, incumbentForbiddenInForeignBankOutsideRFUnderFederalLaw b

-- Количество сроков для одного лица, включая срок, на который претендует лицо.
def p3 (countedTermsIncludingProposed : Nat) : Bool := countedTermsIncludingProposed ≤ 2
structure TermHistory where
  termsHeldOrHoldingAtAmendment : Nat
  termsBeginningAfterAmendmentIncludingProposed : Nat
-- Для лиц из 3.1 прежние сроки исключены из подсчёта; два последующих
-- срока возможны по данному ограничению, остальные требования проверяются отдельно.
def p3_1 (h : TermHistory) : Bool := p3 h.termsBeginningAfterAmendmentIncludingProposed
def p4 (procedureOfPresidentialElectionDeterminedByFederalLaw : Prop) :=
  procedureOfPresidentialElectionDeterminedByFederalLaw
theorem twoSubsequentTerms : p3_1 ⟨4,2⟩ = true ∧ p3_1 ⟨4,3⟩ = false := by decide
theorem admittedStateDoesNotExcuseResidencePermit :
    ¬ candidateConditions (S := Unit) ⟨true,35,true,25,false,fun _ => True,
        fun _ => True,fun _ => True,true⟩ :=
  fun h => Bool.noConfusion h.2.2.2.2.2.2
private def residenceCase (age years : Nat) (resident : Bool) : Candidate Unit :=
  ⟨true, age, resident, years, false, fun _ => False, fun _ => False, fun _ => False, false⟩
theorem ageAndResidenceBoundaries :
    candidateConditions (residenceCase 35 25 true) ∧
    ¬ candidateConditions (residenceCase 34 25 true) ∧
    ¬ candidateConditions (residenceCase 35 24 true) ∧
    ¬ candidateConditions (residenceCase 35 25 false) := by
  simp [candidateConditions, residenceCase]
end A81

namespace A82
def oathText : String :=
  "Клянусь при осуществлении полномочий Президента Российской Федерации уважать и охранять права и свободы человека и гражданина, соблюдать и защищать Конституцию Российской Федерации, защищать суверенитет и независимость, безопасность и целостность государства, верно служить народу"
def p1 (mustSwearToPeopleUponTakingOffice : String → Prop) := mustSwearToPeopleUponTakingOffice oathText
inductive Witnesses | senators | dumaDeputies | constitutionalCourtJudges
def p2 (solemnCeremony : Prop) (inPresenceOf : Witnesses → Prop) :=
  solemnCeremony ∧ ∀ w, inPresenceOf w
theorem judgesPresent {solemn present} (h : p2 solemn present) : present .constitutionalCourtJudges := h.2 _
end A82

namespace A83
-- Пункты перечисляют компетенцию. Обычный порядок назначения в а) и д)
-- не исчерпывает исключительные случаи статей 111 и 112.
inductive Appointment | appoint | dismiss
inductive GovernmentPost | pm | deputyPM | federalMinister | headOfPresidentiallyDirectedFederalExecutiveBody
inductive Portfolio | defence | stateSecurity | internalAffairs | justice | foreignAffairs
  | emergenciesAndNaturalDisasterAftermath | publicSecurity
inductive HighCourt | constitutional | supreme
inductive JudicialRank | chair | deputyChair | judge
inductive RemovalCourt | constitutional | supreme | cassation | appeal
inductive Prosecutor | general | deputyGeneral | regional | equivalentMilitary | equivalentSpecialized
inductive Chamber | federationCouncil | stateDuma
inductive AccountsOffice | chair | deputyChair | halfOfAllAuditors
inductive CoordinatingGoal | coordinatedFunctionAndInteraction | mainDomesticAndForeignPolicy
  | priorityDirectionsOfSocialEconomicDevelopment
inductive SecurityGoal | nationalInterests | safetyOfPersonSocietyAndState | civilPeaceAndConcord
  | sovereignty | independence | stateIntegrity | preventionOfInternalAndExternalThreats
inductive DiplomaticPost | foreignState | internationalOrganization

def a (predPresented dumaApproved presidentAppoints presidentHasDismissalPower : Prop) :=
  (predPresented → dumaApproved → presidentAppoints) ∧ presidentHasDismissalPower
def b (generallyDirectsGovernment mayChairGovernmentMeetings : Prop) :=
  generallyDirectsGovernment ∧ mayChairGovernmentMeetings
def b1 (pmProposed approvesStructure mayAmendStructure identifiesPresidentiallyDirectedBodies
    identifiesGovernmentDirectedBodies predecessorWasDismissedByPresident
    newlyAppointedPMSubmitsStructureProposal : Prop) :=
  (pmProposed → approvesStructure) ∧ mayAmendStructure ∧ identifiesPresidentiallyDirectedBodies ∧
  identifiesGovernmentDirectedBodies ∧
  (predecessorWasDismissedByPresident → ¬ newlyAppointedPMSubmitsStructureProposal)
def v (decidesOnGovernmentResignation : Prop) := decidesOnGovernmentResignation
def v1 (acceptsResignation : GovernmentPost → Prop) := ∀ p, acceptsResignation p
def g (submitsCBGovernorToDuma raisesDismissalBeforeDuma : Prop) := submitsCBGovernorToDuma ∧ raisesDismissalBeforeDuma
inductive OrdinaryPost | deputyPM | federalMinisterOutsideD1
def d (dumaApproved presidentAppoints presidentHasDismissalPower : OrdinaryPost → Prop) :=
  ∀ post, (dumaApproved post → presidentAppoints post) ∧ presidentHasDismissalPower post
-- Д.1 охватывает руководителей соответствующих ведомств, в том числе министров.
def d1 (hasAppointmentPowerAfterCouncilConsultation presidentialDismissalPower : Portfolio → Prop) :=
  ∀ p, hasAppointmentPowerAfterCouncilConsultation p ∧ presidentialDismissalPower p
def e (submitsCandidateToFederationCouncil : HighCourt → JudicialRank → Prop)
    (appointsToOtherFederalCourt : JudicialRank → Prop) :=
  (∀ c r, submitsCandidateToFederationCouncil c r) ∧ ∀ r, appointsToOtherFederalCourt r
def e1 {Other : Type} (appointmentPowerAfterCouncilConsultation dismissalPower : Prosecutor → Prop)
    (procedureSetByFederalLaw : Other → Prop) (appointOrDismissOther : Other → Appointment → Prop) :=
  (∀ p, appointmentPowerAfterCouncilConsultation p ∧ dismissalPower p) ∧
  ∀ p, procedureSetByFederalLaw p → ∀ a, appointOrDismissOther p a
def e2 (representsRFInCouncil : Appointment → Prop) := ∀ a, representsRFInCouncil a
def e3 {Judge : Type} (office : Judge → RemovalCourt → JudicialRank → Prop)
    (dishonourableAct otherFKZGroundShowingInability canProposeTerminationToCouncilUnderFKZ : Judge → Prop) :=
  ∀ j c r, office j c r → (dishonourableAct j ∨ otherFKZGroundShowingInability j) →
    canProposeTerminationToCouncilUnderFKZ j
def e4 (presentsCandidate : Chamber → AccountsOffice → Prop) :=
  presentsCandidate .federationCouncil .chair ∧ presentsCandidate .federationCouncil .halfOfAllAuditors ∧
  presentsCandidate .stateDuma .deputyChair ∧ presentsCandidate .stateDuma .halfOfAllAuditors
def e5 (formsStateCouncilFor : CoordinatingGoal → Prop) (statusByFederalLaw : Prop) :=
  (∀ g, formsStateCouncilFor g) ∧ statusByFederalLaw
def zh (formsSecurityCouncilToAssistPresident : SecurityGoal → Prop) (chairs statusByFederalLaw : Prop) :=
  (∀ g, formsSecurityCouncilToAssistPresident g) ∧ chairs ∧ statusByFederalLaw
def z (approvesMilitaryDoctrine : Prop) := approvesMilitaryDoctrine
def i (formsPresidentialAdministrationToSupportExerciseOfPowers : Prop) :=
  formsPresidentialAdministrationToSupportExerciseOfPowers
def k (powerOverPresidentialEnvoys : Appointment → Prop) := ∀ a, powerOverPresidentialEnvoys a
def l (powerOverSupremeCommandOfArmedForces : Appointment → Prop) := ∀ a, powerOverSupremeCommandOfArmedForces a
inductive DiplomaticAction | appoint | recall
def m (hasPowerAfterConsultingRelevantCommitteesOrCommissionsOfChambers :
    DiplomaticPost → DiplomaticAction → Prop) :=
  ∀ p a, hasPowerAfterConsultingRelevantCommitteesOrCommissionsOfChambers p a

theorem proposalOmittedAfterDismissal {proposed approve amend p g submission}
    (h : b1 proposed approve amend p g True submission) : ¬ submission := h.2.2.2.2 trivial
theorem dismissalPowerForJustice {afterConsult dismiss} (h : d1 afterConsult dismiss) :
    dismiss .justice := (h .justice).2
theorem councilGetsAccountsChair {submit} (h : e4 submit) : submit .federationCouncil .chair := h.1
end A83

namespace A84
def a (callsDumaElectionsUnderConstitutionAndFederalLaw : Prop) := callsDumaElectionsUnderConstitutionAndFederalLaw
def b (mayDissolveDumaInConstitutionalCasesByConstitutionalProcedure : Prop) :=
  mayDissolveDumaInConstitutionalCasesByConstitutionalProcedure
def v (callsReferendumUnderFederalConstitutionalLaw : Prop) := callsReferendumUnderFederalConstitutionalLaw
def g (introducesBillsIntoDuma : Prop) := introducesBillsIntoDuma
def d (signsFederalLaws promulgatesFederalLaws : Prop) := signsFederalLaws ∧ promulgatesFederalLaws
inductive MessageSubject | stateOfCountry | principalDomesticPolicy | principalForeignPolicy
def e (addressesFederalAssemblyAnnuallyOn : MessageSubject → Prop) := ∀ s, addressesFederalAssemblyAnnuallyOn s
theorem promulgationRequired {signature promulgation} (h : d signature promulgation) : promulgation := h.2
end A84

namespace A85
inductive Parties | federalAndRegionalStateBodies | regionalStateBodies | other
def p1 (pair : Parties) (noAgreedSolution mayUseConciliation mayReferToCompetentCourt : Prop) :=
  (pair = .federalAndRegionalStateBodies ∨ pair = .regionalStateBodies) →
  mayUseConciliation ∧ (noAgreedSolution → mayReferToCompetentCourt)
inductive Conflict | constitution | federalLaw | internationalObligations | humanOrCivilRightsAndFreedoms
-- Параметры относятся к одному конкретному акту. Конфликт с каждым
-- названным источником прочитан как самостоятельное основание.
def p2 (actOfRegionalExecutive courtHasDecided : Bool) (conflict : Conflict → Prop)
    (maySuspendOnThisGround : Prop) :=
  maySuspendOnThisGround ↔
    actOfRegionalExecutive = true ∧ (∃ g, conflict g) ∧ courtHasDecided = false
theorem internationalConflictSufficient {conflict : Conflict → Prop} {suspend}
    (h : p2 true false conflict suspend) (hi : conflict .internationalObligations) :
    suspend := h.mpr ⟨rfl, ⟨_, hi⟩, rfl⟩
theorem courtDecisionEndsThisGround :
    p2 true false (fun _ => True) True ∧ ¬ p2 true true (fun _ => True) True :=
  ⟨⟨fun _ => ⟨rfl, ⟨.federalLaw, trivial⟩, rfl⟩, fun _ => trivial⟩,
   fun h => Bool.noConfusion (h.mp trivial).2.2⟩
end A85

inductive Territory | wholeRF | particularLocalities
structure Declaration (place : Territory) where
  imposesInPlace : Prop
  immediatelyInformsCouncil : Prop
  immediatelyInformsDuma : Prop
def Declaration.complete {place : Territory} (r : Declaration place) :=
  r.imposesInPlace ∧ r.immediatelyInformsCouncil ∧ r.immediatelyInformsDuma

namespace A86
def a (directsRussianForeignPolicy : Prop) := directsRussianForeignPolicy
def b (negotiates signsInternationalTreatiesOfRF : Prop) := negotiates ∧ signsInternationalTreatiesOfRF
def v (signsInstrumentsOfRatification : Prop) := signsInstrumentsOfRatification
def g (receivesCredentials receivesLettersOfRecallOfAccreditedDiplomats : Prop) :=
  receivesCredentials ∧ receivesLettersOfRecallOfAccreditedDiplomats
theorem recallLettersIncluded {c r} (h : g c r) : r := h.2
end A86

namespace A87
def p1 (supremeCommanderOfRussianArmedForces : Prop) := supremeCommanderOfRussianArmedForces
def p2 (aggressionAgainstRF immediateThreatOfAggression : Prop)
    (martialLaw : (p : Territory) → Declaration p) :=
  (aggressionAgainstRF ∨ immediateThreatOfAggression) → ∃ p, (martialLaw p).complete
def p3 (martialLawRegimeDeterminedByFKZ : Prop) := martialLawRegimeDeterminedByFKZ
theorem threatRequiresDumaNotice {law} (h : p2 False True law) :
    ∃ p, (law p).immediatelyInformsDuma := by
  obtain ⟨p,hp⟩ := h (Or.inr trivial)
  exact ⟨p,hp.2.2⟩
end A87

namespace A88
def article (circumstancesSpecifiedByFKZ : Prop) (emergency : (p : Territory) → Declaration p)
    (followsProcedureSpecifiedByFKZ : Territory → Prop) :=
  circumstancesSpecifiedByFKZ → ∃ p, followsProcedureSpecifiedByFKZ p ∧ (emergency p).complete
theorem bothChambersMustBeInformed {law procedure} (h : article True law procedure) :
    ∃ p, (law p).immediatelyInformsCouncil ∧ (law p).immediatelyInformsDuma := by
  obtain ⟨p,_,hp⟩ := h trivial
  exact ⟨p,hp.2⟩
end A88

namespace A89
def a (decidesRFCitizenship decidesPoliticalAsylum : Prop) := decidesRFCitizenship ∧ decidesPoliticalAsylum
inductive Honour | stateAward | honoraryTitle | highestMilitaryRank | highestSpecialRank
def b (confers : Honour → Prop) := ∀ h, confers h
def v (exercisesPardon : Prop) := exercisesPardon
theorem politicalAsylumIncluded {c a₁} (h : a c a₁) : a₁ := h.2
end A89

namespace A90
inductive Act | decree | order
def p1 (issues : Act → Prop) := ∀ a, issues a
def p2 (bindingThroughoutRF : Act → Prop) := ∀ a, bindingThroughoutRF a
inductive Superior | constitution | federalLaws
def p3 (mustConform : Act → Superior → Prop) := ∀ a s, mustConform a s
theorem orderMustRespectStatutes {conform} (h : p3 conform) : conform .order .federalLaws := h _ _
end A90

namespace A91
def article (incumbentHasImmunity : Prop) := incumbentHasImmunity
theorem immunityRequired : ¬ article False := id
end A91

inductive EndReason | termExpiry | resignation | lastingInabilityForHealth | removal
namespace A92
-- Моменты в общей линейной шкале. Второй момент относится к обычной
-- смене после истечения срока; досрочное прекращение регулирует ч. 2.
def p1 (ownOath startOfPowers : Nat) (termExpires : Bool) (newlyElectedOath endOfPowers : Nat) :=
  startOfPowers = ownOath ∧ (termExpires = true → endOfPowers = newlyElectedOath)
def early : EndReason → Bool
  | .termExpiry => false
  | _ => true
-- withinThreeCalendarMonthsFromCessation устанавливается календарём конкретного
-- дела, а не переводом месячного срока в фиксированное число дней.
def p2 (reason : EndReason) (earlyCessationRequired electionMustOccurWithinThreeCalendarMonthsFromCessation : Prop) :=
  early reason = true → earlyCessationRequired ∧ electionMustOccurWithinThreeCalendarMonthsFromCessation
inductive RestrictedPower | dissolveDuma | callReferendum | proposeAmendments | proposeConstitutionalRevision
def p3 (presidentUnableToAct pmTemporarilyPerformsDuties : Prop)
    (actingPresidentForbidden : RestrictedPower → Prop) :=
  (presidentUnableToAct → pmTemporarilyPerformsDuties) ∧ ∀ x, actingPresidentForbidden x
theorem removalTriggersEarlyElection {cease election} (h : p2 .removal cease election) : election := (h rfl).2
end A92

namespace A92_1
def covered : EndReason → Bool
  | .removal => false
  | _ => true
def p1 (reason : EndReason) (formerPresidentHasImmunity : Prop) := covered reason = true → formerPresidentHasImmunity
def p2 (reason : EndReason) (otherGuaranteesEstablishedByFederalLaw : Prop) :=
  covered reason = true → otherGuaranteesEstablishedByFederalLaw
def p3 (formerPresidentMayBeDeprivedOfImmunityUnderArticle93 : Prop) :=
  formerPresidentMayBeDeprivedOfImmunityUnderArticle93
theorem exclusionLimitedToThisGround : covered .lastingInabilityForHealth = true ∧ covered .removal = false := by decide
end A92_1

namespace A93
inductive Subject | incumbent | former
inductive Decision | removalFromOffice | strippingImmunity
def relevantDecision : Subject → Decision
  | .incumbent => .removalFromOffice
  | .former => .strippingImmunity
inductive Charge | highTreason | otherGraveCrime | other
def qualifyingCharge : Charge → Bool
  | .other => false
  | _ => true
def p1 (who : Subject) (c : Charge) (councilMayDecide : Decision → Prop)
    (dumaBroughtCharge supremeCourtFindsIndiciaOfCrime constitutionalCourtFindsProperChargeProcedure : Prop) :=
  councilMayDecide (relevantDecision who) → qualifyingCharge c = true ∧ dumaBroughtCharge ∧
  supremeCourtFindsIndiciaOfCrime ∧ constitutionalCourtFindsProperChargeProcedure
-- Знаменатель СФ определяется по ст. 95.3; для Думы ст. 95.7 устанавливает 450 мест.
structure Ballot where
  total : Nat
  yes : Nat
  nonempty : 0 < total
  valid : yes ≤ total
def oneThird (b : Ballot) : Bool := b.total ≤ 3*b.yes
def twoThirds (b : Ballot) : Bool := 2*b.total ≤ 3*b.yes
inductive Stage | dumaCharge | councilDecision
-- Доля инициативы берётся от общей численности Думы. Для решения палаты
-- передаётся её собственный бюллетень. Рассматривается одно и то же обвинение.
def p2 (stage : Stage) (deputyInitiative dumaChargeVote : Ballot)
    (councilDecisionVote : Parliament.CouncilVote)
    (opinionOfDumaSpecialCommission : Bool) : Bool :=
  let charge := deputyInitiative.total == 450 && dumaChargeVote.total == 450 &&
    oneThird deputyInitiative && opinionOfDumaSpecialCommission && twoThirds dumaChargeVote
  match stage with
  | .dumaCharge => charge
  | .councilDecision => charge && Parliament.twoThirds councilDecisionVote.tally
def p3 (threeCalendarMonthDeadlineFromDumaChargeExpired timelyCouncilDecision : Bool)
    (mustDecideWithinThreeCalendarMonths chargeDeemedRejected : Prop) :=
  mustDecideWithinThreeCalendarMonths ∧ (threeCalendarMonthDeadlineFromDumaChargeExpired = true →
    timelyCouncilDecision = false → chargeDeemedRejected)
theorem twoThirdsBoundary :
    p2 .councilDecision ⟨450,150,by decide,by decide⟩ ⟨450,300,by decide,by decide⟩
      ⟨⟨0,2,by decide⟩,120,by decide⟩ true = true ∧
    p2 .councilDecision ⟨450,150,by decide,by decide⟩ ⟨450,299,by decide,by decide⟩
      ⟨⟨0,2,by decide⟩,120,by decide⟩ true = false := by decide
theorem vacanciesCannotReduceDumaThreshold :
    p2 .dumaCharge ⟨449,150,by decide,by decide⟩ ⟨449,300,by decide,by decide⟩
      ⟨⟨0,2,by decide⟩,0,by decide⟩ true = false := by decide
theorem oneSenatorCannotRemovePresident :
    p2 .councilDecision ⟨450,150,by decide,by decide⟩ ⟨450,300,by decide,by decide⟩
      ⟨⟨0,0,by decide⟩,1,by decide⟩ true = false := by decide
theorem bothCourtOpinionsRequired :
    ¬ p1 .former .highTreason (fun _ => True) True True False := fun h => (h trivial).2.2.2
theorem missingDecisionRejects {must reject} (h : p3 true false must reject) : reject := h.2 rfl rfl
end A93
end Constitution.President
