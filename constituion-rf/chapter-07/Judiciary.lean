/-! Глава 7, снимок 06.10.2022. Модели относятся к конституционному основанию
для конкретного дела. Содержание отраслевых процедур, применение акта в деле и
квалификация органа устанавливаются по внешним данным. -/
namespace Constitution.Judiciary

namespace A118
def p1 {Actor : Type} (administersJustice isCourt : Actor → Prop) :=
  ∀ a, administersJustice a → isCourt a
inductive Process | constitutional | civil | economicArbitration | administrative | criminal
def p2 (judicialPowerExercisedThrough : Process → Prop) := ∀ p, judicialPowerExercisedThrough p
inductive Court | constitutional | supreme | federalGeneral | arbitration | regionalJusticeOfPeace
def p3 (systemSetByRFConstitutionAndFKZ : Prop) (constitutesJudicialSystem : Court → Prop)
    (extraordinaryCourtCreationForbidden : Prop) :=
  systemSetByRFConstitutionAndFKZ ∧ (∀ c, constitutesJudicialSystem c) ∧ extraordinaryCourtCreationForbidden
theorem extraordinaryCourtsForbidden {s c f} (h : p3 s c f) : f := h.2.2
end A118

inductive BankAct | openAccountOrDeposit | holdAccountOrDeposit | keepCash | keepValuables
def bankBan (forbiddenUnderFederalLawAtForeignBankOutsideRF : BankAct → Prop) :=
  ∀ act, forbiddenUnderFederalLawAtForeignBankOutsideRF act
structure Citizenship where
  russian : Bool
  foreign : Bool
  foreignResidencePermit : Bool
  otherForeignPermanentResidenceDocument : Bool
def domesticStatus (s : Citizenship) : Bool :=
  s.russian && !s.foreign && !s.foreignResidencePermit && !s.otherForeignPermanentResidenceDocument

namespace A119
structure Candidate where
  citizenship : Citizenship
  completedAge : Nat
  higherLegalEducation : Bool
  legalProfessionYears : Nat
  permanentlyResidentRF : Bool
def conditions (c : Candidate) : Bool :=
  domesticStatus c.citizenship && 25 ≤ c.completedAge && c.higherLegalEducation &&
  5 ≤ c.legalProfessionYears && c.permanentlyResidentRF
def article (c : Candidate) (eligible : Prop) (bankRestrictions : BankAct → Prop)
    (additionalFederalStatutoryRequirementsPossible : Prop) :=
  (eligible → conditions c = true) ∧ bankBan bankRestrictions ∧ additionalFederalStatutoryRequirementsPossible
theorem thresholdPair : conditions ⟨⟨true,false,false,false⟩,25,true,5,true⟩ = true ∧
    conditions ⟨⟨true,false,false,false⟩,24,true,5,true⟩ = false ∧
    conditions ⟨⟨true,false,false,false⟩,25,true,4,true⟩ = false := by decide
end A119

namespace A120
inductive Authority | constitution | federalLaw | other
def p1 (judgesIndependent : Prop) (subjectTo : Authority → Prop) :=
  judgesIndependent ∧ subjectTo .constitution ∧ subjectTo .federalLaw ∧ ¬ subjectTo .other
inductive Issuer | stateBody | otherBody
def p2 {Case Act : Type} (courtFoundInCaseActContraryToLaw : Case → Act → Issuer → Prop)
    (courtMustDecideAccordingToLaw : Case → Prop) :=
  ∀ c a i, courtFoundInCaseActContraryToLaw c a i → courtMustDecideAccordingToLaw c
theorem otherAuthorityExcluded {indep sub} (h : p1 indep sub) : ¬ sub .other := h.2.2.2
end A120

namespace A121
def p1 (judgesIrremovable : Prop) := judgesIrremovable
inductive Change | termination | suspension
def p2 (permitted procedureByFederalLaw groundsByFederalLaw : Change → Prop) :=
  ∀ c, permitted c → procedureByFederalLaw c ∧ groundsByFederalLaw c
theorem suspensionNeedsGround {permit proc grounds} (h : p2 permit proc grounds)
    (hp : permit .suspension) : grounds .suspension := (h _ hp).2
end A121

namespace A122
def p1 (judgesHaveImmunity : Prop) := judgesHaveImmunity
def p2 (criminalProsecutionOfJudgePermitted followsProcedureSetByFederalLaw : Prop) :=
  criminalProsecutionOfJudgePermitted → followsProcedureSetByFederalLaw
theorem procedureNecessary : ¬ p2 True False := fun h => h trivial
end A122

namespace A123
def p1 (closedHearingCaseProvidedByFederalLaw hearingMustBePublic closedHearingPermitted : Prop) :=
  (¬ closedHearingCaseProvidedByFederalLaw → hearingMustBePublic) ∧
  (closedHearingPermitted ↔ closedHearingCaseProvidedByFederalLaw)
def p2 (criminalTrialInAbsentiaCaseProvidedByFederalLaw barredHere : Prop) :=
  barredHere ↔ ¬ criminalTrialInAbsentiaCaseProvidedByFederalLaw
def p3 (adversarialProcess equalParties : Prop) := adversarialProcess ∧ equalParties
def p4 (caseProvidedByFederalLaw juryMustParticipate : Prop) := caseProvidedByFederalLaw → juryMustParticipate
theorem closureStatuteIsPermission : p1 True False True := ⟨fun h => h trivial, Iff.rfl⟩
theorem inAbsentiaDefaultBar : p2 False True := ⟨fun _ h => h, fun _ => trivial⟩
end A123

namespace A124
def article (financedExclusivelyFromFederalBudget permitsFullIndependentJusticeInAccordanceWithFederalLaw : Prop) :=
  financedExclusivelyFromFederalBudget ∧ permitsFullIndependentJusticeInAccordanceWithFederalLaw
theorem adequateFundingNecessary {f a} (h : article f a) : a := h.2
end A124

namespace A125
inductive Goal | foundationsOfConstitutionalOrder | fundamentalHumanAndCivilRightsAndFreedoms
  | supremacyAndDirectEffectThroughoutRF
def p1 (supremeBodyOfConstitutionalReview : Prop) (judicialPowerByConstitutionalProceedingsFor : Goal → Prop)
    (judges : Nat) (chairAndDeputyIncluded : Prop) :=
  supremeBodyOfConstitutionalReview ∧ (∀ g, judicialPowerByConstitutionalProceedingsFor g) ∧
    judges = 11 ∧ chairAndDeputyIncluded

structure Support where
  total : Nat
  signatories : Nat
  nonempty : 0 < total
  valid : signatories ≤ total
def oneFifth (s : Support) : Bool := s.total ≤ 5 * s.signatories
inductive Applicant
  | president | federationCouncil | stateDuma | senateGroup (support : Support) | deputyGroup (support : Support)
  | government | supremeCourt | subjectLegislature | subjectExecutive | other
def applicantForAbstractReview : Applicant → Bool
  | .senateGroup s => oneFifth s
  | .deputyGroup s => s.total == 450 && oneFifth s
  | .other => false
  | _ => true
inductive FederalInstrument | constitutionalLaw | ordinaryLaw | presidentialNormativeAct | senateNormativeAct
  | dumaNormativeAct | governmentNormativeAct
inductive RegionalInstrument | republicConstitution | charter | law | otherNormativeAct
inductive Field | federal | joint | outsideBoth deriving DecidableEq
inductive Agreement | federalWithRegionalAuthorities | regionalAuthoritiesAmongThemselves
inductive Instrument
  | federal (kind : FederalInstrument)
  | regional (kind : RegionalInstrument) (field : Field)
  | domesticAgreement (kind : Agreement)
  | rfInternationalTreaty (enteredIntoForce : Bool)
  | other
-- Полное перечисление а–г; для региональных законов и иных нормативных актов
-- установлена оговорка о предмете. Конституции и уставы представлены отдельно.
def p2a : Instrument → Bool | .federal _ => true | _ => false
def p2b : Instrument → Bool
  | .regional .republicConstitution _ | .regional .charter _ => true
  | .regional _ f => f != .outsideBoth
  | _ => false
def p2v : Instrument → Bool | .domesticAgreement _ => true | _ => false
def p2g : Instrument → Bool | .rfInternationalTreaty inForce => !inForce | _ => false
def p2 (requestedBy : Applicant) (target : Instrument) : Bool :=
  applicantForAbstractReview requestedBy && (p2a target || p2b target || p2v target || p2g target)

inductive CompetenceDispute | betweenFederalAuthorities | betweenFederalAndSubjectAuthorities
  | betweenHighestSubjectStateBodies | other
def p3a : CompetenceDispute → Bool | .betweenFederalAuthorities => true | _ => false
def p3b : CompetenceDispute → Bool | .betweenFederalAndSubjectAuthorities => true | _ => false
def p3v : CompetenceDispute → Bool | .betweenHighestSubjectStateBodies => true | _ => false
def p3 (pair : CompetenceDispute) : Bool := p3a pair || p3b pair || p3v pair

def concreteReviewTarget (act : Instrument) := p2a act || p2b act
def p4a (citizenComplaintOfConstitutionalRightsViolation : Bool) (act : Instrument)
    (appliedInThisCase exhaustedAllOtherDomesticJudicialRemedies : Bool) :=
  citizenComplaintOfConstitutionalRightsViolation && concreteReviewTarget act &&
  appliedInThisCase && exhaustedAllOtherDomesticJudicialRemedies
def p4b (courtRequest : Bool) (act : Instrument) (toBeAppliedInThisCase : Bool) :=
  courtRequest && concreteReviewTarget act && toBeAppliedInThisCase
inductive ConcreteRoute
  | citizenComplaint (aboutRights applied exhausted : Bool)
  | courtRequest (toBeAppliedInCase : Bool)
def p4 (route : ConcreteRoute) (act : Instrument) (reviewByConstitutionalCourtInFKZProcedure : Prop) :=
  (match route with
   | .citizenComplaint r a e => p4a r act a e
   | .courtRequest a => p4b true act a) = true → reviewByConstitutionalCourtInFKZProcedure
def interpreterApplicant : Applicant → Bool
  | .president | .federationCouncil | .stateDuma | .government | .subjectLegislature => true
  | _ => false
def p5 (requester : Applicant) (constitutionalCourtInterpretsConstitution : Prop) :=
  interpreterApplicant requester = true → constitutionalCourtInterpretsConstitution
inductive Bill
  | amendmentDraft | federalConstitutionalDraft | federalDraft
  | lawAdoptedUnder107part2 | lawAdoptedUnder107part3 | lawAdoptedUnder108part2 | other
def p5_1a (presidentRequest : Bool) (bill : Bill) (alreadySigned : Bool) :=
  presidentRequest && match bill with
  | .amendmentDraft | .federalConstitutionalDraft | .federalDraft => !alreadySigned
  | .lawAdoptedUnder107part2 | .lawAdoptedUnder107part3 | .lawAdoptedUnder108part2 => !alreadySigned
  | .other => false
inductive Tribunal | foreignCourt | internationalInterstateCourt | foreignArbitration | internationalArbitration
inductive Enforcement
  | interstateBody (basedOnRFTreatyInterpretationContraryToConstitution : Bool)
  | judicialOrArbitral (court : Tribunal) (imposesDutyOnRF conflictsWithRFPublicOrderFoundations : Bool)
def p5_1b (decision : Enforcement) : Bool :=
  match decision with
  | .interstateBody conflict => conflict
  | .judicialOrArbitral _ duty conflict => duty && conflict
def p5_1v (presidentRequest beforePromulgationByRegionalHead : Bool) :=
  presidentRequest && beforePromulgationByRegionalHead
inductive SpecialRoute
  | national (request : Bool) (bill : Bill) (signed : Bool)
  | enforcement (decision : Enforcement)
  | subjectLaw (request beforePromulgation : Bool)
def p5_1 (route : SpecialRoute) (checksConstitutionality decidesEnforceabilityUnderFKZ
    checksConstitutionalityUnderFKZ : Prop) :=
  match route with
  | .national req bill signed => p5_1a req bill signed = true → checksConstitutionality
  | .enforcement d => p5_1b d = true → decidesEnforceabilityUnderFKZ
  | .subjectLaw req before => p5_1v req before = true → checksConstitutionalityUnderFKZ
inductive Decision
  | actOrProvisionUnconstitutional | internationalTreatyIncompatible | constitutionalInCourtInterpretation
inductive Consequence | losesForce | entryIntoForceBarred | applicationBarred | contraryInterpretationBarred
def p6 (required : Decision → Consequence → Prop) :=
  required .actOrProvisionUnconstitutional .losesForce ∧
  required .internationalTreatyIncompatible .entryIntoForceBarred ∧
  required .internationalTreatyIncompatible .applicationBarred ∧
  required .constitutionalInCourtInterpretation .contraryInterpretationBarred
inductive Office | sittingPresident | formerPresident
inductive Charge | highTreason | otherGraveCrime | other
def p7 (federationCouncilRequest : Bool) (_ : Office) (charge : Charge)
    (givesOpinionOnObservanceOfChargeProcedure : Prop) :=
  federationCouncilRequest = true → (charge = .highTreason ∨ charge = .otherGraveCrime) →
    givesOpinionOnObservanceOfChargeProcedure
def p8 {Power : Type} (establishedByFKZ constitutionalCourtExercises : Power → Prop) :=
  ∀ p, establishedByFKZ p → constitutionalCourtExercises p
theorem oneFifthBoundary : p2 (.deputyGroup ⟨450,90,by decide,by decide⟩)
    (.federal .ordinaryLaw) = true ∧ p2 (.deputyGroup ⟨450,89,by decide,by decide⟩)
    (.federal .ordinaryLaw) = false := by decide
theorem fiveSeatsAreNotTheDuma : p2 (.deputyGroup ⟨5,1,by decide,by decide⟩)
    (.federal .ordinaryLaw) = false := by decide
theorem adoptedLawBeforeSignature :
    p5_1a true .lawAdoptedUnder107part3 false = true ∧
    p5_1a true .lawAdoptedUnder107part3 true = false ∧
    p5_1a false .lawAdoptedUnder107part3 false = false := by decide
theorem alreadySignedOutsidePreliminaryReview : p5_1a true .federalDraft true = false := by decide
theorem externalTreatyOnlyBeforeEntry : p2 .president (.rfInternationalTreaty false) = true ∧
    p2 .president (.rfInternationalTreaty true) = false := by decide
theorem differentRequesters : applicantForAbstractReview .subjectExecutive = true ∧
    interpreterApplicant .subjectExecutive = false := by decide
theorem concreteReviewRoutes :
    p4a true (.federal .ordinaryLaw) true false = false ∧
    p4b true (.federal .ordinaryLaw) true = true ∧
    p4b true (.rfInternationalTreaty false) true = false := by decide
theorem awardRequiresBoth : p5_1b (.judicialOrArbitral .internationalArbitration true false) = false ∧
    p5_1b (.judicialOrArbitral .internationalArbitration false true) = false ∧
    p5_1b (.judicialOrArbitral .internationalArbitration true true) = true := by decide
end A125

namespace A126
/-- Все перечисленные виды дел ограничены подсудностью судам общей юрисдикции
и арбитражным судам; для одного дела подсудность устанавливается отдельно. -/
inductive Matter | civil | economicDisputes | criminal | administrative | otherWithinGeneralOrArbitrationCourts
inductive Court | generalJurisdiction | arbitration
inductive Process | civil | arbitration | administrative | criminal
def article {Case : Type} (matter : Case → Matter) (withinGeneralOrArbitrationJurisdiction : Case → Prop)
    (supremeCourtHighestFor : Case → Matter → Prop) (courtsFormedUnderFKZ : Court → Prop)
    (judicialPowerThrough : Process → Prop) (supremeCourtSupervisionInProceduralFormsSetByFederalLaw : Court → Prop)
    (explainsQuestionsOfJudicialPractice : Prop) :=
  (∀ c, withinGeneralOrArbitrationJurisdiction c → supremeCourtHighestFor c (matter c)) ∧ (∀ c, courtsFormedUnderFKZ c) ∧ (∀ p, judicialPowerThrough p) ∧
  (∀ c, supremeCourtSupervisionInProceduralFormsSetByFederalLaw c) ∧ explainsQuestionsOfJudicialPractice
theorem arbitrationSupervision {C : Type} {m : C → Matter} {j highest f p s e} (h : article m j highest f p s e) : s .arbitration := h.2.2.2.1 _
end A126

namespace A127
/-- Текст редакции содержит только отметку об исключении статьи поправкой 2014 г. -/
inductive Status | excludedBy2014Amendment
def article : Status := .excludedBy2014Amendment
theorem excludedInSnapshot : article = .excludedBy2014Amendment := rfl
end A127

namespace A128
inductive HighCourt | constitutional | supreme
inductive Office | chair | deputyChair | judge
def p1 (appointedByCouncilOnPresidentialNomination : HighCourt → Office → Prop) :=
  ∀ c o, appointedByCouncilOnPresidentialNomination c o
def p2 (appointedByPresidentUnderFKZInOtherFederalCourts : Office → Prop) :=
  ∀ o, appointedByPresidentUnderFKZInOtherFederalCourts o
inductive Court | constitutional | supreme | otherFederal
inductive Aspect | powers | formation | operations
def p3 (setByConstitutionAndFKZ : Court → Aspect → Prop) (alsoRegulatedByProceduralLegislation : A126.Process → Prop) :=
  (∀ c a, setByConstitutionAndFKZ c a) ∧ ∀ p, alsoRegulatedByProceduralLegislation p
theorem deputyAppointment {appointment} (h : p1 appointment) : appointment .constitutional .deputyChair := h _ _
end A128

namespace A129
inductive Function | overseeConstitutionObservance | overseeExecutionOfLaws | overseeHumanAndCivilRights
  | prosecutionWithinPowers | otherFunctions
inductive Aspect | powersAndFunctions | organization | procedure
def p1 (unifiedFederalCentralizedSystem : Prop) (exercises : Function → Prop) (setByFederalLaw : Aspect → Prop) :=
  unifiedFederalCentralizedSystem ∧ (∀ f, exercises f) ∧ ∀ a, setByFederalLaw a
def p2 (c : Citizenship) (mayServeAsProsecutor : Prop) (bankRestrictions : BankAct → Prop) :=
  (mayServeAsProsecutor → domesticStatus c = true) ∧ bankBan bankRestrictions
inductive GeneralPost | prosecutorGeneral | deputyProsecutorGeneral
inductive RegionalPost | subjectProsecutor | equivalentMilitary | equivalentOtherSpecialized
structure PresidentialPower where
  appointAfterConsultingCouncil : Prop
  dismiss : Prop
def PresidentialPower.held (p : PresidentialPower) := p.appointAfterConsultingCouncil ∧ p.dismiss
def p3 (presidentPowers : GeneralPost → PresidentialPower) := ∀ p, (presidentPowers p).held
def p4 (presidentPowers : RegionalPost → PresidentialPower) := ∀ p, (presidentPowers p).held
inductive Action | appoint | dismiss deriving DecidableEq
def p5 (otherProsecutorUnderThisProcedureByFederalLaw : Prop) (presidentHasPower : Action → Prop) :=
  otherProsecutorUnderThisProcedureByFederalLaw → ∀ a, presidentHasPower a
inductive LocalPost | city | district | equivalent deriving DecidableEq
/-- Отступление от общего порядка устанавливается для каждой должности и действия. -/
def p6 (lawProvidesOtherwise prosecutorGeneralHasPower : LocalPost → Action → Prop) :=
  ∀ p a, ¬ lawProvidesOtherwise p a → prosecutorGeneralHasPower p a
theorem districtDefault {otherwise power} (h : p6 otherwise power) (hn : ¬ otherwise .district .dismiss) :
    power .district .dismiss := h _ _ hn

/-- У районного прокурора специальный порядок одного действия сохраняет общий
порядок другого. Специальный порядок может передать первое действие иному органу. -/
theorem partialDistrictException (special : Action) :
    let exception := fun p a => p = LocalPost.district ∧ a = special
    let retained := fun p a => ¬ exception p a
    p6 exception retained ∧ ¬ retained .district special ∧
      (∀ a, a ≠ special → retained .district a) := by
  exact ⟨fun _ _ h => h, fun h => h ⟨rfl, rfl⟩, fun _ different h => different h.2⟩
end A129
end Constitution.Judiciary
