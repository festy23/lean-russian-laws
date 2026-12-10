/- Конституция РФ, гл. 5, снимок 06.10.2022. Параметры Prop обозначают
юридические требования, полномочия и квалификацию конкретного дела.
Сроки в днях и месяцах измеряются от указанного в норме события. -/
namespace Constitution.Parliament

inductive Chamber | council | duma deriving DecidableEq
structure Person where
  age : Nat
  russianCitizen : Bool
  permanentlyResidentInRussia : Bool
  foreignCitizen : Bool
  hasForeignPermanentResidenceDocument : Bool
  mayVote : Bool

def domesticStatus (p : Person) : Bool :=
  p.russianCitizen && p.permanentlyResidentInRussia && !p.foreignCitizen &&
    !p.hasForeignPermanentResidenceDocument

inductive FinancialAction | openAccountOrDeposit | holdAccountOrDeposit | storeCash | storeValuables
def foreignBankRule (banUnderFederalLaw : FinancialAction → Prop) : Prop := ∀ a, banUnderFederalLaw a

structure Vote where
  yes : Nat
  total : Nat
  positiveTotal : 0 < total
  valid : yes ≤ total

def majority (v : Vote) : Bool := 2 * v.yes > v.total
def twoThirds (v : Vote) : Bool := 3 * v.yes ≥ 2 * v.total
def threeQuarters (v : Vote) : Bool := 4 * v.yes ≥ 3 * v.total

namespace A94
def article (federalAssemblyIsRFParliament representativeBody legislativeBody : Prop) : Prop :=
  federalAssemblyIsRFParliament ∧ representativeBody ∧ legislativeBody
theorem legislativeRole {p r l} (h : article p r l) : l := h.2.2
end A94

namespace A95
-- Тип Chamber перечисляет ровно две палаты.
def p1 (isChamberOfAssembly : Chamber → Prop) := ∀ c, isChamberOfAssembly c
inductive TermEnd | expiry | resignation | other deriving DecidableEq
inductive Organ | legislative | executive
def formerPresidentSeat : TermEnd → Bool
  | .expiry | .resignation => true
  | .other => false
structure Membership (Subject : Type) where
  allMembersAreSenators : Prop
  representativesOf : Subject → Organ → Nat
  serveForTermOfOrgan : Subject → Organ → Prop
  formerPresidentEntitledForLife : TermEnd → Prop
  formerPresidentMayDecline : TermEnd → Prop
  russianRepresentativesAppointedByPresident : Prop
  appointedForRussia : Nat
  ofThemForLife : Nat
def p2 {Subject} (m : Membership Subject) : Prop :=
  m.allMembersAreSenators ∧ (∀ s o, m.representativesOf s o = 1 ∧ m.serveForTermOfOrgan s o) ∧
  (∀ e, formerPresidentSeat e = true → m.formerPresidentEntitledForLife e ∧ m.formerPresidentMayDecline e) ∧
  m.russianRepresentativesAppointedByPresident ∧ m.appointedForRussia ≤ 30 ∧
  m.ofThemForLife ≤ m.appointedForRussia ∧ m.ofThemForLife ≤ 7
-- Счёт по субъектам из ст. 65 и фактически осуществляющим полномочия категориям «б», «в».
def p3 (subjects65 servingFormerPresidents servingAppointees : Nat) :=
  2 * subjects65 + servingFormerPresidents + servingAppointees
def p4 (p : Person) (mayBeSenator : Prop) (banAtForeignBanksAbroad : FinancialAction → Prop) : Prop :=
  (mayBeSenator → domesticStatus p = true ∧ p.age ≥ 30) ∧ foreignBankRule banAtForeignBanksAbroad
def p5 (mayBeAppointedLifetimeRFRepresentative citizen distinguishedStateAndPublicService : Prop) :=
  mayBeAppointedLifetimeRFRepresentative → citizen ∧ distinguishedStateAndPublicService
def p6 (appointedRFRepresentative lifetime : Bool) (termYears : Nat) : Prop :=
  appointedRFRepresentative = true → lifetime = false → termYears = 6
def p7 (dumaSeats : Nat) := dumaSeats = 450
theorem totalWithDeclinedFormerSeat : p3 89 0 7 = 185 := rfl
end A95

/-- Привязка ведомости голосования СФ к конституционному составу по 95.3,
включая сенаторов, осуществляющих полномочия по пунктам «б» и «в». -/
def subjectsInSnapshot := 89
structure CouncilComposition where
  servingFormerPresidents : Nat
  servingAppointees : Nat
  withinAppointmentLimit : servingAppointees ≤ 30

def CouncilComposition.total (c : CouncilComposition) :=
  A95.p3 subjectsInSnapshot c.servingFormerPresidents c.servingAppointees

structure CouncilVote where
  composition : CouncilComposition
  yes : Nat
  valid : yes ≤ composition.total

def CouncilVote.tally (v : CouncilVote) : Vote :=
  ⟨v.yes, v.composition.total, by
    simp [CouncilComposition.total, A95.p3, subjectsInSnapshot]
    omega, v.valid⟩

/-- Для решений Думы применяется конституционный состав 450 депутатов (КС № 2-П/1995). -/
def validDumaDenominator (vote : Vote) : Bool := vote.total == 450

namespace A96
def p1 (dumaElectedForYears : Nat) := dumaElectedForYears = 5
def p2 (councilFormationByFL dumaElectionByFL : Prop) := councilFormationByFL ∧ dumaElectionByFL
theorem termYears : p1 5 := rfl
end A96

namespace A97
def p1 (p : Person) (mayBeElectedDeputy : Prop) (banAtForeignBanksAbroad : FinancialAction → Prop) :=
  (mayBeElectedDeputy → domesticStatus p = true ∧ p.mayVote = true ∧ p.age ≥ 21) ∧
  foreignBankRule banAtForeignBanksAbroad
def p2 (isDumaDeputy isSenator isDeputyOtherStateRepresentativeOrgan isMunicipalDeputy : Bool) : Bool :=
  !(isDumaDeputy && (isSenator || isDeputyOtherStateRepresentativeOrgan || isMunicipalDeputy))
inductive Activity | teaching | scientific | otherCreative | otherPaid | unpaid deriving DecidableEq
def p3 (professionalPermanent : Prop) (stateService : Bool) (otherActivity : Activity) :=
  professionalPermanent ∧ stateService = false ∧ otherActivity ≠ .otherPaid
theorem scientistMayRetainPaidResearch : p3 True false .scientific := ⟨trivial, rfl, by decide⟩
end A97

namespace A98
inductive Measure | detain | arrest | search | personalInspection deriving DecidableEq
-- Вход: лицо наделено мандатом сенатора или депутата. Модель фиксирует препятствие
-- ст. 98.1; снятие неприкосновенности отдельным решением регулирует ч. 2.
def barred (inTerm detainedAtCrimeScene statutorySafetyOfOtherPeople : Bool) (measure : Measure) :=
  inTerm && match measure with
    | .personalInspection => !statutorySafetyOfOtherPeople
    | _ => !detainedAtCrimeScene
def p1 (inTerm : Bool) (immunityThroughoutTerm : Prop)
    (detainedAtCrimeScene statutorySafetyOfOtherPeople : Bool) (forbidden : Measure → Prop) :=
  (inTerm = true → immunityThroughoutTerm) ∧
  ∀ m, barred inTerm detainedAtCrimeScene statutorySafetyOfOtherPeople m = true → forbidden m
def p2 (memberChamber decidingChamber : Chamber) (decisionOnLifting generalProsecutorSubmission : Prop) :=
  decisionOnLifting → decidingChamber = memberChamber ∧ generalProsecutorSubmission
theorem inspectionExceptionHasOwnBasis :
    barred true true false .personalInspection = true ∧ barred true true false .detain = false := by decide

/-- Стадия рассмотрения представления Генпрокурора. Действие положительного
решения для лица, дела, меры и момента устанавливается по материалам дела. -/
inductive Lifting (PersonId CaseId Time : Type)
  | noSubmission
  | submitted
  | refused (byChamber : Chamber)
  | granted (byChamber : Chamber) (effectiveFor : PersonId → CaseId → Measure → Time → Bool)

def immunityBar {P C T : Type} (person : P) (caseId : C) (measure : Measure) (time : T)
    (memberChamber : Chamber) (inTerm detainedAtCrimeScene statutorySafetyOfOtherPeople : Bool)
    (lifting : Lifting P C T) : Bool :=
  let lifted := match lifting with
    | .granted chamber effectiveFor => chamber == memberChamber && effectiveFor person caseId measure time
    | _ => false
  barred inTerm detainedAtCrimeScene statutorySafetyOfOtherPeople measure && !lifted

theorem arrestAfterLifting :
    let bar := fun (l : Lifting Nat Nat Nat) =>
      immunityBar 1 4 .arrest 7 .duma true false false l
    let effective := fun (p c : Nat) (m : Measure) (t : Nat) =>
      p == 1 && c == 4 && m == .arrest && t ≥ 7
    bar .submitted = true ∧ bar (.refused .duma) = true ∧
      bar (.granted .council effective) = true ∧ bar (.granted .duma effective) = false ∧
      immunityBar 1 4 .search 7 .duma true false false (.granted .duma effective) = true ∧
      immunityBar 1 4 .arrest 6 .duma true false false (.granted .duma effective) = true ∧
      immunityBar 2 4 .arrest 7 .duma true false false (.granted .duma effective) = true ∧
      immunityBar 1 5 .arrest 7 .duma true false false (.granted .duma effective) = true := by decide
end A98

namespace A99
def p1 (assemblyPermanent : Prop) := assemblyPermanent
def p2 (dayAfterElection : Nat) (earlyPresidentialConvocation : Bool) : Bool :=
  dayAfterElection == 30 || (dayAfterElection < 30 && earlyPresidentialConvocation)
def p3 (firstMeetingOpenedByOldestDeputy : Prop) := firstMeetingOpenedByOldestDeputy
def p4 (newDumaHasBegunWorking oldDumaPowersTerminated : Prop) :=
  newDumaHasBegunWorking → oldDumaPowersTerminated
theorem day30AndEarlyCall : p2 30 false = true ∧ p2 29 false = false ∧ p2 29 true = true := by decide
end A99

namespace A100
def p1 (ordinaryChamberSittingsSeparate : Prop) := ordinaryChamberSittingsSeparate
def p2 (standingOrdersProvideCase : Bool) (openByDefault maySitClosed : Prop) :=
  openByDefault ∧ (maySitClosed ↔ standingOrdersProvideCase = true)
theorem closureRequiresStandingOrders : p2 true True True ∧ ¬ p2 false True True := by
  simp [p2]
def p3 (hearingPresidentialAddress mayMeetTogether : Prop) := hearingPresidentialAddress → mayMeetTogether
theorem addressGround {right : Prop} (h : p3 True right) : right := h trivial
end A100

namespace A101
inductive Officer | chair | deputyChair
def p1 (electsFromOwnMembers : Chamber → Officer → Prop) := ∀ c o, electsFromOwnMembers c o
def p2 (conductSittings manageInternalOrder : Chamber → Officer → Prop) :=
  ∀ c o, conductSittings c o ∧ manageInternalOrder c o
def p3 (formsCommittees formsCommissions conductsHearingsOnOwnJurisdiction : Chamber → Prop) :=
  ∀ c, formsCommittees c ∧ formsCommissions c ∧ conductsHearingsOnOwnJurisdiction c
def p4 (adoptsOwnStandingOrders decidesInternalOrder : Chamber → Prop) :=
  ∀ c, adoptsOwnStandingOrders c ∧ decidesInternalOrder c
def p5 (bothChambersEstablishAccountsChamberToControlFederalBudget
    compositionByFederalLaw procedureByFederalLaw : Prop) :=
  bothChambersEstablishAccountsChamberToControlFederalBudget ∧ compositionByFederalLaw ∧ procedureByFederalLaw
theorem councilFormsCommissions {a b d} (h : p3 a b d) : b .council := (h .council).2.1
end A101

inductive CourtLevel | constitutional | supreme | cassation | appeal deriving DecidableEq
inductive JudgeOffice | chair | deputyChair | judge
inductive Prosecutor | general | deputyGeneral | regional | equivalentMilitary | equivalentSpecialized
inductive MinisterField | defence | stateSecurity | interior | justice | foreignAffairs
  | emergencyPreventionAndDisasterRelief | publicSafety
inductive PersonnelAct | appointment | dismissal
inductive AccountsOffice | chair | deputyChair | halfAuditors deriving DecidableEq

inductive ChamberDecision | noDecision | resolution | otherForm deriving DecidableEq

/-- Юридическая оценка решения по конкретному вопросу. -/
def properResolution (assigned : Prop) : ChamberDecision → Prop
  | .noDecision => True
  | .resolution => assigned
  | .otherForm => False

namespace A102
inductive Matter
  | approveSubjectBoundaryChange | approvePresidentialMartialLawDecree | approvePresidentialEmergencyDecree
  | decideArmyUseAbroad | callPresidentialElection | removePresident | stripFormerPresidentImmunity
  | appointJudge (court : CourtLevel) (office : JudgeOffice)
  | consultProsecutorNomination (office : Prosecutor)
  | accounts (action : PersonnelAct) (office : AccountsOffice)
  | consultExecutiveHeadIncludingMinister (field : MinisterField)
  | terminateJudge (court : CourtLevel) (office : JudgeOffice)
  | hearAnnualGeneralProsecutorReportOnLegalityAndOrder
structure Facts where
  presidentialSubmission : Bool
  fkzProcedure : Bool
  dishonouringConduct : Bool
  otherFKZGroundShowingInability : Bool
-- Указанные условия конкретного пункта компетенции; последующие процедуры внешние.
def p1 (f : Facts) : Matter → Bool
  | .appointJudge c _ => (c == .constitutional || c == .supreme) && f.presidentialSubmission
  | .consultProsecutorNomination _ | .consultExecutiveHeadIncludingMinister _ => f.presidentialSubmission
  | .accounts _ o => (o == .chair || o == .halfAuditors) && f.presidentialSubmission
  | .terminateJudge _ _ => f.presidentialSubmission && f.fkzProcedure &&
      (f.dishonouringConduct || f.otherFKZGroundShowingInability)
  | _ => true
def p2 (assignedByConstitution : Prop) (decision : ChamberDecision) :=
  properResolution assignedByConstitution decision
theorem resolutionWithinJurisdiction :
    p2 True .noDecision ∧ p2 True .resolution ∧ ¬ p2 False .resolution ∧ ¬ p2 True .otherForm := by
  simp [p2, properResolution]
def p3 (v : CouncilVote) (otherConstitutionalProcedure : Option Bool) :=
  otherConstitutionalProcedure.getD (majority v.tally)
theorem oneSenatorCannotPassResolution :
    p3 ⟨⟨0,0,by decide⟩,1,by decide⟩ none = false := by decide
theorem noAppointmentOfCassationJudge :
  p1 ⟨true,true,true,true⟩ (.appointJudge .cassation .chair) = false := rfl
end A102

namespace A103
inductive Matter
  | approvePM | approveDeputyPM | approveMinister (excluded83d1 : Bool) | decideGovernmentConfidence
  | hearAnnualGovernmentReportIncludingDumaQuestions | centralBankChair (act : PersonnelAct)
  | hearAnnualCentralBankReport | accounts (act : PersonnelAct) (office : AccountsOffice)
  | humanRightsCommissioner (act : PersonnelAct) | proclaimAmnesty
  | accusePresidentForRemoval | accuseFormerPresidentToStripImmunity
def competence (presidentSubmission pmSubmission : Bool) : Matter → Bool
  | .approvePM => presidentSubmission
  | .approveDeputyPM => pmSubmission
  | .approveMinister excluded => pmSubmission && !excluded
  | .accounts _ office => presidentSubmission && (office == .deputyChair || office == .halfAuditors)
  | _ => true
def p1 (presidentSubmission pmSubmission : Bool) (entrusted : Matter → Prop)
    (ombudsman : Person) (eligibleAsOmbudsman actsUnderFKZ : Prop)
    (banAtForeignBanksAbroad : FinancialAction → Prop) :=
  (∀ m, entrusted m ↔ competence presidentSubmission pmSubmission m = true) ∧
  (eligibleAsOmbudsman → domesticStatus ombudsman = true) ∧ actsUnderFKZ ∧ foreignBankRule banAtForeignBanksAbroad
def p2 (assignedByConstitution : Prop) (decision : ChamberDecision) :=
  properResolution assignedByConstitution decision
theorem resolutionWithinJurisdiction :
    p2 True .noDecision ∧ p2 True .resolution ∧ ¬ p2 False .resolution ∧ ¬ p2 True .otherForm := by
  simp [p2, properResolution]
def p3 (v : Vote) (otherConstitutionalProcedure : Option Bool) :=
  validDumaDenominator v && otherConstitutionalProcedure.getD (majority v)
theorem specialMinisterExcluded : competence false true (.approveMinister true) = false := rfl
theorem specialMinisterNotEntrusted {entrusted ombudsman eligible acts bans}
    (h : p1 false true entrusted ombudsman eligible acts bans) :
    ¬ entrusted (.approveMinister true) := fun he => Bool.noConfusion ((h.1 _).mp he)
end A103

namespace A103_1
inductive Addressee | headOfStateOrgan | headOfLocalGovernmentOrgan
def article {Official Question : Type} (kind : Official → Addressee)
    (mayExerciseControl : Chamber → Prop) (withinCompetence : Official → Question → Prop)
    (mayInquireOf : Chamber → Addressee → Official → Question → Prop)
    (procedureByFederalLawsAndChamberStandingOrders : Prop) :=
  (∀ c, mayExerciseControl c) ∧ (∀ c o q, withinCompetence o q → mayInquireOf c (kind o) o q) ∧
  procedureByFederalLawsAndChamberStandingOrders
theorem localInquiry {O Q : Type} {k : O → Addressee} {a b c d} {o q}
    (h : @article O Q k a b c d) (hk : k o = .headOfLocalGovernmentOrgan) (hb : b o q) :
    c .duma .headOfLocalGovernmentOrgan o q := hk ▸ h.2.1 .duma o q hb
theorem inquiriesDistinguishQuestions :
    @article Unit Bool (fun _ => .headOfLocalGovernmentOrgan) (fun _ => True) (fun _ q => q = true)
      (fun _ _ _ q => q = true) True :=
  ⟨fun _ => trivial, fun _ _ _ h => h, trivial⟩
end A103_1

namespace A104
inductive Sponsor | president | council | senator | dumaDeputy | government | regionalLegislature
  | constitutionalCourt | supremeCourt | other
def p1 (matterInCourtJurisdiction : Bool) : Sponsor → Bool
  | .constitutionalCourt | .supremeCourt => matterInCourtJurisdiction
  | .other => false
  | _ => true
def p2 (submittedToDuma : Prop) := submittedToDuma
inductive Bill | introduceTax | abolishTax | exemptFromTax | governmentLoan | changeStateFinancialObligations
  | otherWithFederalBudgetExpense | other
def p3 (opinionPresent : Bool) : Bill → Bool
  | .other => true
  | _ => opinionPresent
theorem opinionPresenceSufficientForThisFilter : p3 true .abolishTax = true ∧ p3 false .abolishTax = false := by decide
theorem courtsNeedJurisdiction :
    p1 false .supremeCourt = false ∧ p1 true .supremeCourt = true ∧
    p1 false .constitutionalCourt = false ∧ p1 true .constitutionalCourt = true := by decide
end A104

namespace A105
def p1 (federalLawsAdoptedByDuma : Prop) := federalLawsAdoptedByDuma
def p2 (v : Vote) (constitutionalException : Option Bool) := validDumaDenominator v && constitutionalException.getD (majority v)
def p3 (adoptedByDuma : Prop) (mustSendToCouncilWithinDays : Nat → Prop) :=
  adoptedByDuma → mustSendToCouncilWithinDays 5
inductive CouncilOutcome | voted (vote : CouncilVote) | rejected | notConsideredIn14Days | pending
-- Связь со ст. 106 по Постановлению КС РФ от 23.03.1995 № 1-П.
def deemedApproved (mandatoryReview : Bool) : CouncilOutcome → Bool
  | .voted v => majority v.tally
  | .notConsideredIn14Days => !mandatoryReview
  | .rejected | .pending => false
def p4 (mandatoryReview : Bool) (outcome : CouncilOutcome)
    (deemedApprovedByCouncil mayFormConciliationCommission afterConciliation mustReconsiderInDuma : Prop) :=
  (deemedApproved mandatoryReview outcome = true ↔ deemedApprovedByCouncil) ∧
  (outcome = .rejected → mayFormConciliationCommission) ∧
  (outcome = .rejected → afterConciliation → mustReconsiderInDuma)
def p5 (dumaDisagreesWithCouncilRejection : Bool) (repeatVote : Vote) :=
  dumaDisagreesWithCouncilRejection && validDumaDenominator repeatVote && twoThirds repeatVote
theorem rejectedLawRequiresReconsideration {may reconsider : Prop}
    (h : p4 false .rejected False may True reconsider) : may ∧ reconsider :=
  ⟨h.2.1 rfl, h.2.2 rfl trivial⟩
theorem rejectedLawCannotBeApproved {mandatory may after reconsider} :
    ¬ p4 mandatory .rejected True may after reconsider :=
  fun h => Bool.noConfusion (h.1.mpr trivial)
theorem exactOverrideBoundary :
    p5 true ⟨300,450,by decide,by decide⟩ = true ∧ p5 true ⟨299,450,by decide,by decide⟩ = false := by decide
theorem votesOfThosePresentCannotReplaceDumaTotal :
    p2 ⟨224,446,by decide,by decide⟩ none = false ∧ p2 ⟨226,450,by decide,by decide⟩ none = true := by decide
end A105

namespace A106
inductive Topic | federalBudget | federalTaxes | federalFees | financialRules | currencyRules | creditRules
  | customsRules | moneyIssue | treatyRatification | treatyDenunciation | stateBorderStatus | stateBorderProtection
  | war | peace | other deriving DecidableEq
-- Один закон может затрагивать несколько вопросов. Достаточно одного из перечня.
def requiresConsideration (topics : List Topic) := topics.any (· != .other)
def article (adoptedFederalLaw : Bool) (topics : List Topic) := adoptedFederalLaw && requiresConsideration topics
theorem noSilentApprovalOfBudget :
  A105.deemedApproved (article true [.other, .federalBudget]) .notConsideredIn14Days = false ∧
  A105.deemedApproved (article true [.other]) .notConsideredIn14Days = true := by decide
theorem budgetCannotBeDeemedApprovedBySilence :
    ¬ A105.p4 (article true [.federalBudget]) .notConsideredIn14Days True False False False :=
  fun h => Bool.noConfusion (h.1.mpr trivial)
end A106

-- Для принятого закона в момент наступления обязанности подписания. Дни запроса
-- считаются от начала соответствующего срока; результат суда — после запроса.
inductive CourtOutcome | pending | confirmed | notConfirmed deriving DecidableEq
inductive JudicialReview | none | requested (day : Nat) (court : CourtOutcome)
inductive PresidentialDuty | signWithinAndPromulgate (signatureDays : Nat)
  | signAndPromulgateWithin (days : Nat) | suspendSignatureClock
  | signWithinThreeDaysOfCourtDecision | returnUnsignedToDuma deriving DecidableEq
def afterReview (initialDays : Nat) (ordinary : PresidentialDuty) (review : JudicialReview) : PresidentialDuty :=
  match review with
  | .none => ordinary
  | .requested day court =>
    if day ≤ initialDays then
      match court with
      | .pending => .suspendSignatureClock
      | .confirmed => .signWithinThreeDaysOfCourtDecision
      | .notConfirmed => .returnUnsignedToDuma
    else ordinary

namespace A107
def p1 (adoptedFederalLaw : Prop) (mustSendToPresidentForSignatureAndPromulgationWithinDays : Nat → Prop) :=
  adoptedFederalLaw → mustSendToPresidentForSignatureAndPromulgationWithinDays 5
def p2 (ordinarySignatureAndPromulgationWithinDaysOfReceipt : Nat → Prop) :=
  ordinarySignatureAndPromulgationWithinDaysOfReceipt 14
def overrideVeto (sameText : Bool) (senators : CouncilVote) (deputies : Vote) :=
  sameText && validDumaDenominator deputies && twoThirds senators.tally && twoThirds deputies
def p3 (vetoDayAfterReceipt : Nat) (sameText : Bool) (senators : CouncilVote) (deputies : Vote)
    (bothChambersMustReconsiderUnderConstitution : Prop) (review : JudicialReview) (duty : PresidentialDuty → Prop) :=
  vetoDayAfterReceipt ≤ 14 → bothChambersMustReconsiderUnderConstitution ∧
    (overrideVeto sameText senators deputies = true → duty (afterReview 7 (.signWithinAndPromulgate 7) review))
theorem seventhDayRequestStopsClock : afterReview 7 (.signWithinAndPromulgate 7) (.requested 7 .pending) = .suspendSignatureClock ∧
    afterReview 7 (.signWithinAndPromulgate 7) (.requested 8 .pending) = .signWithinAndPromulgate 7 := by decide
end A107

namespace A108
def p1 (fklMayBeAdopted issueProvidedInConstitution : Prop) := fklMayBeAdopted → issueProvidedInConstitution
def adopted (senators : CouncilVote) (deputies : Vote) := validDumaDenominator deputies && threeQuarters senators.tally && twoThirds deputies
def p2 (senators : CouncilVote) (deputies : Vote) (review : JudicialReview) (duty : PresidentialDuty → Prop) :=
  adopted senators deputies = true → duty (afterReview 14 (.signAndPromulgateWithin 14) review)
theorem fkzNeedsBothChambers :
  adopted ⟨⟨0,2,by decide⟩,135,by decide⟩ ⟨300,450,by decide,by decide⟩ = true ∧
  adopted ⟨⟨0,2,by decide⟩,134,by decide⟩ ⟨300,450,by decide,by decide⟩ = false := by decide
end A108

namespace A109
inductive Ground | article111 | article112 | article117 | other deriving DecidableEq
def p2 (dissolved : Prop) (presidentMustScheduleElectionForFirstMeetingWithinMonths : Nat → Prop) :=
  dissolved → presidentMustScheduleElectionForFirstMeetingWithinMonths 4
def p3 (ground : Ground) (withinFirstYearAfterElection : Bool) :=
  ground == .article117 && withinFirstYearAfterElection
def p4 (dumaChargeAgainstPresidentPendingCouncilDecision : Bool) := dumaChargeAgainstPresidentPendingCouncilDecision
def p5 (martialLawNationwide emergencyNationwide inFinalSixMonthsOfPresidentialTerm : Bool) :=
  martialLawNationwide || emergencyNationwide || inFinalSixMonthsOfPresidentialTerm
-- Проверяем полномочие президента по этой статье при отсутствии иных внешних
-- препятствий (например, ст. 92.3 об исполняющем обязанности президента).
def p1 (ground : Ground) (qualifyingCaseOfNamedArticle : Prop)
    (withinFirstYear chargesPending nationwideMartial nationwideEmergency finalSixMonths : Bool)
    (powerUnderThisArticle : Prop) :=
  powerUnderThisArticle ↔ ground ≠ .other ∧ qualifyingCaseOfNamedArticle ∧
    p3 ground withinFirstYear = false ∧ p4 chargesPending = false ∧
    p5 nationwideMartial nationwideEmergency finalSixMonths = false
theorem qualifyingGroundConfersPower {power : Prop}
    (h : p1 .article111 True true false false false false power) : power :=
  h.mpr ⟨by decide, trivial, rfl, rfl, rfl⟩
theorem firstYearBarIsGroundSpecific :
  p3 .article117 true = true ∧ p3 .article111 true = false ∧ p3 .article112 true = false := by decide
end A109

end Constitution.Parliament
