/-! Конституция Российской Федерации, глава 2, статьи 33–48.
Определения выражают предусмотренные текстом права, обязанности и условия.
Предикаты с именами right/guaranteed/duty обозначают юридические позиции в
рассматриваемой ситуации. Квалификация фактов и содержание внешнего закона
задаются на входе. Импликация фиксирует одно направление нормы. -/
namespace Constitution.ChapterTwo

namespace A33
inductive Form | inPerson | individualSubmission | collectiveSubmission
inductive Recipient | stateBody | localGovernmentBody
def article {Person : Type} (citizen : Person → Prop) (mayPetition : Person → Form → Recipient → Prop) :=
  ∀ p, citizen p → ∀ f r, mayPetition p f r
theorem collectiveLocalPetition {P : Type} {citizen right} (h : @article P citizen right)
    {p} (hc : citizen p) : right p .collectiveSubmission .localGovernmentBody :=
  h p hc _ _
end A33

namespace A34
inductive Means | abilities | property
inductive ActivityKind | entrepreneurship | otherEconomicActivity
def p1 {Person : Type} (Activity : ActivityKind → Type)
    (lawful : (k : ActivityKind) → Activity k → Prop)
    (freeUseOfOwnMeans : Person → Means → (k : ActivityKind) → Activity k → Prop) :=
  ∀ p m k a, lawful k a → freeUseOfOwnMeans p m k a
-- Направленность, а не фактическое достижение результата. Перечислены
-- два самостоятельных порока экономической деятельности.
inductive Aim | monopolization | unfairCompetition
def p2 {ActivityCase : Type} (aim : ActivityCase → Aim → Prop) (prohibited : ActivityCase → Prop) :=
  ∀ a g, aim a g → prohibited a
theorem unfairCompetitionGround {C : Type} {aim bar} (h : @p2 C aim bar)
    {a} (hg : aim a .unfairCompetition) : bar a := h a _ hg
end A34

namespace A35
def p1 (privatePropertyRightProtectedByLaw : Prop) := privatePropertyRightProtectedByLaw
inductive Power | own | possess | use | dispose
inductive Mode | alone | jointlyWithOthers
def p2 {Person : Type} (right : Person → Power → Mode → Prop) := ∀ p k m, right p k m
-- Входы описывают предполагаемое лишение конкретного лица его имущества.
-- При принудительном отчуждении для госнужд добавляются условия возмещения.
structure Deprivation where
  courtDecision : Bool
  forcedForStateNeeds : Bool
  compensationInAdvance : Bool
  compensationEquivalent : Bool
-- true означает выполнение необходимых условий этой части.
def p3 (d : Deprivation) : Bool :=
  d.courtDecision && (!d.forcedForStateNeeds || (d.compensationInAdvance && d.compensationEquivalent))
def p4 (rightToInheritGuaranteed : Prop) := rightToInheritGuaranteed
theorem priorEquivalentCompensationBoundary :
    p3 ⟨true, true, true, true⟩ = true ∧ p3 ⟨true, true, false, true⟩ = false ∧
    p3 ⟨true, true, true, false⟩ = false ∧ p3 ⟨false, true, true, true⟩ = false := by decide
end A35

namespace A36
inductive Holder | citizen | associationOfCitizens
def p1 (rightToPrivateLand : Holder → Prop) := ∀ h, rightToPrivateLand h
inductive Resource | land | otherNaturalResource
inductive Power | possess | use | dispose
-- Квалификация касается конкретного способа осуществления прав собственника.
def p2 {Case : Type} (owner : Case → Resource → Prop)
    (environmentalDamage infringementOfOthersRightsOrLegitimateInterests : Case → Power → Prop)
    (freeExercise : Case → Resource → Power → Prop) :=
  ∀ c r k, owner c r → ¬ environmentalDamage c k →
    ¬ infringementOfOthersRightsOrLegitimateInterests c k → freeExercise c r k
def p3 (conditionsBasedOnFederalLaw procedureBasedOnFederalLaw : Prop) :=
  conditionsBasedOnFederalLaw ∧ procedureBasedOnFederalLaw
theorem environmentalConditionMatters :
    p2 (fun (_ : Unit) _ => True) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ => False) :=
  fun _ _ _ _ noDamage _ => noDamage trivial
end A36

namespace A37
inductive Choice | disposeOfAbilityToWork | kindOfActivity | profession
def p1 {Person : Type} (labourIsFree : Prop) (rightToChooseFreely : Person → Choice → Prop) :=
  labourIsFree ∧ ∀ p c, rightToChooseFreely p c
def p2 (forcedLabourProhibited : Prop) := forcedLabourProhibited
inductive WorkRight
  | safeConditions | hygienicConditions | nondiscriminatoryPay
  | payAtLeastFederalStatutoryMinimum | unemploymentProtection
def p3 {Person : Type} (right : Person → WorkRight → Prop) := ∀ p r, right p r
inductive Dispute | individual | collective
def p4 (rightToDisputeUsingFederalStatutoryMeans : Dispute → Prop)
    (rightToStrikeAsFederalStatutoryDisputeResolutionMethod : Prop) :=
  (∀ d, rightToDisputeUsingFederalStatutoryMeans d) ∧ rightToStrikeAsFederalStatutoryDisputeResolutionMethod
inductive Guarantee | statutoryWorkingTime | daysOff | publicHolidays | paidAnnualLeave
def p5 {Person : Type} (rightToRest employedUnderLabourContract : Person → Prop)
    (federalStatutoryGuarantee : Person → Guarantee → Prop) :=
  (∀ p, rightToRest p) ∧ ∀ p, employedUnderLabourContract p → ∀ g, federalStatutoryGuarantee p g
theorem contractedEmployeeHasPaidLeave {P : Type} {rest contracted guarantee}
    (h : @p5 P rest contracted guarantee) {p} (hp : contracted p) : guarantee p .paidAnnualLeave :=
  h.2 p hp _
end A37

namespace A38
inductive Protected | motherhood | childhood | family
def p1 (protectedByState : Protected → Prop) := ∀ x, protectedByState x
inductive ParentalAct | care | upbringing
-- Parent — родители одного ребёнка. Равенство распространяется на обе позиции.
def p2 {Parent : Type} (right duty : Parent → ParentalAct → Prop)
    (equalParentalPosition : Parent → Parent → ParentalAct → Prop) :=
  (∀ p a, right p a ∧ duty p a) ∧ ∀ p q a, equalParentalPosition p q a
-- Вход — ребёнок и его родитель. true означает возникновение обязанности по ч. 3.
def p3 (ageInCompletedYears : Nat) (childAbleToWork parentUnableToWork : Bool) : Bool :=
  decide (18 ≤ ageInCompletedYears) && childAbleToWork && parentUnableToWork
theorem careAtEighteenthBirthday :
    p3 17 true true = false ∧ p3 18 true true = true ∧
    p3 18 false true = false ∧ p3 18 true false = false := by decide
end A38

namespace A39
inductive Ground (OtherProvidedByLaw : Type)
  | age | illness | disability | lossOfBreadwinner | raisingChildren | other (g : OtherProvidedByLaw)
def p1 {Person OtherProvidedByLaw : Type} (applies guaranteedSocialSecurity :
    Person → Ground OtherProvidedByLaw → Prop) :=
  ∀ p g, applies p g → guaranteedSocialSecurity p g
inductive Payment | statePensions | socialBenefits
def p2 (establishedByLaw : Payment → Prop) := ∀ b, establishedByLaw b
inductive Initiative | voluntarySocialInsurance | additionalSocialSecurity | charity
def p3 (encouraged : Initiative → Prop) := ∀ i, encouraged i
theorem lossOfBreadwinnerCovered {P Other : Type} {applies security}
    (h : @p1 P Other applies security) {p} (hp : applies p .lossOfBreadwinner) :
    security p .lossOfBreadwinner := h p _ hp
end A39

namespace A40
def p1 {Person : Type} (rightToHousing arbitraryDeprivationBarred : Person → Prop) :=
  ∀ p, rightToHousing p ∧ arbitraryDeprivationBarred p
inductive Authority | stateBody | localGovernmentBody
def p2 (encouragesConstruction createsConditionsForHousingRight : Authority → Prop) :=
  ∀ a, encouragesConstruction a ∧ createsConditionsForHousingRight a
inductive Price | free | affordable
inductive Fund | state | municipal | otherHousingFund
-- Гражданин нуждается в жилье и является малоимущим либо входит в иную
-- указанную законом категорию. Фонд и способ оплаты — допустимые альтернативы.
def p3 {Person : Type} (citizen needsHousing lowIncome otherCategoryByLaw : Person → Prop)
    (entitledUnderStatutoryNorms : Person → Price → Fund → Prop) :=
  ∀ p, citizen p → needsHousing p → (lowIncome p ∨ otherCategoryByLaw p) →
    ∃ price fund, entitledUnderStatutoryNorms p price fund
theorem needAloneInsufficient :
    @p3 Unit (fun _ => True) (fun _ => True) (fun _ => False) (fun _ => False)
      (fun _ _ _ => False) := by
  intro _ _ _ h
  exact h.elim False.elim False.elim
end A40

namespace A41
inductive PublicInstitution | state | municipal
inductive Financing | correspondingBudget | insuranceContributions | otherReceipts
def p1 {Person : Type} (healthProtection medicalCare citizen : Person → Prop)
    (freeCare : Person → PublicInstitution → Prop) (financingSource : Financing → Prop) :=
  (∀ p, healthProtection p ∧ medicalCare p) ∧
  (∀ p, citizen p → ∀ i, freeCare p i) ∧ ∀ f, financingSource f
inductive System | state | municipal | privateSystem
inductive Promotion | humanHealth | physicalCulture | sport | ecologicalWelfare | sanitaryEpidemiologicalWelfare
def p2 (federalHealthProtectionAndPromotionProgramsFunded : Prop) (developmentMeasures : System → Prop)
    (activityEncouraged : Promotion → Prop) :=
  federalHealthProtectionAndPromotionProgramsFunded ∧ (∀ s, developmentMeasures s) ∧ ∀ a, activityEncouraged a
def p3 {Case : Type} (officialConcealedFactsOrCircumstances threatToHumanLifeAndHealth
    liabilityUnderFederalLaw : Case → Prop) :=
  ∀ c, officialConcealedFactsOrCircumstances c → threatToHumanLifeAndHealth c → liabilityUnderFederalLaw c
theorem municipalCareFreeForCitizen {P : Type} {health care citizen free funds}
    (h : @p1 P health care citizen free funds) {p} (hc : citizen p) : free p .municipal :=
  h.2.1 p hc _
end A41

namespace A42
inductive Harm | ownHealth | ownProperty
def article {Person : Type} (favourableEnvironment reliableInformationAboutItsState : Person → Prop)
    (damageCausedByEnvironmentalOffence rightToCompensation : Person → Harm → Prop) :=
  (∀ p, favourableEnvironment p ∧ reliableInformationAboutItsState p) ∧
  ∀ p h, damageCausedByEnvironmentalOffence p h → rightToCompensation p h
theorem ownPropertyDamageCovered {P : Type} {environment information damage right}
    (h : @article P environment information damage right) {p} (hd : damage p .ownProperty) :
    right p .ownProperty := h.2 p _ hd
end A42

namespace A43
def p1 {Person : Type} (rightToEducation : Person → Prop) := ∀ p, rightToEducation p
inductive Level | preschool | basicGeneral | secondaryVocational
inductive Venue | stateEducationalInstitution | municipalEducationalInstitution | enterprise
def p2 (universallyAccessible freeOfCharge : Level → Venue → Prop) :=
  ∀ l v, universallyAccessible l v ∧ freeOfCharge l v
-- Гарантируется возможность конкурсного получения бесплатного высшего образования.
def p3 {Person : Type} (rightToFreeHigherEducationOnCompetitiveBasis : Person → Venue → Prop) :=
  ∀ p v, rightToFreeHigherEducationOnCompetitiveBasis p v
inductive Carer | parent | substituteForParent
def p4 (basicGeneralCompulsory : Prop) (mustEnsureChildReceivesBasicGeneral : Carer → Prop) :=
  basicGeneralCompulsory ∧ ∀ c, mustEnsureChildReceivesBasicGeneral c
def p5 (rfSetsFederalStateEducationStandards rfSupportsDifferentEducationForms rfSupportsSelfEducation : Prop) :=
  rfSetsFederalStateEducationStandards ∧ rfSupportsDifferentEducationForms ∧ rfSupportsSelfEducation
theorem vocationalAtEnterpriseFree {accessible free} (h : p2 accessible free) :
    free .secondaryVocational .enterprise := (h _ _).2
end A43

namespace A44
inductive Freedom (OtherCreativeKind : Type)
  | literary | artistic | scientific | technical | otherCreativity (kind : OtherCreativeKind) | teaching
def p1 {Person OtherCreativeKind : Type} (freedomGuaranteed : Person → Freedom OtherCreativeKind → Prop)
    (intellectualPropertyProtectedByLaw : Prop) :=
  (∀ p f, freedomGuaranteed p f) ∧ intellectualPropertyProtectedByLaw
inductive CulturalRight | participateInCulturalLife | useCulturalInstitutions | accessCulturalValues
def p2 {Person : Type} (right : Person → CulturalRight → Prop) := ∀ p r, right p r
inductive Duty | preserveHistoricalAndCulturalHeritage | safeguardHistoricalAndCulturalMonuments
def p3 {Person : Type} (obliged : Person → Duty → Prop) := ∀ p d, obliged p d
theorem teachingIsGuaranteed {P Other : Type} {guarantee protection}
    (h : @p1 P Other guarantee protection) (p : P) : guarantee p .teaching := h.1 p _
end A44

namespace A45
def p1 (stateProtectionOfHumanAndCivilRightsAndFreedomsGuaranteedInRF : Prop) :=
  stateProtectionOfHumanAndCivilRightsAndFreedomsGuaranteedInRF
def p2 {Person Method : Type} (prohibitedByLaw : Method → Prop)
    (mayDefendOwnRightsAndFreedoms : Person → Method → Prop) :=
  ∀ p m, ¬ prohibitedByLaw m → mayDefendOwnRightsAndFreedoms p m
theorem lawfulSelfProtection {P M : Type} {bar right} (h : @p2 P M bar right)
    (p : P) (m : M) (lawful : ¬ bar m) : right p m := h p m lawful
end A45

namespace A46
def p1 {Person : Type} (judicialProtectionOfOwnRightsAndFreedoms : Person → Prop) :=
  ∀ p, judicialProtectionOfOwnRightsAndFreedoms p
inductive ReviewedBody | stateBody | localGovernmentBody | publicAssociation | official
inductive Conduct | decision | action | omission
def p2 (mayChallengeInCourt : ReviewedBody → Conduct → Prop) := ∀ b c, mayChallengeInCourt b c
def p3 {Petition : Type} (pursuantToRussianTreaty allAvailableDomesticRemediesExhausted
    rightToPetitionInterstateRightsBody : Petition → Prop) :=
  ∀ p, pursuantToRussianTreaty p → allAvailableDomesticRemediesExhausted p → rightToPetitionInterstateRightsBody p
theorem omissionOfAssociationReviewable {right} (h : p2 right) : right .publicAssociation .omission := h _ _
end A46

namespace A47
def p1 {Case : Type} (rightToStatutoryCourt rightToStatutoryJudge : Case → Prop) :=
  ∀ c, rightToStatutoryCourt c ∧ rightToStatutoryJudge c
def p2 {Case : Type} (criminallyAccused caseProvidedByFederalLaw rightToJury : Case → Prop) :=
  ∀ c, criminallyAccused c → caseProvidedByFederalLaw c → rightToJury c
theorem juryScopeLeftOpenOutsideStatute :
    @p2 Unit (fun _ => True) (fun _ => False) (fun _ => False) :=
  fun _ _ h => h.elim
end A47

namespace A48
def p1 {Person Case : Type} (rightToQualifiedLegalAssistance : Person → Prop)
    (caseProvidedByLaw freeQualifiedLegalAssistance : Person → Case → Prop) :=
  (∀ p, rightToQualifiedLegalAssistance p) ∧ ∀ p c, caseProvidedByLaw p c → freeQualifiedLegalAssistance p c
inductive Status | detained | remandedInCustody | accusedOfCrime
-- Время условное и монотонное в пределах дела. Событие выбирается именно
-- для данного статуса: задержание, заключение под стражу, предъявление обвинения.
def p2 {Case : Type} (inStatus : Case → Status → Nat → Prop)
    (eventTime : Case → Status → Nat) (mayUseDefenceLawyer : Case → Nat → Prop) :=
  ∀ c s t, inStatus c s t → eventTime c s ≤ t → mayUseDefenceLawyer c t
theorem counselAtMomentOfCharge {C : Type} {status event right} (h : @p2 C status event right)
    (c : C) (hc : status c .accusedOfCrime (event c .accusedOfCrime)) :
    right c (event c .accusedOfCrime) := h c _ _ hc (Nat.le_refl _)
end A48

end Constitution.ChapterTwo
