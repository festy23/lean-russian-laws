/-! Глава 3 российской Конституции по снимку от 06.10.2022.
Состав субъектов отражает перечень в данном тексте. Правоприменительные факты задаются вызывающим кодом. -/
namespace Constitution.Federation

inductive SubjectKind where
  | republic | krai | oblast | federalCity | autonomousOblast | autonomousOkrug
  deriving DecidableEq, Repr

namespace A65
/-- Названия по редакции источника, без редакционных маркеров сносок. -/
def listed : SubjectKind → List String
  | .republic => [
    "Республика Адыгея (Адыгея)", "Республика Алтай", "Республика Башкортостан",
    "Республика Бурятия", "Республика Дагестан", "Донецкая Народная Республика",
    "Республика Ингушетия", "Кабардино-Балкарская Республика", "Республика Калмыкия",
    "Карачаево-Черкесская Республика", "Республика Карелия", "Республика Коми",
    "Республика Крым", "Луганская Народная Республика", "Республика Марий Эл",
    "Республика Мордовия", "Республика Саха (Якутия)", "Республика Северная Осетия - Алания",
    "Республика Татарстан (Татарстан)", "Республика Тыва", "Удмуртская Республика",
    "Республика Хакасия", "Чеченская Республика", "Чувашская Республика - Чувашия"]
  | .krai => [
    "Алтайский край", "Забайкальский край", "Камчатский край",
    "Краснодарский край", "Красноярский край", "Пермский край",
    "Приморский край", "Ставропольский край", "Хабаровский край"]
  | .oblast => [
    "Амурская область", "Архангельская область", "Астраханская область",
    "Белгородская область", "Брянская область", "Владимирская область",
    "Волгоградская область", "Вологодская область", "Воронежская область",
    "Запорожская область", "Ивановская область", "Иркутская область",
    "Калининградская область", "Калужская область", "Кемеровская область - Кузбасс",
    "Кировская область", "Костромская область", "Курганская область",
    "Курская область", "Ленинградская область", "Липецкая область",
    "Магаданская область", "Московская область", "Мурманская область",
    "Нижегородская область", "Новгородская область", "Новосибирская область",
    "Омская область", "Оренбургская область", "Орловская область",
    "Пензенская область", "Псковская область", "Ростовская область",
    "Рязанская область", "Самарская область", "Саратовская область",
    "Сахалинская область", "Свердловская область", "Смоленская область",
    "Тамбовская область", "Тверская область", "Томская область",
    "Тульская область", "Тюменская область", "Ульяновская область",
    "Херсонская область", "Челябинская область", "Ярославская область"]
  | .federalCity => [
    "Москва", "Санкт-Петербург", "Севастополь"]
  | .autonomousOblast => [
    "Еврейская автономная область"]
  | .autonomousOkrug => [
    "Ненецкий автономный округ", "Ханты-Мансийский автономный округ - Югра", "Чукотский автономный округ",
    "Ямало-Ненецкий автономный округ"]
def p1 (kind : SubjectKind) (name : String) : Prop := name ∈ listed kind
inductive Change | admission | formation
/-- Проверка конкретного принятия или образования. Оба факта относятся
к порядку для данного вида изменения и к одному рассматриваемому событию. -/
def p2 (change : Change) (procedureSetByFKZ followedThatProcedure : Change → Prop) : Prop :=
  procedureSetByFKZ change ∧ followedThatProcedure change
theorem admissionRequiresCompliance :
    p2 .admission (fun _ => True) (fun _ => True) ∧
    ¬ p2 .admission (fun _ => True) (fun _ => False) :=
  ⟨⟨trivial, trivial⟩, fun h => h.2⟩
theorem snapshotSizes :
    [SubjectKind.republic, .krai, .oblast, .federalCity, .autonomousOblast, .autonomousOkrug].map
      (fun k => (listed k).length) = [24, 9, 48, 3, 1, 4] := by decide
theorem autonomousOblastListed : p1 .autonomousOblast "Еврейская автономная область" :=
  List.Mem.head _
end A65

namespace A66
def p1 (byFederalConstitution byRepublicConstitution : Prop) := byFederalConstitution ∧ byRepublicConstitution
def p2 (kind : SubjectKind) (byFederalConstitution bySubjectCharter charterAdoptedByItsLegislature : Prop) :=
  kind ≠ .republic → byFederalConstitution ∧ bySubjectCharter ∧ charterAdoptedByItsLegislature
def p3 (kind : SubjectKind) (legislativeSubmission executiveSubmission mayAdoptFederalLawOnSubject : Prop) :=
  (kind = .autonomousOblast ∨ kind = .autonomousOkrug) →
  legislativeSubmission → executiveSubmission → mayAdoptFederalLawOnSubject
def p4 (okrugWithinKraiOrOblast mayRegulateByFederalLaw mayRegulateByAgreementOfTheirAuthorities : Prop) :=
  okrugWithinKraiOrOblast → mayRegulateByFederalLaw ∧ mayRegulateByAgreementOfTheirAuthorities
def p5 (statusChangePermitted federationConsents subjectConsents conformsToFKZ : Prop) :=
  statusChangePermitted → federationConsents ∧ subjectConsents ∧ conformsToFKZ
theorem subjectConsentRequired {change rf region law} (h : p5 change rf region law) (c : change) : region := (h c).2.1
end A66

namespace A67
inductive Territory | subjectTerritories | internalWaters | territorialSea | airspaceAboveThem
def p1 (isPart : Territory → Prop) (federalTerritoryCreated underFederalLaw
    mayCreateUnderFederalLaw publicPowerSetBySameLaw : Prop) :=
  (∀ t, isPart t) ∧ mayCreateUnderFederalLaw ∧
  (federalTerritoryCreated → underFederalLaw ∧ publicPowerSetBySameLaw)
inductive MaritimeZone | continentalShelf | exclusiveEconomicZone
def p2 (sovereignRights jurisdiction : MaritimeZone → Prop)
    (procedureByFederalLawAndInternationalNorms : Prop) :=
  (∀ z, sovereignRights z ∧ jurisdiction z) ∧ procedureByFederalLawAndInternationalNorms
inductive Operation | delimitation | demarcation | redemarcation | other deriving DecidableEq
structure Action where
  aimedAtAlienatingTerritory : Bool
  operation : Operation
  borderWithAdjacentState : Bool
def excludedBoundaryOperation (a : Action) : Bool := a.borderWithAdjacentState && a.operation != .other
def prohibitedAction (a : Action) := a.aimedAtAlienatingTerritory && !excludedBoundaryOperation a
def p2_1 (sovereigntyProtected integrityProtected : Prop)
    (actionBarred callsToThatActionBarred : Action → Prop) :=
  sovereigntyProtected ∧ integrityProtected ∧
  ∀ a, prohibitedAction a = true → actionBarred a ∧ callsToThatActionBarred a
def p3 (changePermitted consentFirst consentSecond : Prop) := changePermitted → consentFirst ∧ consentSecond
theorem bothSubjectsMustConsent : ¬ p3 True True False :=
  fun h => (h trivial).2
theorem boundaryException : prohibitedAction ⟨true,.demarcation,true⟩ = false ∧
    prohibitedAction ⟨true,.demarcation,false⟩ = true ∧ prohibitedAction ⟨true,.other,true⟩ = true := by decide
end A67

namespace A67_1
inductive Succession | onNationalTerritory | membershipInternationalOrganizations | membershipTheirBodies
  | treatyParticipation | treatyObligationsAbroad | treatyAssetsAbroad
def p1 (rfSucceedsUSSR : Succession → Prop) := ∀ scope, rfSucceedsUSSR scope
def p2 (unitedByMillennialHistory preservesAncestorsMemoryIdealsAndFaithInGod
    maintainsStateContinuity recognizesHistoricallyFormedUnity : Prop) :=
  unitedByMillennialHistory ∧ preservesAncestorsMemoryIdealsAndFaithInGod ∧
  maintainsStateContinuity ∧ recognizesHistoricallyFormedUnity
def p3 (honoursDefenders protectsHistoricalTruth diminishingPeoplesDeedForbidden : Prop) :=
  honoursDefenders ∧ protectsHistoricalTruth ∧ diminishingPeoplesDeedForbidden
inductive ChildGoal | spiritual | moral | intellectual | physical | patriotism | citizenship | respectForElders
def p4 {Child : Type} (childrenHighestPolicyPriority familyUpbringingPriority : Prop)
    (createsConditions : ChildGoal → Prop) (withoutCare stateAssumesParentalDuties : Child → Prop) :=
  childrenHighestPolicyPriority ∧ (∀ g, createsConditions g) ∧ familyUpbringingPriority ∧
  ∀ c, withoutCare c → stateAssumesParentalDuties c
theorem withoutCareTriggersDuty {C : Type} {a b goals} {without duty : C → Prop}
    (h : p4 a b goals without duty) (c : C) (hc : without c) : duty c := h.2.2.2 c hc
end A67_1

namespace A68
def p1 (russianOfficialThroughoutRF languageOfStateFormingPeopleInUnionOfEqualPeoples : Prop) :=
  russianOfficialThroughoutRF ∧ languageOfStateFormingPeopleInUnionOfEqualPeoples
inductive Venue | publicAuthority | localGovernment | stateInstitution
def p2 {Language : Type} (republicMaySetOfficialLanguages : Prop)
    (republicOfficial : Language → Prop) (usedAlongsideRussian : Language → Venue → Prop) :=
  republicMaySetOfficialLanguages ∧ ∀ l, republicOfficial l → ∀ v, usedAlongsideRussian l v
def p3 {People : Type} (rightPreserveNativeLanguage conditionsForStudy conditionsForDevelopment : People → Prop) :=
  ∀ p, rightPreserveNativeLanguage p ∧ conditionsForStudy p ∧ conditionsForDevelopment p
def p4 (uniqueHeritageOfMultinationalPeople cultureStateSupported cultureStateProtected : Prop) :=
  uniqueHeritageOfMultinationalPeople ∧ cultureStateSupported ∧ cultureStateProtected
theorem municipalUse {L : Type} {may official} {alongside : L → Venue → Prop}
    (h : p2 may official alongside) (l : L) (hl : official l) : alongside l .localGovernment := h.2 l hl _
end A68

namespace A69
def p1 (indigenousMinorityRightsGuaranteedUnderGenerallyRecognizedPrinciplesAndNorms
    guaranteedUnderRFTreaties : Prop) :=
  indigenousMinorityRightsGuaranteedUnderGenerallyRecognizedPrinciplesAndNorms ∧ guaranteedUnderRFTreaties
inductive Group | people | ethnicCommunity
def p2 (identityProtected : Group → Prop) (ethnoculturalDiversityPreserved linguisticDiversityPreserved : Prop) :=
  (∀ g, identityProtected g) ∧ ethnoculturalDiversityPreserved ∧ linguisticDiversityPreserved
inductive Support | exercisingRights | protectingInterests | maintainingCommonRussianCulturalIdentity
def p3 {Person : Type} (compatriotAbroad : Person → Prop) (rfSupports : Person → Support → Prop) :=
  ∀ p, compatriotAbroad p → ∀ aim, rfSupports p aim
theorem compatriotInterest {P : Type} {abroad} {support : P → Support → Prop}
    (h : p3 abroad support) (p : P) (hp : abroad p) : support p .protectingInterests := h p hp _
end A69

namespace A70
inductive Symbol | flag | coatOfArms | anthem
inductive Aspect | establishment | description | officialUseProcedure
def p1 (setByFederalConstitutionalLaw : Symbol → Aspect → Prop) := ∀ s a, setByFederalConstitutionalLaw s a
def p2 (capital : String) (capitalStatusByFederalLaw maySeatParticularFederalBodiesInOtherCitySetByFKZ : Prop) :=
  capital = "Москва" ∧ capitalStatusByFederalLaw ∧ maySeatParticularFederalBodiesInOtherCitySetByFKZ
theorem flagUseByFKZ {sets} (h : p1 sets) : sets .flag .officialUseProcedure := h _ _
end A70

namespace A71
/-- Юридически квалифицированная тема; названия относятся к области и действию соответствующего пункта снимка. -/
inductive Matter where
  -- пункт а
  | adoptConstitution
  | amendConstitution
  | adoptFederalLaws
  | amendFederalLaws
  | overseeConstitutionAndFederalLawCompliance
  -- пункт б
  | federalStructure
  | nationalTerritory
  -- пункт в
  | regulateHumanAndCivilRights
  | protectHumanAndCivilRights
  | citizenship
  | regulateNationalMinorityRights
  | protectNationalMinorityRights
  -- пункт г
  | organizePublicPower
  | setFederalLegislativeExecutiveJudicialSystem
  | determineTheirOrganizationAndOperation
  | formFederalStateBodies
  -- пункт д
  | federalStateProperty
  | manageFederalProperty
  -- пункт е
  | federalPolicyFoundationsAndProgramsForStateDevelopment
  | federalPolicyFoundationsAndProgramsForEconomicDevelopment
  | federalPolicyFoundationsAndProgramsForEnvironmentalDevelopment
  | federalPolicyFoundationsAndProgramsForScientificAndTechnologicalDevelopment
  | federalPolicyFoundationsAndProgramsForSocialDevelopment
  | federalPolicyFoundationsAndProgramsForCulturalDevelopment
  | federalPolicyFoundationsAndProgramsForNationalDevelopment
  | unifiedLegalFoundationsHealthcare
  | unifiedLegalFoundationsUpbringingAndEducationIncludingLifelongLearning
  -- пункт ж
  | legalFoundationsOfSingleMarket
  | financialRegulation
  | currencyRegulation
  | creditRegulation
  | customsRegulation
  | moneyIssuance
  | pricePolicyFoundations
  | federalEconomicServicesIncludingFederalBanks
  -- пункт з
  | federalBudget
  | federalTaxesAndFees
  | federalRegionalDevelopmentFunds
  -- пункт и
  | federalEnergySystems
  | nuclearEnergy
  | fissileMaterials
  | federalTransportAndRoutes
  | federalInformation
  | federalInformationTechnologiesAndCommunications
  | spaceActivity
  -- пункт к
  | foreignPolicy
  | internationalRelations
  | internationalTreaties
  | warAndPeace
  -- пункт л
  | externalEconomicRelationsOfRF
  -- пункт м
  | defenceAndSecurity
  | defenceProduction
  | rulesForSaleAndPurchaseOfArmsAmmunitionMilitaryEquipmentAndProperty
  | productionOfToxicAndNarcoticSubstancesAndRulesOfUse
  | securityOfPersonSocietyAndStateInInformationTechnologyAndDigitalDataCirculation
  -- пункт н
  | statusAndProtectionOfBorder
  | statusAndProtectionOfTerritorialSea
  | statusAndProtectionOfAirspace
  | statusAndProtectionOfExclusiveEconomicZone
  | statusAndProtectionOfContinentalShelf
  -- пункт о
  | judicialOrganization
  | prosecutionService
  | criminalLaw
  | penalEnforcementLaw
  | amnestyAndPardon
  | civilLaw
  | proceduralLaw
  | intellectualPropertyRegulation
  -- пункт п
  | federalConflictOfLaws
  -- пункт р
  | metrology
  | standards
  | referenceStandards
  | metricSystem
  | timekeeping
  | geodesyAndCartography
  | geographicalNames
  | meteorology
  | officialStatistics
  | officialAccounting
  -- пункт с
  | stateAwards
  | honoraryTitles
  -- пункт т
  | federalCivilService
  | restrictionsForStateAndMunicipalOfficeAndService
  | officeAndServiceRestrictionsConcerningForeignCitizenshipOrPermanentResidenceDocuments
  | officeAndServiceRestrictionsConcerningForeignBankAccountsCashAndValuablesAbroad
  deriving DecidableEq, Repr

def sourcePoint : Matter → String
  | .adoptConstitution
  | .amendConstitution
  | .adoptFederalLaws
  | .amendFederalLaws
  | .overseeConstitutionAndFederalLawCompliance => "а"
  | .federalStructure
  | .nationalTerritory => "б"
  | .regulateHumanAndCivilRights
  | .protectHumanAndCivilRights
  | .citizenship
  | .regulateNationalMinorityRights
  | .protectNationalMinorityRights => "в"
  | .organizePublicPower
  | .setFederalLegislativeExecutiveJudicialSystem
  | .determineTheirOrganizationAndOperation
  | .formFederalStateBodies => "г"
  | .federalStateProperty
  | .manageFederalProperty => "д"
  | .federalPolicyFoundationsAndProgramsForStateDevelopment
  | .federalPolicyFoundationsAndProgramsForEconomicDevelopment
  | .federalPolicyFoundationsAndProgramsForEnvironmentalDevelopment
  | .federalPolicyFoundationsAndProgramsForScientificAndTechnologicalDevelopment
  | .federalPolicyFoundationsAndProgramsForSocialDevelopment
  | .federalPolicyFoundationsAndProgramsForCulturalDevelopment
  | .federalPolicyFoundationsAndProgramsForNationalDevelopment
  | .unifiedLegalFoundationsHealthcare
  | .unifiedLegalFoundationsUpbringingAndEducationIncludingLifelongLearning => "е"
  | .legalFoundationsOfSingleMarket
  | .financialRegulation
  | .currencyRegulation
  | .creditRegulation
  | .customsRegulation
  | .moneyIssuance
  | .pricePolicyFoundations
  | .federalEconomicServicesIncludingFederalBanks => "ж"
  | .federalBudget
  | .federalTaxesAndFees
  | .federalRegionalDevelopmentFunds => "з"
  | .federalEnergySystems
  | .nuclearEnergy
  | .fissileMaterials
  | .federalTransportAndRoutes
  | .federalInformation
  | .federalInformationTechnologiesAndCommunications
  | .spaceActivity => "и"
  | .foreignPolicy
  | .internationalRelations
  | .internationalTreaties
  | .warAndPeace => "к"
  | .externalEconomicRelationsOfRF => "л"
  | .defenceAndSecurity
  | .defenceProduction
  | .rulesForSaleAndPurchaseOfArmsAmmunitionMilitaryEquipmentAndProperty
  | .productionOfToxicAndNarcoticSubstancesAndRulesOfUse
  | .securityOfPersonSocietyAndStateInInformationTechnologyAndDigitalDataCirculation => "м"
  | .statusAndProtectionOfBorder
  | .statusAndProtectionOfTerritorialSea
  | .statusAndProtectionOfAirspace
  | .statusAndProtectionOfExclusiveEconomicZone
  | .statusAndProtectionOfContinentalShelf => "н"
  | .judicialOrganization
  | .prosecutionService
  | .criminalLaw
  | .penalEnforcementLaw
  | .amnestyAndPardon
  | .civilLaw
  | .proceduralLaw
  | .intellectualPropertyRegulation => "о"
  | .federalConflictOfLaws => "п"
  | .metrology
  | .standards
  | .referenceStandards
  | .metricSystem
  | .timekeeping
  | .geodesyAndCartography
  | .geographicalNames
  | .meteorology
  | .officialStatistics
  | .officialAccounting => "р"
  | .stateAwards
  | .honoraryTitles => "с"
  | .federalCivilService
  | .restrictionsForStateAndMunicipalOfficeAndService
  | .officeAndServiceRestrictionsConcerningForeignCitizenshipOrPermanentResidenceDocuments
  | .officeAndServiceRestrictionsConcerningForeignBankAccountsCashAndValuablesAbroad => "т"
def «point_а» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "а" → underFederalJurisdiction m
def «point_б» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "б" → underFederalJurisdiction m
def «point_в» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "в" → underFederalJurisdiction m
def «point_г» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "г" → underFederalJurisdiction m
def «point_д» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "д" → underFederalJurisdiction m
def «point_е» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "е" → underFederalJurisdiction m
def «point_ж» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "ж" → underFederalJurisdiction m
def «point_з» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "з" → underFederalJurisdiction m
def «point_и» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "и" → underFederalJurisdiction m
def «point_к» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "к" → underFederalJurisdiction m
def «point_л» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "л" → underFederalJurisdiction m
def «point_м» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "м" → underFederalJurisdiction m
def «point_н» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "н" → underFederalJurisdiction m
def «point_о» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "о" → underFederalJurisdiction m
def «point_п» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "п" → underFederalJurisdiction m
def «point_р» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "р" → underFederalJurisdiction m
def «point_с» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "с" → underFederalJurisdiction m
def «point_т» (underFederalJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "т" → underFederalJurisdiction m
def article (underFederalJurisdiction : Matter → Prop) : Prop := ∀ m, underFederalJurisdiction m
/-- Самостоятельная региональная программа развития не принадлежит этому
перечню только по факту наличия соответствующей сферы развития. -/
inductive DevelopmentArea | state | economic | environmental | scienceAndTechnology | social | cultural | national
inductive DevelopmentActivity | setFederalPolicyFoundations | federalProgram | ownRegionalProgram
def coveredByDevelopmentClause (_ : DevelopmentArea) : DevelopmentActivity → Bool
  | .setFederalPolicyFoundations | .federalProgram => true
  | .ownRegionalProgram => false
theorem federalAndRegionalProgramsDiffer : coveredByDevelopmentClause .economic .federalProgram = true ∧
    coveredByDevelopmentClause .economic .ownRegionalProgram = false := by decide
theorem interstateTreatiesFederal {f} (h : article f) : f .internationalTreaties := h _
end A71

namespace A72
/-- Юридически квалифицированная тема; названия относятся к области и действию соответствующего пункта снимка. -/
inductive Matter where
  -- пункт а
  | conformityOfRepublicConstitutionsAndLawsToRFConstitutionAndFederalLaws
  | conformityOfOtherSubjectsChartersLawsAndRegulationsToRFConstitutionAndFederalLaws
  -- пункт б
  | protectHumanAndCivilRights
  | protectNationalMinorityRights
  | legality
  | lawAndOrder
  | publicSafety
  | borderZoneRegime
  -- пункт в
  | possessionUseAndDispositionOfLand
  | possessionUseAndDispositionOfSubsoil
  | possessionUseAndDispositionOfWaters
  | possessionUseAndDispositionOfOtherResources
  -- пункт г
  | demarcationOfStateProperty
  -- пункт д
  | naturalResourceUse
  | agriculture
  | environmentalProtection
  | ecologicalSafety
  | speciallyProtectedNaturalAreas
  | protectionOfMonumentsOfHistoryAndCulture
  -- пункт е
  | generalUpbringing
  | generalEducation
  | generalScience
  | generalCulture
  | generalPhysicalCultureAndSport
  | generalYouthPolicy
  -- пункт ж
  | healthcareCoordinationIncludingAccessibleQualityMedicalCare
  | healthcareCoordinationForPreservingAndStrengtheningPublicHealth
  | healthcareCoordinationForHealthyLifestyleConditions
  | healthcareCoordinationForResponsibleHealthAttitudes
  | socialProtectionIncludingSocialSecurity
  -- пункт ж.1
  | protectionOfFamilyMotherhoodFatherhoodAndChildhood
  | protectionOfMarriageAsUnionOfManAndWoman
  | conditionsForWorthyFamilyUpbringing
  | conditionsForAdultChildrenToCareForParents
  -- пункт з
  | counterCatastrophesDisastersAndEpidemics
  | eliminateTheirConsequences
  -- пункт и
  | generalPrinciplesOfTaxationAndFees
  -- пункт к
  | administrativeLaw
  | administrativeProceduralLaw
  | labourLaw
  | familyLaw
  | housingLaw
  | landLaw
  | waterLaw
  | forestLaw
  | subsoilLaw
  | environmentalLaw
  -- пункт л
  | judicialAndLawEnforcementPersonnel
  | advocacy
  | notariat
  -- пункт м
  | protectOriginalHabitatAndTraditionalLifestyleOfSmallEthnicCommunities
  -- пункт н
  | generalPrinciplesOfStateAuthorityAndLocalGovernmentSystems
  -- пункт о
  | coordinateInternationalAndExternalEconomicTiesOfSubjects
  | implementInternationalTreatiesOfRF
  deriving DecidableEq, Repr

def sourcePoint : Matter → String
  | .conformityOfRepublicConstitutionsAndLawsToRFConstitutionAndFederalLaws
  | .conformityOfOtherSubjectsChartersLawsAndRegulationsToRFConstitutionAndFederalLaws => "а"
  | .protectHumanAndCivilRights
  | .protectNationalMinorityRights
  | .legality
  | .lawAndOrder
  | .publicSafety
  | .borderZoneRegime => "б"
  | .possessionUseAndDispositionOfLand
  | .possessionUseAndDispositionOfSubsoil
  | .possessionUseAndDispositionOfWaters
  | .possessionUseAndDispositionOfOtherResources => "в"
  | .demarcationOfStateProperty => "г"
  | .naturalResourceUse
  | .agriculture
  | .environmentalProtection
  | .ecologicalSafety
  | .speciallyProtectedNaturalAreas
  | .protectionOfMonumentsOfHistoryAndCulture => "д"
  | .generalUpbringing
  | .generalEducation
  | .generalScience
  | .generalCulture
  | .generalPhysicalCultureAndSport
  | .generalYouthPolicy => "е"
  | .healthcareCoordinationIncludingAccessibleQualityMedicalCare
  | .healthcareCoordinationForPreservingAndStrengtheningPublicHealth
  | .healthcareCoordinationForHealthyLifestyleConditions
  | .healthcareCoordinationForResponsibleHealthAttitudes
  | .socialProtectionIncludingSocialSecurity => "ж"
  | .protectionOfFamilyMotherhoodFatherhoodAndChildhood
  | .protectionOfMarriageAsUnionOfManAndWoman
  | .conditionsForWorthyFamilyUpbringing
  | .conditionsForAdultChildrenToCareForParents => "ж.1"
  | .counterCatastrophesDisastersAndEpidemics
  | .eliminateTheirConsequences => "з"
  | .generalPrinciplesOfTaxationAndFees => "и"
  | .administrativeLaw
  | .administrativeProceduralLaw
  | .labourLaw
  | .familyLaw
  | .housingLaw
  | .landLaw
  | .waterLaw
  | .forestLaw
  | .subsoilLaw
  | .environmentalLaw => "к"
  | .judicialAndLawEnforcementPersonnel
  | .advocacy
  | .notariat => "л"
  | .protectOriginalHabitatAndTraditionalLifestyleOfSmallEthnicCommunities => "м"
  | .generalPrinciplesOfStateAuthorityAndLocalGovernmentSystems => "н"
  | .coordinateInternationalAndExternalEconomicTiesOfSubjects
  | .implementInternationalTreatiesOfRF => "о"
def «point_а» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "а" → underJointJurisdiction m
def «point_б» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "б" → underJointJurisdiction m
def «point_в» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "в" → underJointJurisdiction m
def «point_г» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "г" → underJointJurisdiction m
def «point_д» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "д" → underJointJurisdiction m
def «point_е» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "е" → underJointJurisdiction m
def «point_ж» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "ж" → underJointJurisdiction m
def «point_ж_1» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "ж.1" → underJointJurisdiction m
def «point_з» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "з" → underJointJurisdiction m
def «point_и» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "и" → underJointJurisdiction m
def «point_к» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "к" → underJointJurisdiction m
def «point_л» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "л" → underJointJurisdiction m
def «point_м» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "м" → underJointJurisdiction m
def «point_н» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "н" → underJointJurisdiction m
def «point_о» (underJointJurisdiction : Matter → Prop) : Prop :=
  ∀ m, sourcePoint m = "о" → underJointJurisdiction m
def p1 (underJointJurisdiction : Matter → Prop) : Prop := ∀ m, underJointJurisdiction m
def p2 (appliesEqually : SubjectKind → Matter → Prop) := ∀ k m, appliesEqually k m
theorem environmentalLawJoint {j} (h : p1 j) : j .environmentalLaw := h _
end A72

namespace A73
/-- Federal powers within joint fields are a narrower input than all joint fields. -/
def article (federalField federalPowerWithinJointField subjectHasFullStatePower : Prop) :=
  ¬ federalField → ¬ federalPowerWithinJointField → subjectHasFullStatePower
theorem residualPower {full} (h : article False False full) : full := h id id
end A73

namespace A74
inductive Movement | goods | services | financialResources deriving DecidableEq
inductive Barrier | customsBoundary | duty | fee | otherImpediment
def p1 (barredForFreeMovementWithinRF : Movement → Barrier → Prop) := ∀ m b, barredForFreeMovementWithinRF m b
inductive Aim | security | humanLifeAndHealth | nature | culturalValues
/-- Проверка оснований специальной оговорки второй части в конкретном случае. -/
def p2 (m : Movement) (inAccordWithFederalLaw : Prop) (necessaryFor : Aim → Prop) : Prop :=
  (m = .goods ∨ m = .services) ∧ inAccordWithFederalLaw ∧ ∃ aim, necessaryFor aim
/-- В деле об ограничении перемещения товаров/услуг общее препятствие части 1
оценивается с учётом специального основания части 2. Пользователь определяет,
является ли конкретная мера ограничением, подпадающим под эту оговорку. -/
def barredInCase (m : Movement) (barrierUnderPartOne restrictionWithinPartTwo law : Prop)
    (necessaryFor : Aim → Prop) : Prop :=
  barrierUnderPartOne ∧ ¬ (restrictionWithinPartTwo ∧ p2 m law necessaryFor)
theorem necessaryGoodsRestrictionOutsideGeneralBar :
    ¬ barredInCase .goods True True True (fun a => a = .security) :=
  fun h => h.2 ⟨trivial, Or.inl rfl, trivial, .security, rfl⟩
theorem financialResourcesOutsideException (law need) : ¬ p2 .financialResources law need := by
  rintro ⟨hg|hs, _⟩ <;> contradiction
end A74

namespace A75
def p1 {Issuer : Type} (currency : String) (centralBank : Issuer) (authorizedRubleIssuer : Issuer → Prop)
    (otherMoneyIntroductionBarred otherMoneyIssuanceBarred : Prop) :=
  currency = "рубль" ∧ (∀ i, authorizedRubleIssuer i ↔ i = centralBank) ∧
  otherMoneyIntroductionBarred ∧ otherMoneyIssuanceBarred
def p2 (centralBanksPrimaryFunctionProtectAndEnsureRubleStability independentOfOtherStateBodies : Prop) :=
  centralBanksPrimaryFunctionProtectAndEnsureRubleStability ∧ independentOfOtherStateBodies
def p3 (federalBudgetTaxSystemSetByFederalLaw generalPrinciplesOfTaxationAndFeesSetByFederalLaw : Prop) :=
  federalBudgetTaxSystemSetByFederalLaw ∧ generalPrinciplesOfTaxationAndFeesSetByFederalLaw
def p4 (stateLoansIssuedAccordingToProcedureSetByFederalLaw placementVoluntary : Prop) :=
  stateLoansIssuedAccordingToProcedureSetByFederalLaw ∧ placementVoluntary
/-- Оба значения выражены в одних единицах и относятся к одному периоду. -/
def p5 (respectsCitizensLabour protectsTheirRights : Prop) (statutoryMinimum nationalWorkingAgeSubsistence : Nat) :=
  respectsCitizensLabour ∧ protectsTheirRights ∧ nationalWorkingAgeSubsistence ≤ statutoryMinimum
def p6 (systemUniversal just intergenerationalSolidarity effectiveFunctioningMaintained
    indexationUnderFederalLaw : Prop) (pensionIndexations : Nat → Nat) :=
  systemUniversal ∧ just ∧ intergenerationalSolidarity ∧ effectiveFunctioningMaintained ∧
  indexationUnderFederalLaw ∧ ∀ year, 1 ≤ pensionIndexations year
inductive Guarantee | mandatorySocialInsurance | targetedSocialSupport | indexationOfSocialBenefits
  | indexationOfOtherSocialPayments
def p7 (guaranteedUnderFederalLaw : Guarantee → Prop) := ∀ g, guaranteedUnderFederalLaw g
theorem minimumBoundary : p5 True True 100 100 ∧ ¬ p5 True True 99 100 := by unfold p5; decide
theorem missingAnnualIndexation (n : Nat → Nat) (year : Nat) (zero : n year = 0) :
    ¬ p6 True True True True True n := by
  intro h
  have bound := h.2.2.2.2.2 year
  simp [zero] at bound
end A75

namespace A75_1
inductive Obligation | conditionsForSustainableEconomicGrowth | conditionsForImprovedWelfare
  | conditionsForMutualTrustOfStateAndSociety | guaranteeDignityProtection | guaranteeRespectForWorkers
  | balancedRightsAndDuties | socialPartnership | economicSolidarity | politicalSolidarity | socialSolidarity
def article (publicResponsibility : Obligation → Prop) := ∀ o, publicResponsibility o
theorem trustIncluded {h} (complete : article h) : h .conditionsForMutualTrustOfStateAndSociety := complete _
end A75_1

namespace A76
inductive Field | federal | joint | outsideBoth deriving DecidableEq
def p1 (field : Field) (federalConstitutionalAndOrdinaryLawsAdopted directEffectThroughoutRF : Prop) :=
  field = .federal → federalConstitutionalAndOrdinaryLawsAdopted ∧ directEffectThroughoutRF
def p2 (field : Field) (federalLawsIssued conformingSubjectLawsAndRegulationsAdopted : Prop) :=
  field = .joint → federalLawsIssued ∧ conformingSubjectLawsAndRegulationsAdopted
def p3 (ordinaryFederalLawMustConformToFederalConstitutionalLaw : Prop) := ordinaryFederalLawMustConformToFederalConstitutionalLaw
def p4 (field : Field) (ownRegulationIncludingLawsAndOtherRegulations : SubjectKind → Prop) :=
  field = .outsideBoth → ∀ k, ownRegulationIncludingLawsAndOtherRegulations k
/-- Второе предложение части 5 читается вместе с оговоркой части 6. -/
def p5 (federalLawUnderPartsOneOrTwo subjectActsMustConform conflictWithOtherDomesticAct
    subjectRegulationUnderPartFour federalLawApplies : Prop) :=
  (federalLawUnderPartsOneOrTwo → subjectActsMustConform) ∧
  (conflictWithOtherDomesticAct → ¬ subjectRegulationUnderPartFour → federalLawApplies)
def p6 (conflictWithFederalLaw subjectRegulationUnderPartFour subjectRegulationApplies : Prop) :=
  conflictWithFederalLaw → subjectRegulationUnderPartFour → subjectRegulationApplies
theorem subjectPriority {wins} (h : p6 True True wins) : wins := h trivial trivial
theorem partFourCarveOut : p5 False True True True False := ⟨fun _ => trivial, fun _ no => no trivial⟩
end A76

structure OfficeCandidate where
  russianCitizen : Bool
  completedYears : Nat
  permanentlyResidentRF : Bool
  foreignCitizenship : Bool
  foreignResidencePermit : Bool
  otherForeignPermanentResidenceDocument : Bool
def generalOfficeConditions (c : OfficeCandidate) : Bool :=
  c.russianCitizen && 30 ≤ c.completedYears && !c.foreignCitizenship &&
  !c.foreignResidencePermit && !c.otherForeignPermanentResidenceDocument
inductive BankingAction | openAccountOrDeposit | holdAccountOrDeposit | storeCash | storeValuables
def foreignBankBar (barredUnderFederalLawInForeignBankAbroad : BankingAction → Prop) :=
  ∀ a, barredUnderFederalLawInForeignBankAbroad a

namespace A77
def p1 (independentlySetsOwnAuthoritySystem compliesWithConstitutionalFoundations
    compliesWithFederalStatutoryGeneralPrinciplesRepresentativeAndExecutiveBodies : SubjectKind → Prop) :=
  ∀ k, independentlySetsOwnAuthoritySystem k ∧ compliesWithConstitutionalFoundations k ∧
    compliesWithFederalStatutoryGeneralPrinciplesRepresentativeAndExecutiveBodies k
def p2 (federalField federalPowerWithinJointField unifiedFederalAndSubjectExecutiveSystem : Prop) :=
  (federalField ∨ federalPowerWithinJointField) → unifiedFederalAndSubjectExecutiveSystem
def p3 (candidate : OfficeCandidate) (mayServeAsSubjectHead : Prop) (bankBar : BankingAction → Prop)
    (additionalFederalStatutoryRequirementsPossible : Prop) :=
  (mayServeAsSubjectHead → (generalOfficeConditions candidate && candidate.permanentlyResidentRF) = true) ∧
  foreignBankBar bankBar ∧ additionalFederalStatutoryRequirementsPossible
theorem subjectHeadPermanentResidence :
    ¬ p3 ⟨true,30,false,false,false,false⟩ True (fun _ => True) True := fun h => Bool.noConfusion (h.1 trivial)
end A77

namespace A78
def p1 (mayCreateOwnTerritorialBodiesForOwnPowers mayAppointCorrespondingOfficials : Prop) :=
  mayCreateOwnTerritorialBodiesForOwnPowers ∧ mayAppointCorrespondingOfficials
-- Дозволение по соответствующей части статьи 78 для конкретного соглашения.
def p2 (partialExerciseOfFederalPower byAgreementWithRegionalExecutive consistentWithConstitution
    consistentWithFederalLaws federalExecutiveMayDelegateToRegional : Prop) :=
  (federalExecutiveMayDelegateToRegional ↔ partialExerciseOfFederalPower ∧ byAgreementWithRegionalExecutive ∧
    consistentWithConstitution ∧ consistentWithFederalLaws)
def p3 (partialExerciseOfRegionalPower byAgreementWithFederalExecutive regionalExecutiveMayDelegateToFederal : Prop) :=
  regionalExecutiveMayDelegateToFederal ↔ partialExerciseOfRegionalPower ∧ byAgreementWithFederalExecutive
def p4 (presidentEnsures governmentEnsures : Prop) :=
  -- Оба обеспечивают осуществление полномочий федеральной госвласти по Конституции на всей территории.
  presidentEnsures ∧ governmentEnsures
def p5 (candidate : OfficeCandidate) (mayHeadFederalStateBody : Prop) (bankBar : BankingAction → Prop) :=
  (mayHeadFederalStateBody → generalOfficeConditions candidate = true) ∧ foreignBankBar bankBar
theorem noDownwardDelegationWithoutAgreement : ¬ p2 True False True True True :=
  fun h => (h.mp trivial).2.1
theorem federalThreshold : generalOfficeConditions ⟨true,30,false,false,false,false⟩ = true ∧
    generalOfficeConditions ⟨true,29,false,false,false,false⟩ = false := by decide
end A78

namespace A79
def article (accordsWithRFTreaty limitsHumanOrCivilRights conflictsWithConstitutionalFoundations
    participationAndPartialTransferPermitted decisionBasedOnTreatyInterpretationContraryToConstitution
    executionInRFForbidden : Prop) :=
  (participationAndPartialTransferPermitted ↔ accordsWithRFTreaty ∧ ¬ limitsHumanOrCivilRights ∧
    ¬ conflictsWithConstitutionalFoundations) ∧
  (decisionBasedOnTreatyInterpretationContraryToConstitution → executionInRFForbidden)
theorem limitingRightsBarsThisGround : ¬ article True True False True False True :=
  fun h => (h.1.mp trivial).2.1 trivial
theorem contraryInterpretationBarsExecution {t r f p e} (h : article t r f p True e) : e := h.2 trivial
end A79

namespace A79_1
inductive Aim | maintainAndStrengthenInternationalPeaceAndSecurity | peacefulCoexistenceOfStatesAndPeoples
  | preventInterferenceInDomesticAffairsOfAState
def article (rfTakesMeasures : Aim → Prop) := ∀ aim, rfTakesMeasures aim
theorem noninterferenceIncluded {measures} (h : article measures) :
    measures .preventInterferenceInDomesticAffairsOfAState := h _
end A79_1
end Constitution.Federation
