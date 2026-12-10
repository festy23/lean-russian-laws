/-! Конституция РФ, ст. 17–32. Ссылки pN указывают часть N, article — статью без
нумерации частей. Внешние предикаты прав, запретов и гарантий обозначают
нормативное содержание для одного лица/дела; их исполнение требует отдельных фактов. -/
namespace Constitution.ChapterTwo

namespace A17
inductive Basis | universallyRecognizedInternationalPrinciples | universallyRecognizedInternationalNorms | constitution
def p1 (recognizesRightsAndFreedomsInRF guaranteesThem : Basis → Prop) :=
  ∀ b, recognizesRightsAndFreedomsInRF b ∧ guaranteesThem b
def p2 {Person : Type} (fundamentalRightsAndFreedomsInalienable : Prop)
    (entitledFromBirth : Person → Prop) :=
  fundamentalRightsAndFreedomsInalienable ∧ ∀ x, entitledFromBirth x
def p3 {Exercise : Type} (exerciseOfHumanOrCivilRightOrFreedom
    mustRespectRightsAndFreedomsOfOthers : Exercise → Prop) :=
  ∀ e, exerciseOfHumanOrCivilRightOrFreedom e → mustRespectRightsAndFreedomsOfOthers e
theorem birthEntitlementRequired : ¬ p2 True (fun _ : Unit => False) := fun h => h.2 ()
end A17

namespace A18
inductive Domain | meaningOfLaws | contentOfLaws | applicationOfLaws
  | legislativeActivity | executiveActivity | localSelfGovernmentActivity
def article (rightsAndFreedomsDirectlyEffective securedByJustice : Prop)
    (determinedByHumanAndCivilRightsAndFreedoms : Domain → Prop) :=
  rightsAndFreedomsDirectlyEffective ∧ (∀ d, determinedByHumanAndCivilRightsAndFreedoms d) ∧ securedByJustice
theorem justiceRequired : ¬ article True False (fun _ => True) := fun h => h.2.2
end A18

namespace A19
def p1 {Person : Type} (equalBeforeLaw equalBeforeCourt : Person → Person → Prop) :=
  ∀ x y, equalBeforeLaw x y ∧ equalBeforeCourt x y
inductive Circumstance (Other : Type)
  | sex | race | nationality | language | origin | propertyStatus | officialStatus
  | residence | relationToReligion | beliefs | associationMembership | other (c : Other)
inductive Affiliation | social | racial | national | linguistic | religious
def p2 {Other : Type} (stateGuaranteesEqualHumanAndCivilRightsAndFreedoms : Circumstance Other → Prop)
    (allRestrictionsOfCitizensRightsOnGroundProhibited : Affiliation → Prop) :=
  (∀ c, stateGuaranteesEqualHumanAndCivilRightsAndFreedoms c) ∧
  ∀ a, allRestrictionsOfCitizensRightsOnGroundProhibited a
def p3 (menWomenEqualRightsAndFreedoms menWomenEqualOpportunitiesToRealizeThem : Prop) :=
  menWomenEqualRightsAndFreedoms ∧ menWomenEqualOpportunitiesToRealizeThem
theorem equalityIncludesCourt :
    ¬ p1 (fun _ _ : Bool => True) (fun x y => x = y) :=
  fun h => Bool.noConfusion (h false true).2
end A19

namespace A20
def p1 {Person : Type} (rightToLife : Person → Prop) := ∀ p, rightToLife p
structure LegislativeCase where
  beforeAbolition : Bool
  establishedByFederalLaw : Bool
  exceptionalPunishment : Bool
  especiallyGraveCrimeAgainstLife : Bool
  accusedOfferedJuryTrial : Bool
-- Условия текста для установления меры законодателем. Не является разрешением
-- назначить или исполнить наказание; действует правовая позиция КС № 1344-О-Р/2009.
def necessaryConditions (c : LegislativeCase) : Bool :=
  c.beforeAbolition && c.establishedByFederalLaw && c.exceptionalPunishment &&
  c.especiallyGraveCrimeAgainstLife && c.accusedOfferedJuryTrial
def p2 (c : LegislativeCase) (establishmentPermissible : Prop) :=
  establishmentPermissible → necessaryConditions c = true
theorem juryRightNecessary :
    ¬ p2 ⟨true,true,true,true,false⟩ True := fun h => Bool.noConfusion (h trivial)
end A20

namespace A21
def p1 {Ground : Type} (stateProtectsPersonalDignity : Prop) (justifiesDerogatingDignity : Ground → Prop) :=
  stateProtectsPersonalDignity ∧ ∀ g, ¬ justifiesDerogatingDignity g
inductive Abuse | torture | violence | cruelTreatment | degradingTreatment | cruelPunishment | degradingPunishment
inductive Experiment | medical | scientific | other
def p2 {Person : Type} (prohibited : Person → Abuse → Prop)
    (voluntaryConsent maySubjectToExperiment : Person → Experiment → Prop) :=
  (∀ x a, prohibited x a) ∧ ∀ x e, maySubjectToExperiment x e → voluntaryConsent x e
theorem scientificExperimentNeedsConsent :
    ¬ p2 (fun (_ : Unit) _ => True) (fun _ _ => False) (fun _ _ => True) :=
  fun h => h.2 () .scientific trivial
end A21

namespace A22
def p1 {Person : Type} (rightToLiberty rightToPersonalInviolability : Person → Prop) :=
  ∀ x, rightToLiberty x ∧ rightToPersonalInviolability x
inductive Measure | arrest | remandInCustody | keepingInCustody
-- Целые секунды от момента фактического задержания. Срок и меры в первом
-- предложении разделены; соблюдение границы само по себе задержание не разрешает.
def p2 (hasJudicialDecision : Bool) (elapsedSeconds : Nat)
    (measurePermissible : Measure → Prop) (continuedDetentionPermissible : Prop) :=
  (∀ m, measurePermissible m → hasJudicialDecision = true) ∧
  (hasJudicialDecision = false → continuedDetentionPermissible → elapsedSeconds ≤ 48 * 60 * 60)
theorem detentionBoundary :
    p2 false 172800 (fun _ => False) True ∧ ¬ p2 false 172801 (fun _ => False) True := by
  constructor
  · exact ⟨fun _ h => h.elim, fun _ _ => by decide⟩
  · intro h
    exact (by decide : ¬ (172801 ≤ 48 * 60 * 60)) (h.2 rfl trivial)
end A22

namespace A23
inductive Interest | privateLifeInviolability | personalSecret | familySecret | protectionOfHonour | protectionOfGoodName
def p1 {Person : Type} (hasRight : Person → Interest → Prop) := ∀ x i, hasRight x i
inductive Message | correspondence | telephone | postal | telegraphic | other
def p2 {Person : Type} (rightToConfidentiality authorizedRestriction basedOnCourtDecision :
    Person → Message → Prop) :=
  (∀ x m, rightToConfidentiality x m) ∧ ∀ x m, authorizedRestriction x m → basedOnCourtDecision x m
theorem otherMessagesAlsoRequireDecision : ¬ p2 (fun (_ : Unit) _ => True)
    (fun _ _ => True) (fun _ _ => False) := fun h => h.2 () .other trivial
end A23

namespace A24
inductive Handling | collection | storage | use | dissemination
def p1 {Person : Type} (mayHandlePrivateLifeData consentForHandling : Person → Handling → Prop) :=
  ∀ p a, mayHandlePrivateLifeData p a → consentForHandling p a
inductive ActorKind | stateBody | municipalBody | stateOfficial | municipalOfficial
inductive RecordKind | document | material
structure Actor (Id : Type) where
  kind : ActorKind
  id : Id
structure Record (Id : Type) where
  kind : RecordKind
  id : Id

-- Для конкретного дела связь адресата с записью устанавливается извне.
-- Статья не задаёт критерия компетенции или порядка обращения.
def p2 {ActorId Person RecordId : Type}
    (competentFor : Actor ActorId → Record RecordId → Prop)
    (directlyAffectsPersonsRightsAndFreedoms : Person → Record RecordId → Prop)
    (statutoryException mustProvideAccess : Actor ActorId → Person → Record RecordId → Prop) :=
  ∀ a x r, competentFor a r → directlyAffectsPersonsRightsAndFreedoms x r →
    ¬ statutoryException a x r → mustProvideAccess a x r

theorem exceptionRemovesThisDuty :
    @p2 Unit Unit Unit (fun _ _ => True) (fun _ _ => True)
      (fun _ _ _ => True) (fun _ _ _ => False) :=
  fun _ _ _ _ _ noException => noException trivial

-- Два органа одного вида и два документа одного вида. В примере первый
-- орган компетентен по обеим записям, но только первая затрагивает лицо.
theorem onlyCompetentActorAndAffectedDocument :
    @p2 Bool Unit Bool (fun a _ => a = ⟨.stateBody, true⟩)
      (fun _ r => r = ⟨.document, true⟩) (fun _ _ _ => False)
      (fun a _ r => a = ⟨.stateBody, true⟩ ∧ r = ⟨.document, true⟩) :=
  fun _ _ _ competent affected _ => ⟨competent, affected⟩

theorem competentActorOwesAccess {A P R : Type} {competent affected except duty}
    (rule : @p2 A P R competent affected except duty) (a : Actor A) (p : P) (r : Record R)
    (ha : competent a r) (hr : affected p r) (he : ¬ except a p r) : duty a p r :=
  rule a p r ha hr he
end A24

namespace A25
def article (homeInviolable entryAgainstResidentsWillPermissible federalStatutoryCase courtDecision : Prop) :=
  homeInviolable ∧ (entryAgainstResidentsWillPermissible → federalStatutoryCase ∨ courtDecision)
theorem eitherGroundIsEnoughForThisCondition :
    article True True True False ∧ article True True False True ∧ ¬ article True True False False :=
  ⟨⟨trivial, fun _ => .inl trivial⟩, ⟨trivial, fun _ => .inr trivial⟩, fun h => (h.2 trivial).elim id id⟩
end A25

namespace A26
inductive Choice | determine | declare
def p1 {Person : Type} (mayChooseOwnNationalAffiliation compulsoryChoiceProhibited : Person → Choice → Prop) :=
  ∀ p c, mayChooseOwnNationalAffiliation p c ∧ compulsoryChoiceProhibited p c
inductive Sphere | communication | upbringing | education | creativity
def p2 {Person : Type} (mayUseNativeLanguage : Person → Prop) (freeLanguageChoice : Person → Sphere → Prop) :=
  ∀ p, mayUseNativeLanguage p ∧ ∀ s, freeLanguageChoice p s
theorem declaringCannotBeForced :
    ¬ p1 (fun (_ : Unit) _ => True) (fun _ c => match c with | .declare => False | .determine => True) :=
  fun h => (h () .declare).2
end A26

namespace A27
inductive Freedom | movement | choosePlaceOfStay | chooseResidence
def p1 {Person : Type} (lawfullyPresentInRF : Person → Prop) (hasFreedom : Person → Freedom → Prop) :=
  ∀ p, lawfullyPresentInRF p → ∀ f, hasFreedom p f
def p2 {Person : Type} (citizenOfRF mayFreelyLeaveRF mayFreelyReturnToRF : Person → Prop) :=
  (∀ p, mayFreelyLeaveRF p) ∧ ∀ p, citizenOfRF p → mayFreelyReturnToRF p
theorem exitIndependentOfCitizenship :
    ¬ p2 (fun _ : Unit => False) (fun _ => False) (fun _ => False) := fun h => h.1 ()
end A27

namespace A28
inductive Worship | individually | jointly
inductive Belief | religious | other
inductive Act | choose | hold | disseminate | actAccordingly
def article {Person Religion : Type} (freedomOfConscience freedomOfReligion mayProfessNone : Person → Prop)
    (mayProfess : Person → Religion → Worship → Prop) (freedomRegardingBeliefs : Person → Belief → Act → Prop) :=
  ∀ p, freedomOfConscience p ∧ freedomOfReligion p ∧ mayProfessNone p ∧
    (∀ r w, mayProfess p r w) ∧ ∀ b a, freedomRegardingBeliefs p b a
theorem freedomToProfessNone :
    ¬ article (fun _ : Unit => True) (fun _ => True) (fun _ => False)
      (fun _ (_ : Unit) _ => True) (fun _ _ _ => True) := fun h => (h ()).2.2.1
end A28

namespace A29
def p1 {Person : Type} (thought speech : Person → Prop) := ∀ p, thought p ∧ speech p
inductive Form | propaganda | agitation
inductive HatredGround | social | racial | national | religious
inductive SuperiorityGround | social | racial | national | religious | linguistic
-- Первый предикат квалифицирует «возбуждающие ... ненависть и вражду» целиком.
def p2 {Message : Type} (incitesHatredAndEnmity : Message → Form → HatredGround → Prop)
    (propagatesSuperiority : Message → SuperiorityGround → Prop) (prohibited : Message → Prop) :=
  (∀ m f g, incitesHatredAndEnmity m f g → prohibited m) ∧
  ∀ m g, propagatesSuperiority m g → prohibited m
inductive Coercion | expression | renunciation
def p3 {Person : Type} (coercingExpressionOrRenunciationOfOpinionsAndBeliefsForbidden :
    Person → Coercion → Prop) := ∀ p c, coercingExpressionOrRenunciationOfOpinionsAndBeliefsForbidden p c
inductive Operation | seek | receive | transmit | produce | disseminate
def p4 {Person Method : Type} (lawful : Method → Prop) (freeInformationAct : Person → Operation → Method → Prop)
    (stateSecretListDeterminedByFederalLaw : Prop) :=
  (∀ p o m, lawful m → freeInformationAct p o m) ∧ stateSecretListDeterminedByFederalLaw
def p5 (freedomOfMassInformationGuaranteed censorshipProhibited : Prop) :=
  freedomOfMassInformationGuaranteed ∧ censorshipProhibited
theorem linguisticSuperiorityIncluded : ¬ p2 (fun (_ : Unit) _ _ => False)
    (fun _ g => match g with | .linguistic => True | _ => False) (fun _ => False) :=
  fun h => h.2 () .linguistic trivial
end A29

namespace A30
def p1 {Person : Type} (mayAssociate mayCreateTradeUnionsToProtectInterests : Person → Prop)
    (freedomOfPublicAssociationsActivitiesGuaranteed : Prop) :=
  (∀ x, mayAssociate x ∧ mayCreateTradeUnionsToProtectInterests x) ∧ freedomOfPublicAssociationsActivitiesGuaranteed
inductive Membership | joining | remaining
def p2 {Person Association : Type} (coercionProhibited : Person → Association → Membership → Prop) :=
  ∀ p a m, coercionProhibited p a m
theorem forcedRetentionForbidden :
    ¬ p2 (fun (_ : Unit) (_ : Unit) m => match m with | .remaining => False | .joining => True) :=
  fun h => h () () .remaining
end A30

namespace A31
inductive Assembly | meeting | rally | demonstration | procession | picketing
def article {Person Event : Type} (citizenOfRF : Person → Prop) (peaceful unarmed : Event → Prop)
    (hasForm : Event → Assembly → Prop) (rightToAssemble : Person → Event → Prop)
    (rightToHold : Person → Event → Assembly → Prop) :=
  ∀ p e, citizenOfRF p → peaceful e → unarmed e →
    rightToAssemble p e ∧ ∀ f, hasForm e f → rightToHold p e f
theorem peacefulUnarmedPicketProtected :
    ¬ article (fun _ : Unit => True) (fun _ : Unit => True) (fun _ => True)
      (fun _ f => match f with | .picketing => True | _ => False) (fun _ _ => True)
      (fun _ _ f => match f with | .picketing => False | _ => True) :=
  fun h => (h () () trivial trivial trivial).2 .picketing trivial
end A31

namespace A32
inductive Route | directly | throughRepresentatives
def p1 {Person : Type} (citizenOfRF : Person → Prop) (rightToParticipateInStateAffairs : Person → Route → Prop) :=
  ∀ p, citizenOfRF p → ∀ r, rightToParticipateInStateAffairs p r
inductive Body | state | local
inductive ElectionRight | vote | stand
structure PersonStatus where
  citizenOfRF : Bool
  adjudicatedIncapable : Bool
  imprisonedUnderCourtSentence : Bool
def excludedFromElections (p : PersonStatus) : Bool := p.adjudicatedIncapable || p.imprisonedUnderCourtSentence
-- Части 2 и 3 прочитаны совместно. Для референдума здесь сохраняется общее
-- право гражданина. Другие основания ограничений требуют отдельного источника.
def p2 (p : PersonStatus) (electoralGuarantee : Body → ElectionRight → Prop)
    (generalReferendumRight : Prop) :=
  p.citizenOfRF = true →
    ((excludedFromElections p = false → ∀ b r, electoralGuarantee b r) ∧ generalReferendumRight)
def p3 (p : PersonStatus) (hasElectoralRight : Body → ElectionRight → Prop) :=
  p.citizenOfRF = true → excludedFromElections p = true → ∀ b r, ¬ hasElectoralRight b r
def p4 {Person : Type} (citizenOfRF : Person → Prop) (equalAccessToPublicService : Person → Person → Prop) :=
  ∀ x y, citizenOfRF x → citizenOfRF y → equalAccessToPublicService x y
def p5 {Person : Type} (citizenOfRF mayParticipateInAdministrationOfJustice : Person → Prop) :=
  ∀ p, citizenOfRF p → mayParticipateInAdministrationOfJustice p
theorem eitherElectoralExclusion :
    excludedFromElections ⟨true,true,false⟩ = true ∧
    excludedFromElections ⟨true,false,true⟩ = true ∧
    excludedFromElections ⟨true,false,false⟩ = false := by decide
end A32

end Constitution.ChapterTwo
