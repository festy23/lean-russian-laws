/-! Конституция РФ, глава 2, статьи 49–64. Нумерация по sources/constitution-ru.txt.
Каждая функция проверяет условие конкретного предписания в одном деле при известных
фактах. Истинность условия для права, обязанности или запрета означает наличие этого
основания. Отрицательный ответ сохраняет возможность иных оснований. Предпосылки о
содержании закона, судебных актах и виде деликта устанавливаются по внешнему источнику. -/
namespace Constitution.ChapterTwo

namespace A49
-- 49.1. Обвиняемый в преступлении сохраняет презумпцию до выполнения ОБОИХ условий.
def p1 (accused provenUnderFederalProcedure establishedByFinalCourtSentence : Bool) : Bool :=
  accused && !(provenUnderFederalProcedure && establishedByFinalCourtSentence)
-- 49.2. Отсутствие обязанности обвиняемого доказывать невиновность.
def p2 (accused : Bool) : Bool := accused
-- 49.3. Толкование неустранимого сомнения в виновности в пользу обвиняемого.
def p3 (irreducibleDoubtAboutGuilt : Bool) : Bool := irreducibleDoubtAboutGuilt
theorem nonfinalSentencePreservesPresumption : p1 true true false = true := by decide
end A49

namespace A50
-- 50.1. Запрет повторного осуждения того же лица за то же преступление.
def p1 (alreadyConvictedOfSameCrime : Bool) : Bool := alreadyConvictedOfSameCrime
-- 50.2. Запрет использовать при осуществлении правосудия недопустимое по этой норме доказательство.
def p2 (administeringJustice evidenceObtainedInViolationOfFederalLaw : Bool) : Bool :=
  administeringJustice && evidenceObtainedInViolationOfFederalLaw
inductive Right | higherCourtReviewUnderFederalProcedure | requestPardon | requestMitigation
def p3 (convictedOfCrime : Bool) (hasRight : Right → Prop) : Prop :=
  convictedOfCrime = true → ∀ r, hasRight r
theorem mayRequestMitigation {rights} (h : p3 true rights) : rights .requestMitigation :=
  h rfl _
end A50

namespace A51
inductive Against | oneself | spouse | closeRelativeUnderFederalLaw | other
-- 51.1. Отсутствие обязанности свидетельствовать против лица из указанного круга.
def p1 : Against → Bool
  | .other => false
  | _ => true
-- 51.2. Федеральный законодатель вправе устанавливать другие случаи освобождения.
def p2 (federalLegislatorMayEstablishAdditionalTestimonyExemptions : Prop) : Prop :=
  federalLegislatorMayEstablishAdditionalTestimonyExemptions
theorem closeRelativeAndOther : p1 .closeRelativeUnderFederalLaw = true ∧ p1 .other = false := by decide
end A51

namespace A52
inductive Guarantee | statutoryProtectionOfVictimsRights | stateSecuresAccessToJustice
  | stateSecuresCompensationOfCausedDamage
def article (crimeVictim abuseOfPowerVictim : Bool) (guaranteed : Guarantee → Prop) : Prop :=
  (crimeVictim || abuseOfPowerVictim) = true → ∀ g, guaranteed g
theorem abuseVictimGetsAccess {guarantees} (h : article false true guarantees) :
    guarantees .stateSecuresAccessToJustice := h rfl _
end A52

namespace A53
inductive Actor | stateAuthority | itsOfficial | other
inductive Conduct | action | omission
-- Право каждого на возмещение государством вреда, причинённого соответствующим поведением.
def article (who : Actor) (_ : Conduct) (unlawful causedHarm : Bool) : Bool :=
  match who with
  | .stateAuthority | .itsOfficial => unlawful && causedHarm
  | .other => false
theorem unlawfulCausalOmission : article .itsOfficial .omission true true = true ∧
    article .itsOfficial .omission true false = false := by decide
end A53

namespace A54
inductive Change | establishes | aggravates | abolishes | mitigates | other
-- 54.1. Установление и отягчение ответственности исключают обратную силу закона.
def p1 : Change → Bool
  | .establishes | .aggravates => true
  | _ => false
structure Consequences where
  mayNotHoldLiableForAct : Bool
  mustApplyNewLaw : Bool
-- 54.2. Первое решение основано только на статусе деяния в момент совершения;
-- второе — на последующем устранении/смягчении ответственности за правонарушение.
def p2 (offenceWhenCommitted : Bool) (subsequentLaw : Option Change) : Consequences :=
  ⟨!offenceWhenCommitted, offenceWhenCommitted && match subsequentLaw with
    | some .abolishes | some .mitigates => true
    | _ => false⟩
theorem laterMitigationApplies : (p2 true (some .mitigates)).mustApplyNewLaw = true ∧
    (p2 false (some .establishes)).mayNotHoldLiableForAct = true := by decide
end A54

namespace A55
inductive Reading | deniesOtherGenerallyRecognizedRightsOrFreedoms | diminishesThem | neither
-- 55.1. Запрещённое толкование конституционного перечисления прав и свобод.
def p1 : Reading → Bool
  | .neither => false
  | _ => true
-- 55.2. Запрет издания в РФ закона, отменяющего или умаляющего права и свободы.
def p2 (abolishes diminishes : Bool) : Bool := abolishes || diminishes
inductive Aim | constitutionalOrder | morals | health | rightsAndLawfulInterestsOfOthers
  | nationalDefence | stateSecurity
-- 55.3. Необходимые условия ограничения: федеральный закон, допустимая цель и
-- ограничение только в необходимой мере именно для одной из этих целей.
def p3 (restrictionPermitted basedOnFederalLaw : Prop) (withinNecessaryExtentFor : Aim → Prop) : Prop :=
  restrictionPermitted → basedOnFederalLaw ∧ ∃ aim, withinNecessaryExtentFor aim
theorem aimAloneInsufficient : ¬ p3 True False (fun _ => True) :=
  fun h => (h trivial).1
end A55

namespace A56
structure Limit where
  emergencyInForce : Bool
  forCitizenSafetyAndConstitutionalOrder : Bool
  compliesWithFederalConstitutionalLaw : Bool
  specificRestriction : Bool
  extentSpecified : Bool
  durationSpecified : Bool
-- 56.1. Условия именно этой нормы для установления отдельных ограничений.
def p1 (r : Limit) : Bool :=
  r.emergencyInForce && r.forCitizenSafetyAndConstitutionalOrder &&
  r.compliesWithFederalConstitutionalLaw && r.specificRestriction && r.extentSpecified && r.durationSpecified
inductive Area | entireRF | particularLocalities
-- 56.2. Условия введения чрезвычайного положения одинаковы на обоих уровнях охвата.
def p2 (_ : Area) (circumstancesUnderFKZ procedureUnderFKZ : Bool) : Bool :=
  circumstancesUnderFKZ && procedureUnderFKZ
-- 56.3. Нумерация частей — с единицы; для ненумерованной статьи используется 0.
-- Проверяется конкретная единица текста, включая только действительные части
-- полностью защищённых статей. Номера статей/частей вне перечня возвращают false.
def p3 (article part : Nat) : Bool :=
  match article with
  | 20 | 21 | 24 | 47 | 48 | 51 | 54 => part == 1 || part == 2
  | 23 | 34 | 40 => part == 1
  | 28 | 52 | 53 => part == 0
  | 46 | 49 | 50 => 1 ≤ part && part ≤ 3
  | _ => false
-- Из перечня выводим только запрет при ЧП. Отсутствие ссылки в перечне
-- само по себе не даёт разрешения ограничить какое-либо право.
def restrictionForbiddenByList (article part : Nat) (restrictionAuthorized : Prop) : Prop :=
  p3 article part = true → ¬ restrictionAuthorized
theorem excludedRightOverridesEmergencyConditions (r : Limit) (_ : p1 r = true)
    (authorized : Prop) (h : restrictionForbiddenByList 23 1 authorized) : ¬ authorized :=
  h rfl
theorem unknownPartOutsideList : p3 23 7 = false ∧ p3 999 0 = false := by decide
theorem onlyFirstPartOf23 : p3 23 1 = true ∧ p3 23 2 = false := by decide
theorem timeLimitRequired :
    p1 ⟨true,true,true,true,true,false⟩ = false := by decide
end A56

namespace A57
inductive Levy | tax | fee
-- Первая обязанность распространяется на законно установленные налоги И сборы;
-- вторая фраза отдельно называет новые налоги и ухудшение положения налогоплательщиков.
structure Rule where
  dutyToPay : Bool
  retroactivityForbidden : Bool
def article (_ : Levy) (lawfullyEstablished newTaxLaw worsensTaxpayerPosition : Bool) : Rule :=
  ⟨lawfullyEstablished, newTaxLaw || worsensTaxpayerPosition⟩
theorem worseningAloneBarsRetroactivity :
    (article .fee true false true).retroactivityForbidden = true := by decide
end A57

namespace A58
inductive Duty | preserveNature | preserveEnvironment | treatNaturalWealthWithCare
def article {Person : Type} (owes : Person → Duty → Prop) : Prop := ∀ p d, owes p d
theorem naturalWealthDuty {P : Type} {owes : P → Duty → Prop} (h : article owes) (p : P) :
    owes p .treatNaturalWealthWithCare := h p _
end A58

namespace A59
-- 59.1. Долг и обязанность гражданина РФ защищать Отечество.
def p1 (citizen : Bool) (civicDuty legalObligation : Prop) : Prop :=
  citizen = true → civicDuty ∧ legalObligation
def p2 (citizen : Bool) (militaryServiceInAccordanceWithFederalLaw : Prop) : Prop :=
  citizen = true → militaryServiceInAccordanceWithFederalLaw
-- 59.3. Основание права заменить военную службу альтернативной гражданской.
def p3 (citizen conflictsWithConvictions conflictsWithReligion additionalFederalLawCase : Bool) : Bool :=
  citizen && (conflictsWithConvictions || conflictsWithReligion || additionalFederalLawCase)
theorem convictionsAloneGiveGround : p3 true true false false = true := by decide
theorem religionAloneGivesGround :
    p3 true false true false = true ∧ p3 true false false false = false := by decide
end A59

namespace A60
-- Возраст — число полных лет. Модель выявляет основание полного самостоятельного
-- осуществления прав и обязанностей по этой статье, не решая частных вопросов до 18 лет.
def article (citizen : Bool) (completedYears : Nat) : Bool := citizen && 18 ≤ completedYears
theorem ageBoundary : article true 17 = false ∧ article true 18 = true := by decide
end A60

namespace A61
inductive Bar | expulsionOutsideRF | extraditionToAnotherState
def p1 (citizen : Bool) (prohibited : Bar → Prop) : Prop :=
  citizen = true → ∀ b, prohibited b
def p2 (citizen abroad : Bool) (protectionGuaranteed patronageGuaranteed : Prop) : Prop :=
  (citizen && abroad) = true → protectionGuaranteed ∧ patronageGuaranteed
theorem citizenCannotBeExtradited {prohibited} (h : p1 true prohibited) :
    prohibited .extraditionToAnotherState := h rfl _
end A61

namespace A62
-- 62.1. Право гражданина РФ иметь иностранное гражданство в соответствии с ФЗ
-- или международным договором РФ. Выход — самостоятельное основание этой части.
def p1 (citizen inAccordWithFederalLaw inAccordWithRFTreaty : Bool) : Bool :=
  citizen && (inAccordWithFederalLaw || inAccordWithRFTreaty)
-- 62.2. Исключения оцениваются отдельно для каждого конкретного права или
-- обязанности: исключение к одной гарантии не отменяет другую.
inductive Effect | undiminishedRightsAndFreedoms | continuedCitizenshipDuties
def p2 (russianAndForeignCitizen : Bool) (effect : Effect)
    (exceptionByFederalLaw exceptionByRFTreaty : Effect → Bool) : Bool :=
  russianAndForeignCitizen && !(exceptionByFederalLaw effect || exceptionByRFTreaty effect)
inductive Status | russianCitizen | foreignCitizen | stateless
-- 62.3. Основание равных с гражданами прав и обязанностей в РФ; исключения
-- оцениваются для конкретного права/обязанности и применимого случая.
def p3 (status : Status) (inRF exceptionByFederalLaw exceptionByRFTreaty : Bool) : Bool :=
  match status with
  | .russianCitizen => false
  | .foreignCitizen | .stateless => inRF && !(exceptionByFederalLaw || exceptionByRFTreaty)
theorem treatyExceptionForForeignCitizen : p3 .foreignCitizen true false true = false ∧
    p3 .stateless true false false = true := by decide
end A62

namespace A63
inductive Applicant | foreignCitizen | stateless | russianCitizen
-- Институциональное предписание о предоставлении РФ политического убежища
-- согласно общепризнанным нормам международного права для названных категорий.
def p1 (grantsPoliticalAsylumInAccordWithInternationalNorms : Applicant → Prop) : Prop :=
  grantsPoliticalAsylumInAccordWithInternationalNorms .foreignCitizen ∧
  grantsPoliticalAsylumInAccordWithInternationalNorms .stateless
inductive Process | extraditionOfAccused | transferOfConvictedToServeSentenceAbroad
structure Rule where
  extraditionForbidden : Bool
  requestedProcessHasLegalBasis : Bool
-- 63.2. Политическое преследование либо преследование за деяние, не преступное
-- в РФ, запрещает выдачу. Вторая фраза требует основания для каждого из двух
-- процессов. Его наличие само по себе не снимает запрет выдачи.
def p2 (persecutedForPoliticalConvictions prosecutedForNoncriminalActOrOmissionInRF : Bool)
    (_ : Process) (basisInFederalLaw basisInRFTreaty : Bool) : Rule :=
  ⟨persecutedForPoliticalConvictions || prosecutedForNoncriminalActOrOmissionInRF,
   basisInFederalLaw || basisInRFTreaty⟩
theorem treatyCannotCancelPoliticalExtraditionBar :
    (p2 true false .extraditionOfAccused false true).extraditionForbidden = true ∧
    (p2 true false .extraditionOfAccused false true).requestedProcessHasLegalBasis = true := by decide
end A63

namespace A64
def article {Provision Change : Type} (ofChapterTwo foundationOfPersonalStatusInRF : Provision → Prop)
    (changes : Change → Provision → Prop) (admissible constitutionalProcedure : Change → Prop) : Prop :=
  (∀ p, ofChapterTwo p → foundationOfPersonalStatusInRF p) ∧
  ∀ c p, ofChapterTwo p → changes c p → admissible c → constitutionalProcedure c
theorem complianceNecessary {P C : Type} {ch base : P → Prop} {changes : C → P → Prop}
    {allowed procedure : C → Prop} (h : article ch base changes allowed procedure)
    {c : C} {p : P} (member : ch p) (target : changes c p) (outsideProcedure : ¬ procedure c) :
    ¬ allowed c := fun ok => outsideProcedure (h.2 c p member target ok)
end A64

end Constitution.ChapterTwo
