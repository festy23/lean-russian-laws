/-! Конституция РФ, ст. 15, ч. 3. Источник: sources/constitution-ru.txt.
Один акт на одну дату. Входные признаки устанавливаются по внешним источникам.
Модель описывает предписания. Факт реального исполнения в неё не входит. -/
namespace Constitution.Article15Part3

-- Только установленные факты. При неизвестном статусе дело требует уточнения.
inductive Publication where
  | noOfficial
  | officialWithoutPublicNotice
  | officialForPublic
  deriving DecidableEq, Repr

structure Act where
  isLaw : Bool
  isNormative : Bool
  affectsRightsFreedomsOrDuties : Bool
  publication : Publication
  deriving DecidableEq, Repr

def Act.officiallyPublished (a : Act) : Bool := a.publication != .noOfficial

def Act.officiallyPublishedForPublic (a : Act) : Bool := a.publication == .officialForPublic

-- Предложение 1. Обязанность опубликовать закон.
def mustPublishOfficially (a : Act) : Bool := a.isLaw

-- Предложения 2 и 3. Два самостоятельных основания запрета применения.
def applicationForbidden (a : Act) : Bool :=
  (a.isLaw && !a.officiallyPublished) ||
  (a.isNormative && a.affectsRightsFreedomsOrDuties && !a.officiallyPublishedForPublic)

-- «Неопубликованные» в предложении 2 читается в контексте «официального
-- опубликования» из предложения 1. Отсутствие запрета здесь не даёт разрешения.
theorem unpublishedLaw (a : Act) (law : a.isLaw = true)
    (unpublished : a.officiallyPublished = false) : applicationForbidden a = true := by
  simp [applicationForbidden, law, unpublished]

theorem unpublishedRightsAct (a : Act) (norm : a.isNormative = true)
    (affects : a.affectsRightsFreedomsOrDuties = true)
    (unpublished : a.officiallyPublishedForPublic = false) : applicationForbidden a = true := by
  simp [applicationForbidden, norm, affects, unpublished]

-- Первая обязанность и исчерпывающие основания внутри этой части статьи.
theorem publicationDuty_iff (a : Act) : mustPublishOfficially a = true ↔ a.isLaw = true := Iff.rfl

theorem applicationForbidden_iff (a : Act) : applicationForbidden a = true ↔
    (a.isLaw = true ∧ a.publication = .noOfficial) ∨
    (a.isNormative = true ∧ a.affectsRightsFreedomsOrDuties = true ∧
      a.publication ≠ .officialForPublic) := by
  obtain ⟨law, norm, affects, publication⟩ := a
  cases publication <;> cases law <;> cases norm <;> cases affects <;> decide

-- Изолируем область третьего предложения. Признак касается человека и гражданина.
private def order (affects : Bool) (publication : Publication) : Act :=
  ⟨false, true, affects, publication⟩

example : applicationForbidden (order true .noOfficial) = true := by decide
example : applicationForbidden (order false .noOfficial) = false := by decide
example : applicationForbidden (order true .officialWithoutPublicNotice) = true := by decide
example : applicationForbidden (order true .officialForPublic) = false := by decide
example : applicationForbidden ⟨true, true, false, .noOfficial⟩ = true := by decide

-- Две применимые нормы: одна требует применить акт, другая запрещает.
-- Обе оцениваются для одного акта, момента и ситуации.
def conflict (requires forbids : Act → Bool) (a : Act) : Bool :=
  requires a && forbids a

-- Проверочный вымышленный пример. Это правило не взято из законодательства.
private def hypotheticalRequirement (a : Act) : Bool := a.isLaw
private def unpublishedExample : Act := ⟨true, true, true, .noOfficial⟩

example : conflict hypotheticalRequirement applicationForbidden unpublishedExample = true := by decide
example : conflict hypotheticalRequirement applicationForbidden
    { unpublishedExample with publication := .officialForPublic } = false := by decide

-- Свидетели шести ошибок из tests/mutate_constitution.py. Справа в каждой
-- паре стоит ошибочное правило, слева — результат для тех же входных фактов.
namespace Regression

theorem disabledPublicationDuty :
    mustPublishOfficially unpublishedExample ≠ false := by decide

theorem requiringBothGrounds :
    let a := order true .noOfficial
    applicationForbidden a ≠ ((a.isLaw && !a.officiallyPublished) &&
      (a.isNormative && a.affectsRightsFreedomsOrDuties && !a.officiallyPublishedForPublic)) := by decide

theorem droppingRightsCondition :
    let a := order false .noOfficial
    applicationForbidden a ≠ (a.isNormative && !a.officiallyPublishedForPublic) := by decide

theorem droppingNormativeCondition :
    let a : Act := ⟨false, false, true, .noOfficial⟩
    applicationForbidden a ≠ (a.affectsRightsFreedomsOrDuties && !a.officiallyPublishedForPublic) := by decide

theorem acceptingAnyOfficialPublication :
    let a := order true .officialWithoutPublicNotice
    applicationForbidden a ≠ (a.isNormative && a.affectsRightsFreedomsOrDuties &&
      !a.officiallyPublished) := by decide

theorem confusingOnePrescriptionWithConflict :
    let a := { unpublishedExample with publication := .officialForPublic }
    conflict hypotheticalRequirement applicationForbidden a ≠
      (hypotheticalRequirement a || applicationForbidden a) := by decide

theorem publicNoticeImpliesOfficialPublication (a : Act)
    (h : a.officiallyPublishedForPublic = true) : a.officiallyPublished = true := by
  obtain ⟨_, _, _, p⟩ := a
  cases p <;> first | exact rfl | contradiction

end Regression
end Constitution.Article15Part3

/-! Внутригосударственное временное применение конкретного положения договора РФ.
Предпосылка области модели: рассматривается договор (или его часть), для которого
предусмотрено временное применение до вступления в силу. Каждый результат ниже
описывает только названное в нём препятствие или процессуальное последствие.
8-П от 27.03.2012, резолютивная часть, пп. 1, 3, 4:
https://www.ksrf.ru/doc/KSRFDecision94337.pdf#page=27
2867-О-Р от 24.12.2020, п. 1: https://www.ksrf.ru/doc/KSRFDecision507357.pdf -/
namespace Constitution.ProvisionalTreaty

open Constitution.Article15Part3

structure Provision where
  affectsRightsFreedomsOrDuties : Bool
  differsFromStatute : Bool
  publication : Publication

-- П. 1: необходимость официальной публикации для всеобщего сведения.
def needsPublicNotice (p : Provision) : Bool :=
  p.affectsRightsFreedomsOrDuties && p.differsFromStatute

-- П. 1: необходимое условие внутригосударственного применения.
-- П. 3 отдельно определяет переходный режим исполнения постановления.
def lacksRequiredOfficialPublication (p : Provision) : Bool :=
  needsPublicNotice p && p.publication == .noOfficial

theorem missingOfficialPublication_iff (p : Provision) :
    lacksRequiredOfficialPublication p = true ↔ p.affectsRightsFreedomsOrDuties = true ∧
      p.differsFromStatute = true ∧ p.publication = .noOfficial := by
  obtain ⟨affects, differs, publication⟩ := p
  cases affects <;> cases differs <;> cases publication <;> decide

-- П. 3: специальный запрет дальнейшего применения по истечении трёхмесячного
-- срока. Стадия на дату дела устанавливается извне; до истечения срока результат
-- false оставляет открытым вопрос применения по другим правилам.
inductive Transition where
  | withinThreeMonths
  | afterThreeMonths
  deriving DecidableEq

-- П. 3: обе обязанности должны быть исполнены к концу одного срока.
inductive TransitionTask where
  | legislatureEstablishesProcedure
  | completePublication (p : Provision)

def requiredByThreeMonthDeadline : TransitionTask → Bool
  | .legislatureEstablishesProcedure => true
  | .completePublication p => needsPublicNotice p

theorem deadlineMandates (p : Provision) :
    requiredByThreeMonthDeadline .legislatureEstablishesProcedure = true ∧
    (requiredByThreeMonthDeadline (.completePublication p) = true ↔
      p.affectsRightsFreedomsOrDuties = true ∧ p.differsFromStatute = true) := by
  obtain ⟨affects, differs, publication⟩ := p
  cases affects <;> cases differs <;> cases publication <;> decide

def barredFromFurtherUse (p : Provision) (phase : Transition) : Bool :=
  phase == .afterThreeMonths && needsPublicNotice p && p.publication != .officialForPublic

theorem furtherUseBar_iff (p : Provision) (phase : Transition) :
    barredFromFurtherUse p phase = true ↔ phase = .afterThreeMonths ∧
      p.affectsRightsFreedomsOrDuties = true ∧ p.differsFromStatute = true ∧
      p.publication ≠ .officialForPublic := by
  obtain ⟨affects, differs, publication⟩ := p
  cases phase <;> cases affects <;> cases differs <;> cases publication <;> decide

-- Факты таможенного соглашения по делу И.Д. Ушакова. П. 4 относится только
-- к решениям по его делу, основанным на п. 1 ст. 23 в расходящемся толковании.
theorem ushakovProvisionNeedsNotice :
    needsPublicNotice ⟨true, true, .noOfficial⟩ = true := by decide

def ushakovReviewDue (basedOnDivergentReading otherReviewObstacle : Bool) : Bool :=
  basedOnDivergentReading && !otherReviewObstacle

theorem ushakovReview_iff (divergent obstacle : Bool) :
    ushakovReviewDue divergent obstacle = true ↔ divergent = true ∧ obstacle = false := by
  cases divergent <;> cases obstacle <;> decide

-- 2867-О-Р. Первый вариант — договорная оговорка о передаче на рассмотрение
-- международного арбитража споров РФ с иностранными инвесторами в связи
-- с инвестициями и предпринимательской деятельностью на территории РФ.
inductive Clause where
  | russianInvestmentArbitration
  | other
  deriving DecidableEq

def ratificationBarrier (clause : Clause) (ratificationLawAdopted : Bool) : Bool :=
  clause == .russianInvestmentArbitration && !ratificationLawAdopted

theorem ratificationBarrier_iff (clause : Clause) (ratified : Bool) :
    ratificationBarrier clause ratified = true ↔
      clause = .russianInvestmentArbitration ∧ ratified = false := by
  cases clause <;> cases ratified <;> decide

-- Само согласие Правительства на временное применение при подписании
-- не распространяется на договорную передачу споров РФ с иностранными
-- инвесторами в международный арбитраж (абз. 3 п. 1). Для иных положений
-- функция не решает вопрос о действии согласия.
def signatureConsentExclusion (governmentConsentedAtSigning
    refersRussianInvestorDisputesToArbitration : Bool) : Bool :=
  governmentConsentedAtSigning && refersRussianInvestorDisputesToArbitration

theorem signatureConsentExclusion_iff (consent referral : Bool) :
    signatureConsentExclusion consent referral = true ↔ consent = true ∧ referral = true := by
  cases consent <;> cases referral <;> decide

-- Обнародование устраняет препятствие из п. 3, сохраняя препятствие из 2867-О-Р.
theorem publicationAloneInsufficient :
    barredFromFurtherUse ⟨true, true, .officialForPublic⟩ .afterThreeMonths = false ∧
    ratificationBarrier .russianInvestmentArbitration false = true := by decide

end Constitution.ProvisionalTreaty
