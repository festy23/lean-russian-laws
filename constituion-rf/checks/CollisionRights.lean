import ChapterOne
import ChapterTwo.Civil
import Federation

/-! Буквальные чтения и явные предпосылки. Все дела относятся к снимку 06.10.2022. -/
namespace Constitution.CollisionRights

namespace Voting
open ChapterTwo.A32

/-- Первое предписание ч. 2 до учёта ч. 3. Одна и та же пара (орган, право)
передаётся обеим нормам. Последний аргумент сохраняет отдельное право на референдум. -/
def partTwoInIsolation (p : PersonStatus) (rights : Body → ElectionRight → Prop) (referendum : Prop) :=
  p.citizenOfRF = true → (∀ b r, rights b r) ∧ referendum

theorem literalAndExceptionCannotBothHold (right : Body → ElectionRight → Prop) (referendum : Prop) :
    ¬ (partTwoInIsolation ⟨true,false,true⟩ right referendum ∧ p3 ⟨true,false,true⟩ right) := by
  rintro ⟨allCitizens, exception⟩
  exact exception rfl rfl .state .vote ((allCitizens rfl).1 .state .vote)

theorem contextualReadingHasWitness :
    p2 ⟨true,false,true⟩ (fun _ _ => False) True ∧
    p3 ⟨true,false,true⟩ (fun _ _ => False) :=
  ⟨fun _ => ⟨fun h => by contradiction, trivial⟩, fun _ _ _ _ => id⟩
end Voting

namespace Priority
open Federation.A76

/-- Второе предложение ч. 5, до использования соседней части. Пара актов
фиксирована на всё дело; региональный нормативный акт является иным внутренним актом. -/
def partFiveSentenceTwo (actsConflict federalApplies : Prop) := actsConflict → federalApplies

theorem literalOutcomes (federalApplies regionalApplies : Prop)
    (general : partFiveSentenceTwo True federalApplies) (special : p6 True True regionalApplies) :
    federalApplies ∧ regionalApplies := ⟨general trivial, special trivial trivial⟩

/-- Исключительность выбора по спорному вопросу явно отделена от текста этих предложений. -/
theorem incompatibleIfExclusive (federalApplies regionalApplies : Prop)
    (general : partFiveSentenceTwo True federalApplies) (special : p6 True True regionalApplies)
    (exclusive : ¬ (federalApplies ∧ regionalApplies)) : False :=
  exclusive (literalOutcomes federalApplies regionalApplies general special)

theorem literalRulesWithoutExclusivityHaveWitness :
    partFiveSentenceTwo True True ∧ p6 True True True := ⟨id, fun _ _ => trivial⟩

theorem contextualPriorityHasWitness :
    p5 False True True True False ∧ p6 True True True := ⟨partFourCarveOut, fun _ _ => trivial⟩
end Priority

namespace Competence
open Federation
inductive Protection | humanAndCivil | nationalMinorities

def in71 : Protection → A71.Matter
  | .humanAndCivil => .protectHumanAndCivilRights
  | .nationalMinorities => .protectNationalMinorityRights
def in72 : Protection → A72.Matter
  | .humanAndCivil => .protectHumanAndCivilRights
  | .nationalMinorities => .protectNationalMinorityRights

/-- Одна и та же тема получает соответствующее обозначение в обеих статьях.
Обозначение предмета в ст. 71 само по себе не вводит запрета на всякое участие субъектов. -/
theorem bothListsInclude (topic : Protection) {federal joint}
    (h71 : A71.«point_в» federal) (h72 : A72.«point_б» joint) :
    federal (in71 topic) ∧ joint (in72 topic) :=
  ⟨h71 _ (by cases topic <;> rfl), h72 _ (by cases topic <;> rfl)⟩
theorem minorityProtectionMatchesBothNames :
    in71 .nationalMinorities = .protectNationalMinorityRights ∧
    in72 .nationalMinorities = .protectNationalMinorityRights := ⟨rfl,rfl⟩

theorem humanRightsProtectionMatchesBothNames :
    in71 .humanAndCivil = .protectHumanAndCivilRights ∧
    in72 .humanAndCivil = .protectHumanAndCivilRights := ⟨rfl,rfl⟩
end Competence

namespace Religion
/-- Сохранение памяти и установление религии имеют разные предметы.
Одна оценка удовлетворяет обеим формулировкам. -/
theorem memoryAndSecularityCanHold :
    ChapterOne.A14.p1 True (fun (_ : Unit) _ => True) ∧
    Federation.A67_1.p2 True True True True :=
  ⟨⟨trivial, fun _ _ => trivial⟩, trivial, trivial, trivial, trivial⟩
end Religion

namespace Records
open ChapterTwo.A24

/-- Один орган, запрошенная запись затрагивает заявителя, содержит сведения
о другом лице, согласие на распространение не дано. -/
theorem accessAndPrivacy {mustAccess : Actor Unit → Bool → Record Unit → Prop}
    {mayHandle : Bool → Handling → Prop} (actor : Actor Unit) (record : Record Unit)
    (access : p2 (fun a r => a = actor ∧ r = record)
      (fun p r => p = true ∧ r = record) (fun _ _ _ => False) mustAccess)
    (privacy : p1 mayHandle (fun _ _ => False)) :
    mustAccess actor true record ∧ ¬ mayHandle false .dissemination :=
  ⟨access actor true record ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ id, privacy false .dissemination⟩

/-- Отдельная гипотеза о невозможности исполнения обязанности без распространения.
Её нельзя получить только из наличия в записи двух видов информации. -/
theorem incompatibilityNeedsDisclosureBridge {mustAccess : Actor Unit → Bool → Record Unit → Prop}
    {mayHandle : Bool → Handling → Prop} (actor : Actor Unit) (record : Record Unit)
    (conclusions : mustAccess actor true record ∧ ¬ mayHandle false .dissemination)
    (requiresPermittedDisclosure : mustAccess actor true record → mayHandle false .dissemination) : False :=
  conclusions.2 (requiresPermittedDisclosure conclusions.1)
end Records
end Constitution.CollisionRights
