import ChapterTwo.Civil
import ChapterTwo.Social
import ChapterTwo.Justice

namespace Constitution.ChapterTwo.Checks

-- Независимая запись отсылки 56.3. Части пронумерованы с 1,
-- ноль обозначает статью без деления на части.
private def protectedUnits : List (Nat × Nat) :=
  [(20,1), (20,2), (21,1), (21,2), (23,1), (24,1), (24,2), (28,0),
   (34,1), (40,1), (46,1), (46,2), (46,3), (47,1), (47,2), (48,1), (48,2),
   (49,1), (49,2), (49,3), (50,1), (50,2), (50,3), (51,1), (51,2), (52,0),
   (53,0), (54,1), (54,2)]

-- 48 статей × 6 индексов: все части главы, включая проверки лишних индексов.
theorem emergencyReferenceMatchesSource :
    (List.range 48).all (fun i => (List.range 6).all (fun part =>
      A56.p3 (17+i) part == protectedUnits.contains (17+i, part))) = true := by decide

-- Наличие договорного основания для процедуры выдачи по 63.2 совместимо
-- с сохранением запрета выдачи гражданина РФ по 61.1 в том же деле.
theorem treatyBasisCoexistsWithCitizenBar
    {prohibited : A61.Bar → Prop} (citizenRule : A61.p1 true prohibited) :
    (A63.p2 false false .extraditionOfAccused false true).requestedProcessHasLegalBasis = true ∧
      prohibited .extraditionToAnotherState :=
  ⟨rfl, A61.citizenCannotBeExtradited citizenRule⟩

-- Свидетель совместимости 55.3 и 56.3 для права по 23.1. Государственная
-- безопасность выбрана как допустимая цель, все формальные условия 56.1 выполнены.
theorem emergencyCaseWithProtectedPrivacy :
    ∃ authorized : Prop,
      A55.p3 authorized True (fun aim => aim = .stateSecurity) ∧
      A56.p1 ⟨true, true, true, true, true, true⟩ = true ∧
      A56.restrictionForbiddenByList 23 1 authorized ∧ ¬ authorized :=
  ⟨False, (fun h => h.elim), rfl, (fun _ h => h), id⟩

end Constitution.ChapterTwo.Checks
