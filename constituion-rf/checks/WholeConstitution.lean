import ChapterOneChecks
import ChapterTwo
import Federation
import President
import Parliament
import ParliamentCrossChecks
import Government
import Judiciary
import Municipal
import Amendments
import Framing

/-! Реестр редакции от 6 октября 2022 г. и границы доказательств — в
CONSTITUTION-COVERAGE.md и CONSTITUTION-FULL-REVIEW.md. -/
namespace Constitution.Whole
-- Ст. 112.4 допускает роспуск после трёх отказов при более чем трети вакансий.
-- Годовой запрет 109.3 адресован роспуску по ст. 117.
theorem distinctDissolutionGrounds {ground112 power : Prop}
    (vacancies : Government.A112.p4 .deputyChair ⟨9,4,by decide⟩ True True True ground112)
    (dissolution : Parliament.A109.p1 .article112 ground112 true false false false false power) :
    power ∧ Parliament.A109.p3 .article117 true = true :=
  ⟨dissolution.mpr ⟨by decide, vacancies.2.mpr ⟨trivial, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

theorem exactThirdCannotAuthorizeDissolution {appointment ground power : Prop}
    (vacancies : Government.A112.p4 .deputyChair ⟨9,3,by decide⟩ True True appointment ground)
    (dissolution : Parliament.A109.p1 .article112 ground false false false false false power) :
    ¬ power := fun h => Government.A112.exactThirdGivesNoGround
      vacancies (dissolution.mp h).2.1

-- Изменение главы 2 подчиняется конституционной процедуре (64);
-- парламент не может пересмотреть её самостоятельно (135.1).
theorem protectedChapterTwo {P C : Type} {member foundation : P → Prop}
    {changes : C → P → Prop} {admissible procedure : C → Prop}
    (status : ChapterTwo.A64.article member foundation changes admissible procedure)
    {c p} (inChapter : member p) (target : changes c p) (outsideProcedure : ¬ procedure c)
    {assemblyMayRevise : Prop} (bar : Amendments.A135.p1 .two assemblyMayRevise) :
    ¬ admissible c ∧ ¬ assemblyMayRevise :=
  ⟨ChapterTwo.A64.complianceNecessary status inChapter target outsideProcedure, bar rfl⟩
end Constitution.Whole
