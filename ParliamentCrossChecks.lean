import Federation
import Parliament
import Amendments

namespace Constitution.ParliamentCrossChecks

theorem councilSubjectCountMatchesSnapshot :
    Parliament.subjectsInSnapshot =
      ([Federation.SubjectKind.republic, .krai, .oblast, .federalCity, .autonomousOblast,
        .autonomousOkrug].map (fun k => (Federation.A65.listed k).length)).sum := by decide

-- Для изменения одной границы между субъектами оба согласия необходимы
-- по ст. 67.3, а утверждение вопроса входит в компетенцию Совета по ст. 102.1а.
theorem councilCompetenceDoesNotSubstituteForConsent :
    Parliament.A102.p1 ⟨false,false,false,false⟩ .approveSubjectBoundaryChange = true ∧
    ¬ Federation.A67.p3 True True False :=
  ⟨rfl, fun h => (h trivial).2⟩

-- Один депутат вправе внести обычный законопроект. В составе группы из
-- одного депутата он не достигает порога инициативы конституционной поправки.
theorem individualInitiativeDependsOnInstrument :
    Parliament.A104.p1 false .dumaDeputy = true ∧
    Amendments.A134.article (.groupOfDeputies ⟨1,450,by decide,by decide⟩) = false := by decide

end Constitution.ParliamentCrossChecks
