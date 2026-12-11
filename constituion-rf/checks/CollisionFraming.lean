import WholeConstitution

/-! Контрольные дела для глав 7–9 и раздела второго, снимок 06.10.2022. -/
namespace Constitution.CollisionFraming

-- Один гражданин, один применённый федеральный закон, обычное судебное
-- средство защиты доступно. Гарантия охватывает и такую ситуацию.
theorem protectionBeforeExhaustion :
    ChapterTwo.A46.p1 (fun _ : Unit => True) ∧
    Judiciary.A125.p4a true (.federal .ordinaryLaw) true false = false ∧
    Judiciary.A125.p4a true (.federal .ordinaryLaw) true true = true := by
  exact ⟨fun _ => trivial, by decide, by decide⟩

inductive Body | local | state deriving DecidableEq

-- Обе нормы проверяются на одних и тех же двух органах.
theorem distinctSystemsCanCoexist :
    let inStateSystem := fun b : Body => b = .state
    let inPublicSystem := fun _ : Body => True
    ChapterOne.A12.article True True (fun _ : Unit => True) (fun _ => True)
      (fun b => b = .local) inStateSystem ∧
    Municipal.A132.p3 (inPublicSystem .local) (inPublicSystem .state) True := by
  refine ⟨⟨trivial, trivial, fun _ _ => trivial, ?_⟩, trivial, trivial, trivial⟩
  intro b localBody
  subst b
  decide

-- Числа голосов взяты из одного заседания каждой палаты.
theorem conveningDependsOnCount :
    let council : Parliament.CouncilVote := ⟨⟨0,2,by decide⟩,107,by decide⟩
    let duma : Amendments.A135.DumaVote := ⟨271,by decide⟩
    Amendments.A135.reachesThreeFifths .combined council duma = true ∧
    Amendments.A135.reachesThreeFifths .perChamber council duma = false :=
  Amendments.A135.countingMethodsDiffer

-- Одновременное применение двух численных предписаний к одному созыву.
theorem sameConvocationCannotHaveBothTerms (term : Transitional.Chamber → Nat) :
    ¬ (Parliament.A96.p1 (term .stateDuma) ∧ Transitional.p7 term) := by
  intro h
  have incompatible : (5 : Nat) = 2 := h.1.symm.trans (h.2 .stateDuma)
  contradiction

-- Указание на разные выборы устраняет предпосылку предыдущего испытания.
inductive DumaElection | first | after2008Amendment
def mandateYears : DumaElection → Nat
  | .first => 2
  | .after2008Amendment => 5

theorem separateElectionTerms :
    Parliament.A96.p1 (mandateYears .after2008Amendment) ∧
    Transitional.p7 (fun _ => mandateYears .first) := ⟨rfl, fun _ => rfl⟩

-- Ни один из двух текстов не описывает содержание прежнего УПК.
-- retained означает применение прежней процедуры как таковой.
theorem transitionalProcedureAndTimeLimit :
    Transitional.p6 True False False (fun _ => True) ∧
    ChapterTwo.A22.p2 false 172800 (fun _ => False) True ∧
    ¬ ChapterTwo.A22.p2 false 172801 (fun _ => False) True := by
  refine ⟨⟨fun h => h trivial, fun _ _ => trivial⟩, ?_, ?_⟩
  · exact ⟨fun _ h => h.elim, fun _ _ => by decide⟩
  · intro h
    exact (by decide : ¬ 172801 ≤ 48 * 60 * 60) (h.2 rfl trivial)

-- Дополнительная предпосылка о содержании прежнего УПК дана отдельно.
-- Без неё сохранение порядка ещё не даёт разрешения на продолжение задержания.
theorem incompatibleIfOldRulePermitsLongerDetention
    (retained : Transitional.CustodyProcedure → Prop) (mayContinue : Prop)
    (fromOldCode : retained .detentionOfSuspects → mayContinue) :
    ¬ (Transitional.p6 True False False retained ∧
       ChapterTwo.A22.p2 false 172801 (fun _ => False) mayContinue) := by
  rintro ⟨transition, limit⟩
  have oldProcedure := transition.2 id .detentionOfSuspects
  exact (by decide : ¬ 172801 ≤ 48 * 60 * 60)
    (limit.2 rfl (fromOldCode oldProcedure))

-- Сверка константы парламентского подсчёта с поимённым списком ст. 65.
theorem regionalDenominatorFromText :
    ([Federation.SubjectKind.republic, .krai, .oblast, .federalCity, .autonomousOblast,
       .autonomousOkrug].map (fun k => (Federation.A65.listed k).length)).sum =
      Parliament.subjectsInSnapshot := by decide

-- Число одобривших одинаково (60). Неверный полный состав всё же отвергается.
theorem approvalsNeedFullDenominator :
    Amendments.A136.article .eight ⟨60,89,by decide,by decide⟩ True True True ∧
    ¬ Amendments.A136.article .eight ⟨60,60,by decide,by decide⟩ True True True :=
  ⟨Amendments.A136.snapshotThresholdReached, fun h =>
    (by decide : ¬ (60 = Parliament.subjectsInSnapshot)) ((h rfl).2 trivial).2.1⟩

end Constitution.CollisionFraming
