import ChapterOne

/-! Независимые проверочные ситуации для главы 1. Контрмодели моделируют
предполагаемый правовой порядок и показывают, какое требование он нарушил.
Они не устанавливают фактическое состояние дел в РФ. -/
namespace Constitution.ChapterOne.Checks

theorem ruleOfLawRequired : ¬ A01.p1 True True False True := fun h => h.2.2.1
theorem protectionRequired : ¬ A02.article True (fun d _ => match d with
    | .«защита» => False | _ => True) := fun h => h.2 .«защита» .«праваЧеловекаИГражданина»
theorem twoSourcesFail : ¬ A03.p1 true (fun _ => True) (fun _ => True) :=
  fun h => Bool.noConfusion (A03.uniqueSource (other := false) h trivial)
theorem outsideTerritoryLeftOpen : A04.p1 (fun inside : Bool => inside = true)
    (fun inside => inside = true) := fun _ h => h
theorem republicAndRegionEqualFoundingActsFail :
    ¬ A05.p2 (fun _ : Unit => A05.Kind.«республика»)
      (fun _ c => c = .«устав») (fun _ => True) (fun _ => True) :=
  fun h => A05.Charter.noConfusion (h.1 ()).1
theorem rightToChangeRequired :
    ¬ A06.p3 (fun _ : Unit => True) (fun _ => True) (fun _ => False) :=
  fun h => (h () trivial).2
theorem supportForFathersRequired :
    ¬ A07.p2 (fun m => match m with | .«поддержкаОтцовства» => False | _ => True) :=
  fun h => h .«поддержкаОтцовства»
theorem freeMovementOfFundsRequired :
    ¬ A08.p1 (fun g => match g with | .«свободноеПеремещениеФинансовыхСредств» => False | _ => True) :=
  fun h => h .«свободноеПеремещениеФинансовыхСредств»
theorem otherFormsCannotBeOmitted {other : String → Prop} (name : String) (hName : other name) :
    ¬ A09.p2 (other := other) (fun _ f => match f with | .«иная» _ => False | _ => True) :=
  fun h => h .«земля» (.«иная» ⟨name, hName⟩)
theorem independenceOfCourtsRequired :
    ¬ A10.article True (fun b => match b with | .«судебная» => False | _ => True) :=
  fun h => h.2 .«судебная»
theorem bothChambersRequired :
    ¬ A11.p1 (fun _ => True) (fun c => match c with | .«советФедерации» => False | _ => True) :=
  fun h => h.2 .«советФедерации»
-- Ст. 12 и ст. 132 ч. 3. Одна реализация, где муниципальный орган входит
-- в публичную власть, но не в систему госорганов. Это свидетель совместимости.
inductive Body | municipality | stateAuthority | privateAssociation
  deriving DecidableEq
private def isPublic : Body → Prop
  | .municipality | .stateAuthority => True
  | .privateAssociation => False

theorem localAutonomyWitness :
    A12.article True True (fun own : Bool => own = true) (fun own => own = true)
      (fun b => b = Body.municipality) (fun b => b = Body.stateAuthority) ∧
    (∀ b, b = Body.municipality ∨ b = Body.stateAuthority → isPublic b) ∧
    ¬ isPublic .privateAssociation := by
  refine ⟨⟨trivial, trivial, fun _ h => h, ?_⟩, ?_, id⟩
  · intro b municipal state
    simp_all
  · intro b hb
    rcases hb with rfl | rfl <;> trivial

-- Ст. 5 ч. 2 и ст. 4 ч. 1. В этой интерпретации республика имеет статус
-- государства и свою конституцию, суверенитет РФ охватывает её территорию,
-- а отдельного суверенитета республики нет (КС РФ № 10-П от 07.06.2000).
theorem republicStatusCompatibleWithFederalSovereignty :
    ∃ (isState hasOwnSovereignty : Unit → Prop),
      A05.p2 (fun _ : Unit => A05.Kind.«республика»)
        (fun _ c => c = .«конституция») (fun _ => True) isState ∧
      A04.p1 (fun _ : Unit => True) (fun _ => True) ∧
      isState () ∧ ¬ hasOwnSovereignty () := by
  exact ⟨fun _ => True, fun _ => False,
    ⟨fun _ => ⟨rfl, trivial⟩, fun _ _ => trivial⟩, fun _ _ => trivial, trivial, id⟩

theorem establishmentAsCompulsoryIsForbidden :
    ¬ A13.p2 (fun _ : Unit => fun e => match e with | .«государственная» => True | _ => False) :=
  fun h => h () .«обязательная»
theorem religiousHatredAlone :
    let peaceful : A13.Direction := ⟨false,false,false,false,false,false,false,false⟩
    A13.p5 .«совместно» peaceful {peaceful with religiousHatred := true} .«создание» = true := by decide
theorem equalityBetweenDistinctReligiousGroupsRequired :
    ¬ A14.p2 (fun _ : Bool => True) (fun x y => x = y) :=
  fun h => Bool.noConfusion (h.2 false true)

theorem secularStateAloneIsInsufficient :
    ¬ A14.p1 True (fun _ : Unit => fun _ => False) :=
  fun h => h.2 () .«государственная»
theorem treatyDifferenceTriggersItsRules :
    ¬ A15.p4 (fun _ => True) (fun _ : Unit => True) (fun _ => False) :=
  fun h => h.2 () trivial
theorem properProcedureAloneDoesNotImplyPermission :
    A16.p1 (fun _ : Unit => True) (fun _ => True) (fun _ _ : Unit => True)
      (fun _ => False) (fun _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩

-- Квалификация формы нужна для обеих статей. Произвольная строка не даёт
-- свидетельства. Проверка не предполагает, что непустое название достаточно.
theorem unqualifiedNameExcluded {other : String → Prop} {name : String} (h : ¬ other name) :
    ¬ ∃ form : {s : String // other s}, form.val = name := by
  rintro ⟨⟨s, hs⟩, rfl⟩
  exact h hs

theorem qualifiedFormProtected {other : String → Prop} (name : String) (hn : other name)
    {recognized isProtected equal} (h : A08.p2 (other := other) recognized isProtected equal) :
    recognized (.«иная» ⟨name, hn⟩) ∧ isProtected (.«иная» ⟨name, hn⟩) :=
  h.1 _

-- В условном деле есть соглашение по ст. 78 ч. 3 о передаче полномочия
-- федеральному органу. Обе роли проверяются на одних и тех же фактах.
private inductive Executive | regional | federal
private def exercisesInCapacity (_ : Unit) (body : Executive) : A11.Capacity → Prop
  | .regionalAuthority => body = .regional
  | .delegatedPower => body = .federal

theorem delegatedPowerCompatible :
    A11.p2 (fun (_ : Unit) b => b = Executive.regional) exercisesInCapacity ∧
    exercisesInCapacity () .federal .delegatedPower ∧
    ¬ exercisesInCapacity () .federal .regionalAuthority :=
  ⟨fun _ _ => Iff.rfl, rfl, Executive.noConfusion⟩

theorem democracyRequired : ¬ A01.p1 False True True True := fun h => h.1
theorem highestValueRequired : ¬ A02.article False (fun _ _ => True) := fun h => h.1
theorem peopleHoldSovereignty : ¬ A03.p1 () (fun _ => False) (fun _ => True) := fun h => h.1
theorem localChannelRequired :
    ¬ A03.p2 (fun c => match c with | .«органыМестногоСамоуправления» => False | _ => True) :=
  fun h => h .«органыМестногоСамоуправления»
theorem freeElectionsRequired :
    ¬ A03.p3 (fun e => match e with | .«свободныеВыборы» => False | _ => True) :=
  fun h => h .«свободныеВыборы»
theorem appropriationProsecuted :
    ¬ A03.p4 (fun _ : Unit => True)
      (fun o => match o with | .«присвоениеВластныхПолномочий» => False | _ => True) :=
  fun h => h.2 .«присвоениеВластныхПолномочий»
theorem sovereigntyRequiredInside :
    ¬ A04.p1 (fun _ : Unit => True) (fun _ => False) := fun h => h () trivial
theorem federalLawSupreme :
    ¬ A04.p2 (fun _ : Unit => True)
      (fun i _ => match i with | .«федеральныйЗакон» => False | _ => True) :=
  fun h => h () trivial .«федеральныйЗакон»
theorem inviolabilityRequired : ¬ A04.p3 True False := fun h => h.2
theorem distinctSubjectsEqual :
    ¬ A05.p1 id (fun _ => True) (fun x y => x = y) :=
  fun h => A05.Kind.noConfusion (h.2.2 .«край» .«область»)
theorem kraiHasCharter : A05.foundingAct .«край» = .«устав» := rfl
theorem selfDeterminationRequired :
    ¬ A05.p3 (fun f => match f with | .«самоопределениеНародов» => False | _ => True) :=
  fun h => h .«самоопределениеНародов»
theorem distinctSubjectsEqualBeforeFederalBody :
    ¬ A05.p4 (fun (x y : Bool) (_ : Unit) => x = y) := fun h => Bool.noConfusion (h false true ())
theorem citizensRightsRequired :
    ¬ A06.p2 (fun _ : Unit => True) (fun _ => True) (fun _ => False) (fun _ => True) :=
  fun h => (h () trivial trivial).1

-- Оба лица — граждане, только одно находится в России. Допускаем модель,
-- в которой гарантии именно этой части установлены только для него.
theorem territorialScope :
    A06.p2 (fun _ : Bool => True) (fun x => x = true)
      (fun x => x = true) (fun x => x = true) :=
  fun _ _ inside => ⟨inside, inside⟩

theorem localGovernmentGuarantee :
    ¬ A12.article True False (fun _ : Unit => False) (fun _ => True) (fun _ : Unit => False) (fun _ => False) :=
  fun h => h.2.1

theorem multipartyRequired :
    ¬ A13.p3 True False :=
  fun h => h.2

theorem socialHatredGround :
    A13.p5 .«совместно» ⟨false,false,false,false,true,false,false,false⟩ ⟨false,false,false,false,false,false,false,false⟩ .«создание» = true := by decide

theorem religiousSeparationRequired :
    ¬ A14.p2 (fun _ : Unit => False) (fun _ _ => True) :=
  fun h => h.1 ()

theorem directEffectRequired :
    ¬ A15.p1 True False (fun _ : Unit => True) (fun _ => True) (fun _ : Unit => True) (fun _ => True) :=
  fun h => h.2.1

theorem statutesMustBeObserved :
    ¬ A15.p2 (fun _ t => match t with | .«конституция» => True | .«законы» => False) :=
  fun h => h .«гражданин» .«законы»

theorem chapterOneFoundations :
    ¬ A16.p1 (fun _ : Unit => True) (fun _ => False) (fun _ _ : Unit => False) (fun _ => False) (fun _ => False) :=
  fun h => h.1 () trivial

theorem otherProvisionsMustConform :
    ¬ A16.p2 (fun _ : Unit => True) (fun _ => False) :=
  fun h => h () trivial

end Constitution.ChapterOne.Checks
