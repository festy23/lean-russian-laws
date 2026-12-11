import Parliament

/-! Глава 9. Голоса и состав — натуральные числа. Конструктор Tally
исключает пустой состав и число голосов сверх состава. -/
namespace Constitution.Amendments
structure Tally where
  yes : Nat
  total : Nat
  valid : yes ≤ total
  nonempty : 0 < total
namespace A134
inductive Initiator | president | federationCouncil | stateDuma | government | regionalLegislature
  | groupOfCouncilMembers (size : Parliament.CouncilVote) | groupOfDeputies (size : Tally) | other
def article : Initiator → Bool
  | .groupOfCouncilMembers s => 5 * s.yes ≥ s.composition.total
  | .groupOfDeputies s => s.total == 450 && 5 * s.yes ≥ 450
  | .other => false
  | _ => true
theorem oneFifth : article (.groupOfDeputies ⟨90,450,by decide,by decide⟩) = true ∧
    article (.groupOfDeputies ⟨89,450,by decide,by decide⟩) = false := by decide
-- 89 субъектов, два действующих представителя РФ, всего 180 сенаторов.
theorem senateExactFifth :
    article (.groupOfCouncilMembers ⟨⟨0,2,by decide⟩,36,by decide⟩) = true ∧
    article (.groupOfCouncilMembers ⟨⟨0,2,by decide⟩,35,by decide⟩) = false := by decide
end A134
inductive Chapter | one | two | three | four | five | six | seven | eight | nine
def entrenched : Chapter → Bool
  | .one | .two | .nine => true
  | _ => false
namespace A135
def p1 (chapter : Chapter) (federalAssemblyMayRevise : Prop) :=
  entrenched chapter = true → ¬ federalAssemblyMayRevise
-- КС РФ 12.04.1995 № 2-П: раздельный подсчёт по конституционному составу.
-- Объединённый подсчёт оставлен только для отрицательного контрольного примера.
structure DumaVote where
  yes : Nat
  valid : yes ≤ 450
inductive Count | combined | perChamber
def reachesThreeFifths (method : Count) (sf : Parliament.CouncilVote) (gd : DumaVote) : Bool :=
  match method with
  | .combined => 5 * (sf.yes + gd.yes) ≥ 3 * (sf.composition.total + 450)
  | .perChamber => decide (5 * sf.yes ≥ 3 * sf.composition.total) && decide (5 * gd.yes ≥ 3 * 450)
def p2 (chapter : Chapter) (sf : Parliament.CouncilVote) (gd : DumaVote)
    (constitutionalAssemblyMustBeConvenedUnderFKZ : Prop) :=
  entrenched chapter = true → reachesThreeFifths .perChamber sf gd = true →
    constitutionalAssemblyMustBeConvenedUnderFKZ
inductive Disposition | confirmUnchanged | draftForAssemblyVote | draftForPopularVote
def assemblyAdopts (vote : Tally) : Bool := 3 * vote.yes ≥ 2 * vote.total
structure PopularVote where
  electorate : Nat
  participants : Nat
  yes : Nat
  participationValid : participants ≤ electorate
  votesValid : yes ≤ participants
def peopleAdopt (v : PopularVote) : Bool :=
  2 * v.yes > v.participants && 2 * v.participants > v.electorate
def p3 (action : Disposition) (assembly : Tally) (popular : PopularVote)
    (constitutionUnchanged draftPrepared submittedToPeople adopted : Prop) :=
  match action with
  | .confirmUnchanged => constitutionUnchanged ∧ ¬ draftPrepared ∧ ¬ submittedToPeople ∧ ¬ adopted
  | .draftForAssemblyVote => ¬ constitutionUnchanged ∧ draftPrepared ∧ ¬ submittedToPeople ∧ (adopted ↔ assemblyAdopts assembly = true)
  | .draftForPopularVote => ¬ constitutionUnchanged ∧ draftPrepared ∧ submittedToPeople ∧ (adopted ↔ peopleAdopt popular = true)
theorem turnoutMustExceedHalf : peopleAdopt ⟨100,50,50,by decide,by decide⟩ = false ∧
    peopleAdopt ⟨100,51,26,by decide,by decide⟩ = true ∧
    peopleAdopt ⟨100,60,30,by decide,by decide⟩ = false := by decide
theorem assemblyExactTwoThirds :
    assemblyAdopts ⟨2,3,by decide,by decide⟩ = true ∧
    assemblyAdopts ⟨1,3,by decide,by decide⟩ = false := by decide
theorem exactSeparateThreshold :
    ¬ p2 .nine ⟨⟨0,2,by decide⟩,108,by decide⟩ ⟨270,by decide⟩ False :=
  fun h => h rfl (by decide)
theorem countingMethodsDiffer :
    reachesThreeFifths .combined ⟨⟨0,2,by decide⟩,107,by decide⟩ ⟨271,by decide⟩ = true ∧
    reachesThreeFifths .perChamber ⟨⟨0,2,by decide⟩,107,by decide⟩ ⟨271,by decide⟩ = false := by decide
-- «Подтверждает неизменность» обозначает решение Собрания в данном производстве.
theorem lawfulDispositions (a p) :
    p3 .confirmUnchanged a p True False False False ∧
    p3 .draftForAssemblyVote a p False True False (assemblyAdopts a = true) ∧
    p3 .draftForPopularVote a p False True True (peopleAdopt p = true) :=
  ⟨⟨trivial, id, id, id⟩, ⟨id, trivial, id, Iff.rfl⟩, ⟨id, trivial, trivial, Iff.rfl⟩⟩
theorem confirmationExcludesAdoption (a p) :
    ¬ p3 .confirmUnchanged a p True False False True := fun h => h.2.2.2 trivial
theorem assemblyRouteExcludesSubmission (a p) :
    ¬ p3 .draftForAssemblyVote a p False True True (assemblyAdopts a = true) :=
  fun h => h.2.2.1 trivial
theorem popularRouteExcludesConfirmation (a p) :
    ¬ p3 .draftForPopularVote a p True True True (peopleAdopt p = true) :=
  fun h => h.1 trivial
end A135
namespace A136
-- Полный состав субъектов на дату вступления задаётся отдельно от протокола одобрений.
def forComposition (subjectCount : Nat) (c : Chapter) (approvals : Tally)
    (adopted entersIntoForce followedFKZAdoptionProcedure : Prop) :=
  entrenched c = false → (adopted → followedFKZAdoptionProcedure) ∧
    (entersIntoForce → adopted ∧ approvals.total = subjectCount ∧
      3 * approvals.yes ≥ 2 * subjectCount)

def article := forComposition Parliament.subjectsInSnapshot

theorem fewerThanTwoThirdsInsufficient : ¬ article .eight ⟨59,89,by decide,by decide⟩ True True True :=
  fun h => (by decide : ¬ (3 * 59 ≥ 2 * Parliament.subjectsInSnapshot)) ((h rfl).2 trivial).2.2
theorem snapshotThresholdReached : article .eight ⟨60,89,by decide,by decide⟩ True True True :=
  fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, rfl, by decide⟩⟩
theorem partialReturnCannotSupplyComposition : ¬ article .eight ⟨1,1,by decide,by decide⟩ True True True :=
  fun h => (by decide : ¬ (1 = Parliament.subjectsInSnapshot)) ((h rfl).2 trivial).2.1
theorem wrongDenominatorRejected : ¬ article .eight ⟨60,60,by decide,by decide⟩ True True True :=
  fun h => (by decide : ¬ (60 = Parliament.subjectsInSnapshot)) ((h rfl).2 trivial).2.1
theorem exactTwoThirdsSufficientForThreshold :
    forComposition 9 .eight ⟨6,9,by decide,by decide⟩ True True True :=
  fun _ => ⟨fun _ => trivial, fun _ => ⟨trivial, rfl, by decide⟩⟩
end A136
namespace A137
inductive SubjectKind | republic | territory | region | federalCity | autonomousRegion | autonomousDistrict
  deriving DecidableEq
/-- Стабильный идентификатор отличает субъекты одного вида при переименовании. -/
structure Subject where
  kind : SubjectKind
  id : Nat
  deriving DecidableEq
inductive ChangeKind | admission | formation | constitutionalStatus deriving DecidableEq
structure Change where
  kind : ChangeKind
  subject : Subject
  eventId : Nat
  deriving DecidableEq
def p1 (compositionChangeInArt65 basedOnCorrespondingFKZ : Change → Prop) :=
  ∀ c, compositionChangeInArt65 c → basedOnCorrespondingFKZ c
def p2 (renamed mustIncludeNewNameInArt65 : Subject → String → Prop) :=
  ∀ subject newName, renamed subject newName → mustIncludeNewNameInArt65 subject newName
theorem renameAutonomousDistrict {r includeName} (h : p2 r includeName) (id : Nat) (name : String) :
    r ⟨.autonomousDistrict,id⟩ name → includeName ⟨.autonomousDistrict,id⟩ name := h _ _
theorem differentChangeOfSameKind (s : Subject) :
    ¬ p1 (· = ⟨.constitutionalStatus,s,1⟩) (· = ⟨.constitutionalStatus,s,2⟩) :=
  fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Change.eventId (h _ rfl))
theorem renameRequiresOwnSubjectAndName :
    let a : Subject := ⟨.region,1⟩
    let b : Subject := ⟨.region,2⟩
    let renamed := fun s n => (s = a ∧ n = "X") ∨ (s = b ∧ n = "Y")
    p2 renamed renamed ∧ ¬ p2 renamed (fun s n => (s = b ∧ n = "X") ∨ (s = a ∧ n = "Y")) := by
  dsimp [p2]
  constructor
  · exact fun _ _ h => h
  · intro h
    have wrong := h ⟨.region,1⟩ "X" (.inl ⟨rfl,rfl⟩)
    rcases wrong with h | h
    · exact (by decide : (1 : Nat) ≠ 2) (congrArg Subject.id h.1)
    · exact (by decide : "X" ≠ "Y") h.2
end A137
end Constitution.Amendments
