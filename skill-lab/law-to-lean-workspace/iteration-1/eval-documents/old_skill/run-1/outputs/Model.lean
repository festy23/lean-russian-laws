namespace Article2

inductive Authority | north | south deriving DecidableEq
inductive Person | anna | boris deriving DecidableEq
inductive Document | letter | report deriving DecidableEq

structure Case where
  held : Authority → Document → Prop
  concerns : Document → Person → Prop
  classified : Document → Prop

/-- Обязанность органа предоставить этому человеку доступ к данному документу
    исключительно по основанию учебной статьи 2. -/
def owesAccess (c : Case) (a : Authority) (p : Person) (d : Document) : Prop :=
  c.held a d ∧ c.concerns d p ∧ ¬ c.classified d

theorem duty (c : Case) (a : Authority) (p : Person) (d : Document)
    (h : c.held a d) (r : c.concerns d p) (u : ¬ c.classified d) :
    owesAccess c a p d := ⟨h, r, u⟩

theorem exception (c : Case) (a : Authority) (p : Person) (d : Document)
    (s : c.classified d) : ¬ owesAccess c a p d := fun h => h.2.2 s

/-- У северного органа оба документа. У южного только отчёт.
    Оба документа касаются Анны. Отчёт засекречен. -/
def sample : Case where
  held a d := a = .north ∨ d = .report
  concerns _ p := p = .anna
  classified d := d = .report

theorem documentsAtOneAuthority :
    Document.letter ≠ .report ∧
    sample.held .north .letter ∧ sample.held .north .report ∧
    owesAccess sample .north .anna .letter ∧ ¬ owesAccess sample .north .anna .report := by
  unfold owesAccess
  simp [sample]

theorem authoritiesInOneCase :
    Authority.north ≠ .south ∧ sample.held .south .report ∧
    owesAccess sample .north .anna .letter ∧ ¬ owesAccess sample .south .anna .letter := by
  unfold owesAccess
  simp [sample]

theorem personsInOneCase :
    owesAccess sample .north .anna .letter ∧ ¬ owesAccess sample .north .boris .letter := by
  unfold owesAccess
  simp [sample]

end Article2

#print axioms Article2.duty
#print axioms Article2.exception
#print axioms Article2.documentsAtOneAuthority
#print axioms Article2.authoritiesInOneCase
#print axioms Article2.personsInOneCase
