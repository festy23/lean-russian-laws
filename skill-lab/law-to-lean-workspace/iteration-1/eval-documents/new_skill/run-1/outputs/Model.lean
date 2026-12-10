namespace Article2

structure Facts (Authority Person Document : Type) where
  holds : Authority → Document → Bool
  concerns : Document → Person → Bool
  classified : Document → Bool

variable {A P D : Type}

def dutyUnderArticle2 (f : Facts A P D) (a : A) (p : P) (d : D) : Prop :=
  f.holds a d = true ∧ f.concerns d p = true ∧ f.classified d = false

def checkArticle2 (f : Facts A P D) (a : A) (p : P) (d : D) : Bool :=
  f.holds a d && f.concerns d p && !f.classified d

theorem check_correct (f : Facts A P D) (a : A) (p : P) (d : D) :
    checkArticle2 f a p d = true ↔ dutyUnderArticle2 f a p d := by
  simp [checkArticle2, dutyUnderArticle2, and_assoc]

theorem secrecyExcludes (f : Facts A P D) (a : A) (p : P) (d : D)
    (h : f.classified d = true) : ¬ dutyUnderArticle2 f a p d := by
  intro obligation
  have contradiction := obligation.2.2
  simp [h] at contradiction

inductive Authority | archive | department deriving DecidableEq
inductive Person | anna | boris deriving DecidableEq
inductive Document | report | annex deriving DecidableEq

def caseFacts : Facts Authority Person Document where
  holds a _ := a == .archive
  concerns _ p := p == .anna
  classified d := d == .annex

theorem archiveReport : checkArticle2 caseFacts .archive .anna .report = true := by decide
theorem archiveAnnex : checkArticle2 caseFacts .archive .anna .annex = false := by decide
theorem departmentReport : checkArticle2 caseFacts .department .anna .report = false := by decide
theorem borisReport : checkArticle2 caseFacts .archive .boris .report = false := by decide

end Article2

#print axioms Article2.check_correct
#print axioms Article2.secrecyExcludes
#print axioms Article2.archiveReport
#print axioms Article2.archiveAnnex
#print axioms Article2.departmentReport
#print axioms Article2.borisReport
