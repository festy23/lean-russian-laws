import President
import Government

namespace Constitution.CollisionInstitutions

open Parliament

/-- Only the positive grounds in the first sentence of 105(4), read in isolation.
A false value means that neither ground supplied by that sentence is present. -/
def approvalGround105 : A105.CouncilOutcome → Bool
  | .voted v => majority v.tally
  | .notConsideredIn14Days => true
  | .pending | .rejected => false

/-- One federal law already adopted by the Duma and sent to the Council.
The outcome and topics refer to that law in the same proceeding. -/
structure CouncilCase where
  topics : List A106.Topic
  outcome : A105.CouncilOutcome

def reviewRequired106 (c : CouncilCase) := A106.article true c.topics

def approvalUnderCourtReading (c : CouncilCase) :=
  A105.deemedApproved (reviewRequired106 c) c.outcome

/-- The approved-by-silence result changes precisely on this branch. -/
theorem readingsDifferExactly (c : CouncilCase) :
    approvalGround105 c.outcome ≠ approvalUnderCourtReading c ↔
      reviewRequired106 c = true ∧ c.outcome = .notConsideredIn14Days := by
  obtain ⟨topics, outcome⟩ := c
  cases outcome <;> cases h : A106.article true topics <;>
    simp [approvalGround105, approvalUnderCourtReading, reviewRequired106, A105.deemedApproved, h]

def silentBudget : CouncilCase := ⟨[.federalBudget], .notConsideredIn14Days⟩

theorem budgetAtEndOfFourteenDays :
    approvalGround105 silentBudget.outcome = true ∧ reviewRequired106 silentBudget = true ∧
    approvalUnderCourtReading silentBudget = false := by decide

theorem silentUnlistedMatter :
    let c : CouncilCase := ⟨[.other], .notConsideredIn14Days⟩
    approvalGround105 c.outcome = true ∧ reviewRequired106 c = false ∧
    approvalUnderCourtReading c = true := by decide

/-- 111(4) supplies an appointment duty and a dissolution ground.
109(5) blocks exercise of that ground in a nationwide state of emergency. -/
theorem rejectionDuringNationwideEmergency :
    Government.A111.p4 True True True ∧
    A109.p1 .article111 True false false false true false False := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · simp [A109.p1, A109.p5]

theorem appointmentStillRequiredAfterThirdRejection :
    ¬ Government.A111.p4 True False True := fun h => (h trivial).1

/-- If the ground in 111(4) is treated as an unconditional final power, both
articles cannot hold with that same final power in this case. -/
theorem unconditionalDissolutionMisreadsThePair (appointment finalPower : Prop) :
    ¬ (Government.A111.p4 True appointment finalPower ∧
       A109.p1 .article111 True false false false true false finalPower) := by
  rintro ⟨appointmentRule, dissolutionRule⟩
  exact Bool.noConfusion (dissolutionRule.mp ((appointmentRule trivial).2)).2.2.2.2

private def seatEnd : President.EndReason → A95.TermEnd
  | .termExpiry => .expiry
  | .resignation => .resignation
  | .lastingInabilityForHealth | .removal => .other

/-- Health-related incapacity qualifies for former-presidential immunity under
92.1(1) but is not a ground for the lifetime Senate seat under 95(2)(b). -/
theorem incapacityHasDifferentConsequences :
    let reason := President.EndReason.lastingInabilityForHealth
    President.A92_1.covered reason = true ∧ A95.formerPresidentSeat (seatEnd reason) = false := by decide

end Constitution.CollisionInstitutions
