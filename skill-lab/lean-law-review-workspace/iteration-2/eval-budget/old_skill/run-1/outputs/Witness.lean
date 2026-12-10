import Model

theorem ordinaryApproved : rule false true := ordinary
theorem ordinaryUnapprovedExcluded : ¬ rule false false := by simp [rule, helper]
theorem budgetUnapprovedAllowed : rule true false := by simp [rule, helper]
theorem budgetApprovedAllowed : rule true true := by simp [rule, helper]

#print axioms ordinary
#print axioms budgetApprovedAllowed
#print axioms budgetUnapprovedAllowed
#print axioms ordinaryUnapprovedExcluded
