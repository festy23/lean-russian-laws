import Model

theorem countedBeforeLimit : counted 6 = true := rfl
theorem countedAtLimit : counted 7 = true := rfl
theorem rejectedAfterLimit : counted 8 = false := rfl

#print axioms seventh
#print axioms countedBeforeLimit
#print axioms countedAtLimit
#print axioms rejectedAfterLimit
