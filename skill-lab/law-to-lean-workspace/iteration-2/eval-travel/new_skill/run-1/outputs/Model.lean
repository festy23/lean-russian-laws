/-- Гарантии из ч. 2 ст. 27 Конституции РФ в порядке выезда и возвращения. -/
def travel (citizen : Bool) : Bool × Bool :=
  (true, citizen)

theorem departureForEveryone (citizen : Bool) : (travel citizen).1 = true := rfl

theorem returnExactlyForCitizen (citizen : Bool) :
    (travel citizen).2 = true ↔ citizen = true := Iff.rfl

theorem citizenCase : travel true = (true, true) := by decide
theorem nonCitizenCase : travel false = (true, false) := by decide

#print axioms departureForEveryone
#print axioms returnExactlyForCitizen
#print axioms citizenCase
#print axioms nonCitizenCase
