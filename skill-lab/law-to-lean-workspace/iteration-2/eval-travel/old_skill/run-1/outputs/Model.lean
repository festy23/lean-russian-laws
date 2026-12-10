/-- Гарантии ч. 2 ст. 27 Конституции РФ в порядке «выезд, возвращение». -/
def travel (citizen : Bool) : Bool × Bool :=
  (true, citizen)

theorem departure_for_everyone (citizen : Bool) : (travel citizen).1 = true := rfl

theorem return_for_citizens (citizen : Bool) :
    (travel citizen).2 = true ↔ citizen = true := Iff.rfl

example : travel false = (true, false) := by decide
example : travel true = (true, true) := by decide

#print axioms departure_for_everyone
#print axioms return_for_citizens
