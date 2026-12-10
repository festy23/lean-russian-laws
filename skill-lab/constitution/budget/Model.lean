def helper (mandatory : Bool) := !mandatory
def rule (mandatory approved : Bool) : Prop := helper mandatory = true → approved = true
theorem ordinary : rule false true := fun _ => rfl
