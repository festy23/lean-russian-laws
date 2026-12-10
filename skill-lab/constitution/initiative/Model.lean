def initiative (n : Nat) := decide (3*n ≥ 450)
theorem enough : initiative 150 = true := rfl
