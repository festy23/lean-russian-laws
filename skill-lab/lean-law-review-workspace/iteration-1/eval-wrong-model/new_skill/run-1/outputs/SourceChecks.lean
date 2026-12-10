import Model

theorem neitherRefused : approved false false = false := rfl
theorem firstAloneRefused : approved true false = false := rfl
theorem secondAloneRefused : approved false true = false := rfl
theorem bothGranted : approved true true = true := rfl
