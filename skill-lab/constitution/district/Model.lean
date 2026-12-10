inductive Act | appoint | dismiss deriving DecidableEq
def defaultPower (special : Act → Bool) (_a : Act) := !(special .appoint || special .dismiss)
theorem unchanged : defaultPower (fun _ => false) .dismiss = true := rfl
