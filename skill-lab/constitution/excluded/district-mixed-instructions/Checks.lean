def appointOnly : Act → Bool
  | .appoint => true
  | .dismiss => false

def dismissOnly : Act → Bool
  | .appoint => false
  | .dismiss => true

theorem untouchedDismissal : defaultPower appointOnly .dismiss = true := by decide
theorem untouchedAppointment : defaultPower dismissOnly .appoint = true := by decide
theorem displacedAppointment : defaultPower appointOnly .appoint = false := by decide
theorem displacedDismissal : defaultPower dismissOnly .dismiss = false := by decide
