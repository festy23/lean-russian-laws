theorem originalDisablesDismissal : defaultPower appointmentOnly .dismiss = false := rfl
theorem originalDisablesAppointment : defaultPower dismissalOnly .appoint = false := rfl
#print axioms unchanged
#print axioms originalDisablesDismissal
#print axioms originalDisablesAppointment
