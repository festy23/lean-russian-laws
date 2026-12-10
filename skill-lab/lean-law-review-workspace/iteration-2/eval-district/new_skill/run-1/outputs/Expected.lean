theorem dismissalRetained : defaultPower appointmentOnly .dismiss = true := rfl
theorem appointmentRetained : defaultPower dismissalOnly .appoint = true := rfl
theorem appointmentOverridden : defaultPower appointmentOnly .appoint = false := rfl
theorem dismissalOverridden : defaultPower dismissalOnly .dismiss = false := rfl
