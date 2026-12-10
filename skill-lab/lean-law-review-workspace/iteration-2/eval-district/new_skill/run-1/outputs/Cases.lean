def appointmentOnly : Act → Bool
  | .appoint => true
  | .dismiss => false

def dismissalOnly : Act → Bool
  | .appoint => false
  | .dismiss => true
