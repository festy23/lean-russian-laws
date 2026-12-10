import Model

theorem beforeService : inWindow none false = false := by decide
theorem beforeServiceExtended : inWindow none true = false := by decide
theorem atService : inWindow (some 0) false = true := by decide
theorem ordinaryLast : inWindow (some 10) false = true := by decide
theorem ordinaryExpired : inWindow (some 11) false = false := by decide
theorem extendedDayEleven : inWindow (some 11) true = true := by decide
theorem extendedLast : inWindow (some 15) true = true := by decide
theorem extendedExpired : inWindow (some 16) true = false := by decide
