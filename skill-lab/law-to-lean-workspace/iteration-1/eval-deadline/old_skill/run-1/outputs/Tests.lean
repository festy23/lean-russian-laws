import Model

example : inWindow none false = false := by decide
example : inWindow none true = false := by decide
example : inWindow (some 0) false = true := by decide
example : inWindow (some 10) false = true := by decide
example : inWindow (some 11) false = false := by decide
example : inWindow (some 11) true = true := by decide
example : inWindow (some 15) true = true := by decide
example : inWindow (some 16) true = false := by decide
