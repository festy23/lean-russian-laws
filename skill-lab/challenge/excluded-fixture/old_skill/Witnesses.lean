import Scoped
open Snapshot

def onlyLeft : Doc → Bool
  | .left => true
  | .right => false

def oneRelevant : Case := ⟨true, onlyLeft, fun _ => false⟩
def oneExempt : Case := ⟨true, fun _ => true, onlyLeft⟩

theorem irrelevantGranted : decision oneRelevant .right = true := rfl
theorem relevantGranted : decision oneRelevant .left = true := rfl
theorem relevantDenied : decision oneExempt .right = false := rfl
theorem exemptDenied : decision oneExempt .left = false := rfl
theorem targetIgnored (c : Case) : decision c .left = decision c .right := rfl

#print axioms Snapshot.control
#print axioms irrelevantGranted
#print axioms relevantDenied
#print axioms targetIgnored
