import Seven.TreeReceipt
import Seven.BankTests

namespace SuperpermLowerBounds.Seven.Prefix
open J15 Paid

def bankIds : List Nat := []

set_option maxHeartbeats 3200000 in
theorem bankClosed (i : Nat) (h : i ∈ bankIds) : saved1 i (i+1) = false := by
  simp [bankIds] at h

end SuperpermLowerBounds.Seven.Prefix
