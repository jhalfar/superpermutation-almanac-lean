import HingeBridge
import CheckD8Peak

namespace SuperpermLowerBounds.Seven.Ports.Hinge

theorem upper8_peak : K16.K8 := by
  refine finishPeak8 (ds:=0) (nt:=1) (by decide) ?_
  exact fun tp ht => ⟨0, 1, Nat.zero_le tp, ht, Native.CheckD8Peak⟩

end SuperpermLowerBounds.Seven.Ports.Hinge
