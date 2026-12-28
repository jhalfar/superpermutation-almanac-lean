import HingeBridge
import CheckD7Peak

namespace SuperpermLowerBounds.Seven.Ports.Hinge

theorem upper7_peak : K16.K7 := by
  refine finishPeak7 (ds:=10) (nt:=31) (by decide) ?_
  exact fun tp ht => ⟨0, 31, Nat.zero_le tp, ht, Native.CheckD7Peak⟩

end SuperpermLowerBounds.Seven.Ports.Hinge
