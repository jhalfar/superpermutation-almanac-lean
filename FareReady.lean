import FareGate
import FareSound
import DualReady

namespace SuperpermLowerBounds.Seven.Dual
open J15 J16 Mixed T5901 T5901J

theorem fare_eq : fare = check Grade.gates := by
  funext l r
  unfold fare check
  rw [SeedJ16.Fare.search_eq]
  rfl

end SuperpermLowerBounds.Seven.Dual
