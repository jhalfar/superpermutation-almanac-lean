import Seven.Bound9
import Seven.SeedsTests
import LowerBounds.SeedJ16Sound
import Seven.Rings
import Seven.TripleGuard
import Seven.TripleTests
import Seven.PricesSound

namespace SuperpermLowerBounds.Seven
open J15 Paid

namespace Prefix

theorem start (f : Nat → Nat → Bool) : Cov 0 f := by
  intro i hi
  exact False.elim (Nat.not_lt_zero i hi)

theorem add {f : Nat → Nat → Bool} {a b : Nat} (h : Cov a f) (hn : f a b = false) :
    Cov b f := by
  intro i hi
  by_cases ha : i < a
  · exact h i ha
  exact ⟨a,b,Nat.le_of_not_lt ha,hi,hn⟩

end Prefix
end SuperpermLowerBounds.Seven
