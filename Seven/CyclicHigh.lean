import Seven.CyclicGate

namespace SuperpermLowerBounds.Seven.Paid
open T5901

/-- The upper half of a window with the search of `Seven.Cyclic`; `cyclicUpper` is the case 16 23 10. -/
def cyclicHigh (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  ScalarJ16.Cyclic.jSearch D16tab closedRow [(0,lo,hi),(8,0,0)]
    (Djokovic.rules a) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
