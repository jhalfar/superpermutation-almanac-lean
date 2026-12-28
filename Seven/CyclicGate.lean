import Seven.ScalarTests
import Seven.Cyclic

namespace SuperpermLowerBounds.Seven.Paid
open T5901

def cyclicUpper (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  ScalarJ16.Cyclic.jSearch D16tab closedRow [(0,16,23),(8,0,0)]
    (Djokovic.rules 10) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
