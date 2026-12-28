import Seven.ScalarTests
import Seven.ScalarFuse

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

def fuseLower (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  ScalarJ16.Fuse.jSearch D16tab (clipped (a-1)) [(8,0,0),(0,lo,hi)]
    (lowOptions a) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
