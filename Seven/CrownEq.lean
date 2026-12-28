import Seven.CrownGate
import Seven.CrownSound
import Seven.FuseScalar

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

theorem crown_lo (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) :
    crownLower lo hi a gs = fuseLower lo hi a gs :=
  congrArg (fun f => f D16tab (clipped (a-1)) [(8,0,0),(0,lo,hi)]
    (lowOptions a) 46 89 1 256 gs true) ScalarJ16.Crown.search_eq

end SuperpermLowerBounds.Seven.Paid
