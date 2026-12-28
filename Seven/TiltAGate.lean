import Seven.TiltA
import Seven.PaidTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901

def tiltedA (a b h lo hi : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  SeedJ16.PriceA.jSearch D16tab closedRow [(0,lo,hi),(8,0,0)]
    (tiltRules a b h) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
