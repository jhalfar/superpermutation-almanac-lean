import Seven.BoughGo
import Seven.TiltA
import Seven.PaidTests

namespace SuperpermLowerBounds.Seven.Paid
open T5901

def twigA (a b h lo hi l r : Nat) : Bool :=
  SeedJ16.Bough.jSearch
    D16tab closedRow [(0,lo,hi),(8,0,0)]
    (tiltRules a b h) 46 89 1 256 [(1,4,13),(1,9,7)] true l r

end SuperpermLowerBounds.Seven.Paid
