import FareGo
import Seven.TripleTests

namespace SuperpermLowerBounds.Seven.Dual
open T5901J T5901

def fare (l r : Nat) : Bool :=
  SeedJ16.Fare.jSearch D16tab Paid.closedRow [(0,8,8),(0,8,82),(6,0,0)]
    Paid.tripleRules 52 82 2 256 [(1,4,13),(1,9,7)] true l r

end SuperpermLowerBounds.Seven.Dual
