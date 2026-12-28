import LowerBounds.RimJ16Search
import Seven.FastWindows
import Seven.LowWindows
import LowerBounds.J16Tables
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J

def rimLow (PR : List Nat) (lo : Nat) (a : Int) (l r : Nat) : Bool :=
  RimJ16.jSearch T5901.D16tab PR [(8,0,0),(0,lo,lo+7)]
    (lowOptions a) 46 89 1 256 lowGates true l r

end SuperpermLowerBounds.Seven.Mixed
