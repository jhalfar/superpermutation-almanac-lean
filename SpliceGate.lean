import NineGate
import RimGate
import Seven.SeedFuse
import Seven.RimFuse

namespace SuperpermLowerBounds.Seven.Dual
open T5901J T5901

def nineFuse (l r : Nat) : Bool :=
  SeedJ16.Fuse.jSearch D16tab Paid.closedRow [(0,9,15),(0,9,82),(6,0,0)]
    Paid.tripleRules 52 82 2 256 [] true l r

def rimFuse (i : Nat) : Bool :=
  RimJ16.Fuse.jSearch D16tab Paid.closedRow (specs i) (rules i)
    52 82 2 256 [] true 0 1

def upperFuse (l r : Nat) : Bool := (List.range' l (r-l)).any fun t => rimFuse (t+16)

end SuperpermLowerBounds.Seven.Dual
