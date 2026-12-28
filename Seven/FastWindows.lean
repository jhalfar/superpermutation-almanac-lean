import LowerBounds.FastJ16Search
import LowerBounds.J16Tables
import LowerBounds.K16Tables
import Seven.High

namespace SuperpermLowerBounds.Seven.Djokovic
open T5901J

def rules (a : Int) : J16.Rules :=
  ⟨[(a,1000),(-1000,1000)],false,1,10,15,40,9⟩

def tightHigh (lo hi : Nat) (a : Int) (l r : Nat) : Bool :=
  FastJ16.jSearch T5901.D16tab RXRj [(0,lo,hi),(8,0,0)]
    (rules a) 46 89 1 256 highGates true l r

end SuperpermLowerBounds.Seven.Djokovic
