import LowerBounds.FastJ16Search
import LowerBounds.J16Tables
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Mixed
open T5901J

def lowOptions (a : Int) : J16.Rules :=
  ⟨[(-1000,1000),(-1000,a-1)],false,0,10,15,30,9⟩

def lowGates : List (Nat × Nat × Nat) := [(0,9,13),(0,15,7)]

def lowTest (PR : List Nat) (lo : Nat) (a : Int) (l r : Nat) : Bool :=
  FastJ16.jSearch T5901.D16tab PR [(8,0,0),(0,lo,lo+7)]
    (lowOptions a) 46 89 1 256 lowGates true l r

end SuperpermLowerBounds.Seven.Mixed
