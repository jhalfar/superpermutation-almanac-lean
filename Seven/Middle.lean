import LowerBounds.J16Search
import LowerBounds.J16Tables

namespace SuperpermLowerBounds.Seven
open T5901J

def sevenRules : J16.Rules :=
  ⟨[(J15.negInf,1000000000),(0,1000000000),(0,1000000000),(J15.negInf,1000000000)],
    true,0,10,19,40,9⟩

def sevenGates : List (Nat × Nat × Nat) := [(0,8,7),(0,12,5),(0,18,3)]

def sevenPart (a b : Nat) : Bool :=
  J16.jSearch 7 DJ DRj [(2,0,0),(0,8,70),(0,8,70),(2,0,0)]
    sevenRules 62 70 3 400 sevenGates a b

end SuperpermLowerBounds.Seven
