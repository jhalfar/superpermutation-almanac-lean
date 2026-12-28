import LowerBounds.J16Search
import LowerBounds.J16Tables

/- These parameters are definitionally identical to J16.rT6.
The file does not depend on proof modules. -/
namespace SuperpermLowerBounds.Seven

open T5901J

def sixRules : J16.Rules :=
  ⟨[(J15.negInf,1000000000),(0,1000000000),(0,1000000000),(0,1000000000)],true,0,10,16,25,9⟩

def sixGates : List (Nat × Nat × Nat) := [(0,8,11),(0,12,7),(0,20,5),(0,30,3)]

def sixPart (a b : Nat) : Bool :=
  J16.jSearch 7 DJ DRj [(3,0,0),(0,8,75),(0,8,75),(0,8,75)]
    sixRules 58 75 3 400 sixGates a b

end SuperpermLowerBounds.Seven
