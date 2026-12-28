import LowerBounds.RimJ16Search
import LowerBounds.J16Tables
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901

def closedRow : List Nat :=
  (List.range 97).map fun d => min (RXRj.getD d 0) ((D16tab.headD []).getD d 0)

def thirdRules : J16.Rules :=
  ⟨[(7,1000),(-1000,1000),(7,1000)],true,1,10,16,43,9⟩
def fourthRules : J16.Rules :=
  ⟨[(7,1000),(-1000,1000),(-1000,1000)],false,1,10,16,43,1⟩

def third (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  RimJ16.jSearch D16tab closedRow [(0,8,82),(6,0,0),(0,8,82)] thirdRules 52 82 2 256 gs true l r

def fourth (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  RimJ16.jSearch D16tab closedRow [(0,8,77),(5,0,0),(5,0,0)] fourthRules 56 77 2 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
