import Seven.TripleTests
import Seven.RimRide

namespace SuperpermLowerBounds.Seven.Dual
open T5901J T5901

def specs (i : Nat) : List (Nat × Nat × Nat) :=
  [(0,if i = 15 then 8 else i,i),(0,16,82),(6,0,0)]

def rules (i : Nat) : J16.Rules :=
  ⟨[(max 7 (Int.ofNat ((3*i-10)/5)),1000),(7,1000),(-1000,1000)],true,2,10,16,43,9⟩

def rim (i : Nat) : Bool :=
  RimJ16.Ride.jSearch D16tab Paid.closedRow (specs i) (rules i)
    52 82 2 256 [] true 0 1

def upper (l r : Nat) : Bool := (List.range' l (r-l)).any fun t => rim (t+16)

end SuperpermLowerBounds.Seven.Dual
