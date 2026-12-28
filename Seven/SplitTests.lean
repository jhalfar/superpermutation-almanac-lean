import Seven.PaidTests
import Seven.RimWindows

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

def clipped (c : Nat) : List Nat :=
  (List.range 97).map fun i => min (closedRow.getD i 0) (i+c)

def upperTest (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  RimJ16.jSearch D16tab closedRow [(0,lo,hi),(8,0,0)]
    (Djokovic.rules a) 46 89 1 256 gs true l r

def lowerTest (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  RimJ16.jSearch D16tab (clipped (a-1)) [(8,0,0),(0,lo,hi)]
    (lowOptions a) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
