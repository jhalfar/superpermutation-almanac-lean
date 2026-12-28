import Seven.ScalarTests
import Seven.ScalarRide

namespace SuperpermLowerBounds.Seven.Paid
open T5901J T5901 Mixed

def rideUpper (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  ScalarJ16.Ride.jSearch D16tab closedRow [(0,lo,hi),(8,0,0)]
    (Djokovic.rules a) 46 89 1 256 gs true l r

def rideLower (lo hi a : Nat) (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  ScalarJ16.Ride.jSearch D16tab (clipped (a-1)) [(8,0,0),(0,lo,hi)]
    (lowOptions a) 46 89 1 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
