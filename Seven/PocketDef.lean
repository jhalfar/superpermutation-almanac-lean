import Seven.MeritTests

/- The second open piece need only contribute the remaining target.
   The 1/7 ordering limits that target before any classes are examined. -/
namespace SuperpermLowerBounds.Seven.Pocket
open PS J15 J16 T5901

def rules : Rules := { Paid.meritRules 2 with pa := 17, pb := 25, ph := 66 }
def specs : List (Nat × Nat × Nat) := [(8,0,0),(8,0,0)]
def cap := capF D16tab
def zeroTable (w : Nat) := ([] : List Nat).getD w 0

def allowance (y : Nat) : Int :=
  min (bestF cap zeroTable 6 [(8,0,0)] y) ((19 + y / 7 : Nat) : Int)

end SuperpermLowerBounds.Seven.Pocket
