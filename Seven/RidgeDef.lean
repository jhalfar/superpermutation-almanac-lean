import Seven.PocketDef

namespace SuperpermLowerBounds.Seven.Ridge
open J15 J16
open Pocket (cap allowance zeroTable)

def supply (P : Nat → Nat → Nat) (nx : Nat → Int) (t w : Nat) :=
  bestStep P zeroTable 6 (t+1,0,0) nx w

def floorAfter (P : Nat → Nat → Nat) (nx : Nat → Int) (t w : Nat) (need : Int) : Int :=
  minUp (fun j => 17 * max 1 (need - supply P nx t (w-j)) - 8 * (j:Int)) w

def strong (P : Nat → Nat → Nat) (nx : Nat → Int) (e t : Nat)
    (w : Nat) (need f pm pM : Int) : Bool :=
  let seg := segF P 6 17 25 66
  let tl := 7 - t
  if e = 0 then
    decide (0 ≤ min pm f) ||
    decide (cn1F nx 17 25 need w ≤ max pM f + min pm f - f) ||
    decide (max (a2pF seg nx 17 25 tl need w) (floorAfter P nx tl w need) ≤ min pm f)
  else
    decide (0 ≤ min pm (f-66)) ||
    decide (cn1F nx 17 25 (need+5) (w-6) - 132 ≤ max pM (f-66) + min pm (f-66) - f) ||
    decide (max (a2pF seg nx 17 25 (tl-1) (need+5) (w-6))
      (floorAfter P nx (tl-1) (w-6) (need+5)) ≤ min pm (f-66))

def reverseCut (e t r d : Nat) (pm pM : Int) : Bool :=
  strong cap allowance e t (84-(d+6*t)) (50-vOf 6 t r d) (potF 17 25 66 0 t r d) pm pM

def test (e : Nat) (i t r d : UInt32) (pm pM : Int64) : Bool :=
  if i == 0 then reverseCut e t.toNat r.toNat d.toNat pm.toInt pM.toInt else true

end SuperpermLowerBounds.Seven.Ridge
