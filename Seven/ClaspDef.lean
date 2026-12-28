import Seven.PocketDef

/- The weight of the rest of the first piece must work both for the
   required gain and for the reversal bound. A prefix of that rest can
   use only part of the same weight. -/
namespace SuperpermLowerBounds.Seven.Clasp
open J15 J16
open Pocket (cap allowance zeroTable)

def boundAt (P : Nat → Nat → Nat) (t w : Nat) : Int :=
  pval P zeroTable 6 (t+1,0,0) w

def floorAt (lim : Nat → Nat → Int) (u j : Nat) : Int :=
  let t := u / 56
  let v : Int := u % 56
  minUp (fun k => 17 * max 1 (v - lim t k) + 8*(k:Int)) j

def demand (b : Nat) (next : Int) : Int :=
  if b = 0 then 1 else min 55 (max 1 ((b:Int) - next))

def tariff (lim back : Nat → Nat → Int) (nx : Nat → Int) (u w : Nat) : Int × Int :=
  let t := u / 56
  let b := u % 56
  let early := minUp (fun j =>
    let v := demand b (nx (w-j))
    if v ≤ lim t j then 17*v-8*(j:Int) else 1000000000) w
  let late := minUp (fun j =>
    let v := demand b (nx (w-j))
    if v ≤ lim t j then back (56*t+v.toNat) j-8*(j:Int) else 1000000000) w
  (early, late)

def rates (P : Nat → Nat → Nat) (nx : Nat → Int) :=
  tariff (boundAt P) (floorAt (boundAt P)) nx

def index (t : Nat) (need : Int) : Nat := 56*t + min 55 need.toNat

def strong (P : Nat → Nat → Nat) (nx : Nat → Int) (e t w : Nat)
    (need f pm pM : Int) : Bool :=
  let z := f - 66*(e:Int)
  let pair := rates P nx (index (7-t-e) (need+5*(e:Int))) (w-6*e)
  decide (0 ≤ min pm z) ||
  decide (pair.1 - 132*(e:Int) ≤ max pM z + min pm z - f) ||
  decide (pair.2 ≤ min pm z)

def reverseCut (e t r d : Nat) (pm pM : Int) : Bool :=
  strong cap allowance e t (84-(d+6*t)) (50-vOf 6 t r d) (potF 17 25 66 0 t r d) pm pM

def test (e : Nat) (i t r d : UInt32) (pm pM : Int64) : Bool :=
  if i == 0 then reverseCut e t.toNat r.toNat d.toNat pm.toInt pM.toInt else true

end SuperpermLowerBounds.Seven.Clasp
