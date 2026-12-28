import Seven.PocketDef

namespace SuperpermLowerBounds.Seven.Pocket
open PS J15 J16

def reverseCut (e t r d : Nat) (pm pM : Int) : Bool :=
  prevOk (segF cap 6 17 25 66) allowance 6 17 25 66 e (potF 17 25 66 0 t r d)
    pm pM (7-t) (50 - vOf 6 t r d) (84 - (d + 6*t))

def test (e : Nat) (i t r d : UInt32) (pm pM : Int64) : Bool :=
  if i == 0 then reverseCut e t.toNat r.toNat d.toNat pm.toInt pM.toInt else true

end SuperpermLowerBounds.Seven.Pocket
