import FiveJ.Search
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven.Merit
open Balance PS KS T5901

def fee (np : Nat) := if np = 2 then 1 else 2
def unit (np : Nat) := if np = 2 then 7 else 5
def base (np : Nat) := ceiling 7 (fee np) (unit np) (capF D16tab)
def tableA := tab2 8 85 (base 2)
def tableB := tab2 8 85 (base 3)

def lookup (np : Nat) :=
  if np = 2 then look2 8 85 tableA (base 2)
  else look2 8 85 tableB (base 3)

@[inline] def approve (np kind i c t r d : UInt32) (a : Int64) (b : UInt32) : Bool :=
  if i+1 == np then true
  else pass 6 (fee np.toNat) (unit np.toNat) np.toNat (fun _ => c.toNat)
    (lookup np.toNat) kind.toNat i.toNat t.toNat r.toNat d.toNat a.toInt b.toNat

@[inline] def leave (np i t r d : UInt32) (a : Int64) (b : UInt32) : Bool :=
  if i+1 == np then true
  else close 6 (fee np.toNat) (unit np.toNat) np.toNat i.toNat t.toNat r.toNat d.toNat a.toInt b.toNat

end SuperpermLowerBounds.Seven.Merit
