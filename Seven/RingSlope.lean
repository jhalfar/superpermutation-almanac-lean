/- The first ring of a normalized joint witness obeys Cyc 7. A single
   running maximum of prefix holes per row suffices to check it at the jump. -/
namespace SuperpermLowerBounds.Seven.RingSlope

abbrev Ratio := Nat × Nat

def initial : Ratio := (0,1)

@[inline] def advance (p : Ratio) (i r d : UInt32) : Ratio :=
  if i == 0 && p.1*r.toNat < p.2*d.toNat then (d.toNat,r.toNat) else p

@[inline] def accept (p : Ratio) (i r d : Nat) : Bool :=
  if i ≠ 0 then true else decide (p.1*r ≤ p.2*d)

end SuperpermLowerBounds.Seven.RingSlope
