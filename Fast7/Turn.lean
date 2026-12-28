import Fast7.Scan

namespace SuperpermLowerBounds.Seven.Ports
open Diagram

@[inline] def trimRight (prev e qClass backClass m : Nat) : Nat :=
  if e == 0 && prev ≤ 4 && qClass == backClass then
    if prev == 0 then 0 else m &&& 55
  else m

@[inline] def filterMask (ci nxt : Nat → Nat) (get : Nat → Reach)
    (js : Bool) (prev e q mk D : Nat) : Nat :=
  let m := K16.jsM js ci (ci (nxt q)) D mk
  trimRight prev e (ci q) (get D).c5 m

end SuperpermLowerBounds.Seven.Ports
