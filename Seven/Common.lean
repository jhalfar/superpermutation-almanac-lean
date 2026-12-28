import Seven.RingProfile
import LowerBounds.K16Tables

namespace SuperpermLowerBounds.Seven
open T5900 T5901

def commonRow : List Nat := ringProfile.take 56 ++ TRtab.drop 56

def commonRing (a b : Nat) :=
  PS.ringSearch 7 (D16tab.getD 0 []) commonRow 69 132 12 127 a b

end SuperpermLowerBounds.Seven
