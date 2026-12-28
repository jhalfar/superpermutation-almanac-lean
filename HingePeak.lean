import Fast7.Train
import Fast7.Peak
import Seven.Profile
import Fast7.Hinge

namespace SuperpermLowerBounds.Seven.Ports.Hinge
open Diagram

def peak (C : Scale) (caps : List (List Nat)) (s lo hi : Nat) (js : Bool)
    (q cap fuel ds nt pa pb : Nat) : Bool :=
  let U := plan (book C 7 caps s lo hi)
  let G := Peak.precise U (s+1) (hi+1) 6 q cap
  if valid G U 6 then launch (Train.compile G.code) js fuel ds nt pa pb else true

end SuperpermLowerBounds.Seven.Ports.Hinge
