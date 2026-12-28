import LowerBounds.MeritJ16Search

namespace SuperpermLowerBounds.Seven.Paid
open T5901

def meritRules (n : Nat) : J16.Rules :=
  ⟨List.replicate n (-1000,1000),false,0,10,15,25,9⟩

def ranked5 (gs : List (Nat × Nat × Nat)) (l r : Nat) : Bool :=
  MeritJ16.jSearch D16tab [] [(4,0,0),(4,0,0),(4,0,0)] (meritRules 3) 60 72 2 256 gs true l r

end SuperpermLowerBounds.Seven.Paid
