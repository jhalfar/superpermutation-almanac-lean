import BraidEarlier
import PivotCaps

namespace SuperpermLowerBounds.Seven.Ports.Braid
open Diagram T5901
open PS (SeqCapLt capF)

abbrev Full (s : ℕ) := SeqCapLt 7 s (capF D16tab s) (97-6*s)

def rates (P : ℕ → ℕ → ℕ) (s lo hi : ℕ) : Bool :=
  checkAll (fun d => decide <| lo ≤ d+1 →
    P (s-1) (d+1+5) ≤ P s (d+1) ∧ P (s-1) (d+1+6) ≤ P s (d+1) + 1 ∧
      P (s-1) (d+1-2) < P s (d+1)) hi

end SuperpermLowerBounds.Seven.Ports.Braid
