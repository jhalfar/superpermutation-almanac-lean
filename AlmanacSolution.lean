import AlmanacDefs
import Triad.Joint

/- Adapted from L-0047 by Jay Pantone and B-67 by Jakub Halfar. -/
namespace AlmanacSubmission

theorem inverse_linear_upper :
  ∀ n : Nat, 5 ≤ n →
    ∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
      w.length ≤ Almanac.fact n + Almanac.fact (n-1) + Almanac.fact (n-2) +
        2 * Almanac.fact (n-4) + 3^739 * Almanac.fact (n-5) :=
  Barrier.Bridge.single_exponential

end AlmanacSubmission
