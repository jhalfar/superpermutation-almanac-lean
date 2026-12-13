import AlmanacDefs
import Sharp.ExplicitSubmission

namespace AlmanacSubmission

/-- For all n ≥ 2^262144 the absolute remainder around coefficient two
is at most (n-4)! times 2^128 (log n)^13 exp(sqrt(9 log 2 log n)) / sqrt n.
Logarithms in the error term are natural. -/
theorem explicit_half_with_remainder :
    ∀ n : ℕ, 262144 ≤ Nat.log 2 n →
      (∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
        (w.length : ℝ) ≤ (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
          (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) +
          (Almanac.fact (n - 4) : ℝ) * ((2 : ℝ)^128 * (Real.log n)^13 *
            Real.exp (Real.sqrt (9 * Real.log 2 * Real.log n)) / Real.sqrt n)) ∧
      ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w →
        (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
          (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) -
          (Almanac.fact (n - 4) : ℝ) * ((2 : ℝ)^128 * (Real.log n)^13 *
            Real.exp (Real.sqrt (9 * Real.log 2 * Real.log n)) / Real.sqrt n) ≤ (w.length : ℝ) :=
  TwoErasures.QuotientGrid.square_root_remainder

end AlmanacSubmission
