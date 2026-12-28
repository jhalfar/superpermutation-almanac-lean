import PivotFlash

namespace SuperpermLowerBounds.Seven.Ports.Flash
open Diagram T5901
open PS (SeqCapLt capF)

open Braid (Full rates)

abbrev BaseRows (s : ℕ) := ∀ j, j < s → Full j
abbrev SeedAt (s v : ℕ) := BaseRows s → SeqCapLt 7 s (capF D16tab s) v

theorem advanceRows {s : ℕ} (a : BaseRows s) (b : Full s) : BaseRows (s+1) := by
  intro j hj
  by_cases h : j < s
  · exact a j h
  have : j = s := by omega
  exact this.symm ▸ b

theorem below {s : ℕ} (a : BaseRows s) :
    ∀ j, j < s → SeqCapLt 7 j (capF D16tab j) (97-6*s) := by
  intro j hj L h tag t d
  exact a j hj L h tag t (by omega)

/-- Every use of a preceding row is after its unconditional proof.
    The seed hypotheses are the first four fields of Seven.Seeds. -/
theorem ladder (s0 : SeedAt 0 66) (s1 : SeedAt 1 56) (s2 : SeedAt 2 52) (s3 : SeedAt 3 49)
    (k0 : K16.K0) (k1 : Full 0 → K16.K1) (k2 : Full 1 → K16.K2)
    (k3 : Full 2 → K16.K3) (k4 : Full 3 → K16.K4) :
    K16.K0 ∧ K16.K1 ∧ K16.K2 ∧ K16.K3 ∧ K16.K4 := by
  have a0 : BaseRows 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  have b0 : Full 0 := k0 (below a0) (s0 a0)
  have a1 := advanceRows a0 b0
  have b1 : Full 1 := k1 b0 (below a1) (s1 a1)
  have a2 := advanceRows a1 b1
  have b2 : Full 2 := k2 b1 (below a2) (s2 a2)
  have a3 := advanceRows a2 b2
  have b3 : Full 3 := k3 b2 (below a3) (s3 a3)
  exact ⟨k0,k1 b0,k2 b1,k3 b2,k4 b3⟩

end SuperpermLowerBounds.Seven.Ports.Flash
