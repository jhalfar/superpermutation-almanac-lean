-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Lottery
import Mathlib.Analysis.SpecificLimits.Normed

/-! A single constant controls the weighted sum for all numbers
of tracks. -/
namespace Barrier.Lift
noncomputable section
open Finset

-- A high first step buys a lower cap for all the later tracks.
def stairSpan : ℕ := 5*(37*3^44)
def stairHeight : ℕ := 6*(37*3^44)
def stair (i : ℕ) := stairHeight+i/stairSpan
def phase (i : ℕ) := stair i

theorem stairSpan_pos : 0 < stairSpan := by unfold stairSpan; positivity
theorem stairHeight_pos : 0 < stairHeight := by unfold stairHeight; positivity

theorem phase_le (i : ℕ) : phase i ≤ stairHeight+i :=
  Nat.add_le_add_left (Nat.div_le_self i stairSpan) _

def feeScale (q : ℝ) (i : ℕ) := 6*((phase i:ℝ)+1)^4*q^i
def wholeScale (q : ℝ) := ∑' i : ℕ, feeScale q i

variable {q : ℝ}
theorem fee_summable (h : 0≤q) (e : q<1) : Summable (feeScale q) := by
  have p : ‖q‖<1 := by rw [Real.norm_of_nonneg h];exact e
  have z (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k p
  have base : Summable (fun i : ℕ => 6*((i:ℝ)+1)^4*q^i) := by
    refine ((((((z 4).mul_left 6).add ((z 3).mul_left 24)).add
      ((z 2).mul_left 36)).add ((z 1).mul_left 24)).add ((z 0).mul_left 6)).congr ?_
    intro i
    ring
  refine Summable.of_nonneg_of_le (fun _ => by unfold feeScale;positivity) ?_
    (base.mul_left (((stairHeight:ℝ)+1)^4))
  intro i
  have v : (phase i:ℝ) ≤ stairHeight+(i:ℝ) := by exact_mod_cast phase_le i
  have a : (phase i:ℝ)+1 ≤ (stairHeight+1)*((i:ℝ)+1) := by
    linarith only [v,show 0≤(stairHeight:ℝ)*i by positivity]
  calc
    feeScale q i ≤ 6*(((stairHeight:ℝ)+1)*((i:ℝ)+1))^4*q^i := by
      unfold feeScale
      gcongr
    _ = _ := by ring

theorem fee_bound (h : 0≤q) (e : q<1) (n : ℕ) :
    ∑ i∈range n, feeScale q i ≤ wholeScale q :=
  (fee_summable h e).sum_le_tsum _ (fun _ _ => by unfold feeScale;positivity)

theorem scale_pos (h : 0≤q) : 0≤wholeScale q :=
  tsum_nonneg fun _ => by unfold feeScale;positivity

theorem larger (c : ℝ) : ∃ n : ℕ, c≤n := exists_nat_ge _

end
end Barrier.Lift
