import Sharp.ExplicitCompare

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census Round4.Rate

variable {d n l M : ℕ}

theorem judge_fact (n : ℕ) : Almanac.fact n=n.factorial := by
  induction n
  · rfl
  rename_i n ih
  rw [Almanac.fact,Nat.factorial,ih]

theorem judge_word {n : ℕ} (w : Almanac.Word n) :
    SuperpermutationBounds.Covers w ↔ Almanac.IsSuperpermutation n w := by
  constructor <;> intro cover q h₁ h₂ <;>
    obtain ⟨pre,post,eq⟩ := cover q h₂ h₁ <;> exact ⟨pre,post,eq.symm⟩

theorem square_root_remainder :
    ∀ n : ℕ, 262144 ≤ Nat.log 2 n →
      (∃ w : Almanac.Word n, Almanac.IsSuperpermutation n w ∧
        (w.length : ℝ) ≤ (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
          (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) +
          (Almanac.fact (n - 4) : ℝ) * error n) ∧
      ∀ w : Almanac.Word n, Almanac.IsSuperpermutation n w →
        (Almanac.fact n : ℝ) + (Almanac.fact (n - 1) : ℝ) +
          (Almanac.fact (n - 2) : ℝ) + 2 * (Almanac.fact (n - 4) : ℝ) -
          (Almanac.fact (n - 4) : ℝ) * error n ≤ (w.length : ℝ) := by
  intro n hn
  have g := dim_bounds (onset hn)
  obtain ⟨w,c,l⟩ := (obtain_upper g).increase g.smooth
  simp only [judge_fact]
  constructor
  · refine ⟨w,(judge_word w).mp c,?_⟩
    unfold baseline at l
    linarith only [l]
  intro x hx
  have b := obtain_lower g
  have e : (ConstAsym.L n:ℝ) ≤ x.length := by exact_mod_cast ConstAsym.L_le_length ((judge_word x).mpr hx)
  have bound := mul_le_mul_of_nonneg_left g.smooth (show 0≤((n-4).factorial:ℝ) by positivity)
  unfold referenceLength baseline at b
  linarith only [b,e,bound]
#print axioms TwoErasures.QuotientGrid.square_root_remainder
end QuotientGrid
end TwoErasures
