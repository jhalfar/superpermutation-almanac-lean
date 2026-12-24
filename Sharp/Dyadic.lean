-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Dimensions

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census

variable {d n l k M R w G V : ℕ}

noncomputable def dyadic (d n : ℕ) : ℝ := 96*(overhead d:ℝ) / Real.sqrt n

theorem Window.rate_upper (g : Window d n l) : (24:ℝ)/(divisor d l) ≤ dyadic d n := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by have := g.huge;omega)
  have pp : 0<(divisor d l:ℝ) := by exact_mod_cast (show 0 < divisor d l by have := g.start;omega)
  have a : (n:ℝ) ≤ 2*((↑((2*l)^d):ℝ)^2) := by exact_mod_cast g.low
  have b : Real.sqrt n ≤ 2*(↑((2*l)^d):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have c : (↑((2*l)^d):ℝ) ≤ overhead d * (2*(divisor d l:ℝ)) := by exact_mod_cast g.scale
  unfold dyadic
  rw [div_le_div_iff₀ pp (Real.sqrt_pos.mpr pos)]
  linarith only [b,c]
#print axioms TwoErasures.QuotientGrid.Window.rate_upper

theorem Window.rate_lower (g : Window d n l) : 1/Real.sqrt n ≤ dyadic d n := by
  have o : 1≤(overhead d:ℝ) := by exact_mod_cast g.rate_pos
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem Regime.charge (g : Regime d n) (hd : 352 ≤ d) : 96*overhead d ≤ (2^d)^4 := by
  unfold overhead
  have b := capacity hd
  rw [←mul_assoc, ←mul_assoc]
  apply (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by norm_num : 96*2^85 ≤ 2^92)).trans b)).trans_eq
  ring

theorem Regime.fraction (g : Regime d n) (hd : 352 ≤ d) {t : ℕ} (ht : 4*t ≤ d) :
    (96*overhead d)^t ≤ n := by
  refine (Nat.pow_le_pow_left (g.charge hd) t).trans (le_trans ?_ g.lo)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by positivity) ht
#print axioms TwoErasures.QuotientGrid.Regime.fraction
end QuotientGrid
end TwoErasures
