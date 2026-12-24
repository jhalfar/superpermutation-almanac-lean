-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Dyadic

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census

variable {d n l k M R w G V : ℕ}

theorem Regime.bound (g : Regime d n) (hd : 352 ≤ d) {t : ℕ} (p : 0 < t) (ht : 4*t ≤ d) :
    dyadic d n ≤ (n:ℝ)^(-(1/2:ℝ)+1/(t:ℝ)) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by have := g.huge;omega)
  have eq : ((96:ℝ)*(overhead d:ℝ))^t ≤ n := by exact_mod_cast g.fraction hd ht
  have key := Real.rpow_le_rpow (by positivity) eq (show 0≤(t:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) p.ne'] at key
  rw [dyadic,Real.rpow_add pos,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow,one_div,mul_comm (Real.sqrt n)⁻¹,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right key (by positivity)

theorem simple (t : 2^262144 ≤ n) :
    dyadic (dimension n) n ≤ (n:ℝ)^(-(63/128:ℝ)) := by
  have g := dim_bounds t
  have e := g.bound (le_trans (by decide) (dim_512 t)) (by decide : 0<128) (dim_512 t)
  norm_num at e ⊢
  exact e
#print axioms TwoErasures.QuotientGrid.simple
end QuotientGrid
end TwoErasures
