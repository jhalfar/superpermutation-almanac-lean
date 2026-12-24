-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Logs

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census Round4.Rate

variable {d n l M : ℕ}

theorem Regime.ceiling (g : Regime d n) (hd : 352 ≤ d) :
    (2:ℝ)^128*(Real.log n)^13*factor n ≤ ((2:ℝ)^d)^4 := by
  have high : (2:ℝ)^131*(((d:ℝ)+1)^2)^13 ≤ (2:ℝ)^d := by exact_mod_cast capacity_full hd
  have p := g.logs.1
  have q₀ : Real.log n ≤ ((d:ℝ)+1)^2 :=
    g.logarithms.2.trans ((mul_le_mul_of_nonneg_left log_two.2 (sq_nonneg _)).trans_eq (mul_one _))
  have q := pow_le_pow_left₀ p q₀ 13
  calc
    _ ≤ 2^128*(((d:ℝ)+1)^2)^13*(8*((2:ℝ)^d)^3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left q (by positivity)) g.root_bounds.2
        (Real.exp_pos _).le (by positivity)
    _ = 2^131*(((d:ℝ)+1)^2)^13*((2:ℝ)^d)^3 := by ring
    _ ≤ (2:ℝ)^d*((2:ℝ)^d)^3 := mul_le_mul_of_nonneg_right high (by positivity)
    _ = _ := by ring

theorem Regime.smooth_bound (g : Regime d n) (hd : 352 ≤ d) {t : ℕ} (p : 0 < t) (ht : 4*t ≤ d) :
    error n ≤ (n:ℝ)^(-(1/2:ℝ)+1/(t:ℝ)) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by have := g.huge;omega)
  have eq : (((2:ℝ)^d)^4)^t ≤ n := by
    rw [←pow_mul]
    exact (pow_le_pow_right₀ (by exact_mod_cast (show 1≤(2:ℕ)^d by exact Nat.one_le_two_pow)) ht).trans
      (by exact_mod_cast g.lo)
  have key := Real.rpow_le_rpow (by positivity) eq (show 0≤(t:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) p.ne'] at key
  rw [error,Real.rpow_add pos,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow,one_div,mul_comm (Real.sqrt n)⁻¹,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((g.ceiling hd).trans key) (by positivity)
#print axioms TwoErasures.QuotientGrid.Regime.smooth_bound

theorem smooth_simple (t : 2^262144 ≤ n) :
    error n ≤ (n:ℝ)^(-(63/128:ℝ)) := by
  have g := dim_bounds t
  have e := g.smooth_bound (le_trans (by decide) (dim_512 t)) (by decide : 0<128) (dim_512 t)
  norm_num at e ⊢
  exact e
set_option exponentiation.threshold 262144 in

theorem onset (t : 262144 ≤ Nat.log 2 n) : 2^262144 ≤ n := by
  have pos : n≠0 := by intro e;rw [e,Nat.log_zero_right] at t; omega
  exact (Nat.le_log_iff_pow_le (x:=262144) (by decide : 1<2) pos).mp t

theorem earlier (t : 50466870 ≤ Nat.log 2 n) : 2^262144 ≤ n := by
  exact onset ((by decide : 262144 ≤ 50466870).trans t)

theorem at_66 (t : 50466870 ≤ Nat.log 2 n) :
    error n ≤ (n:ℝ)^(-(887/1776:ℝ)) := by
  have g := dim_bounds (earlier t)
  have f := t
  have k : 4*1776 ≤ dimension n := Nat.le_sqrt.mpr (le_trans (by decide) f)
  have e := g.smooth_bound (le_trans (by decide) (dim_512 (earlier t))) (by decide : 0<1776) k
  norm_num at e ⊢
  exact e

theorem gain_66 (t : 2^262144 ≤ n) :
    error n < (n:ℝ)^(-(1/3:ℝ))*Real.exp (Real.sqrt (192*Real.log 2*Real.log n)) := by
  have nr : 1<(n:ℝ) := by exact_mod_cast (show 1 < n by have := (dim_bounds t).huge;omega)
  refine (smooth_simple t).trans_lt (lt_of_lt_of_le
    (Real.rpow_lt_rpow_of_exponent_lt nr (by norm_num : -(63/128:ℝ) < -(1/3:ℝ))) ?_)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _))
#print axioms TwoErasures.QuotientGrid.gain_66
#print axioms TwoErasures.QuotientGrid.at_66
end QuotientGrid
end TwoErasures
