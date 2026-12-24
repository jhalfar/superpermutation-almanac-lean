-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Explicit

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census Round4.Rate

variable {d n l M : ℕ}

theorem log_two : 13/20 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have a := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<107/100)
  have b := Real.log_le_log (by positivity) (by norm_num : ((107:ℝ)/100)^10 ≤ 2)
  rw [Real.log_pow] at b
  norm_num at a b
  constructor
  · linarith
  · linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)]

theorem Regime.logarithms (g : Regime d n) :
    (d:ℝ)^2*Real.log 2 ≤ Real.log n ∧ Real.log n ≤ ((d:ℝ)+1)^2*Real.log 2 := by
  have lo : ((2:ℝ)^d)^d ≤ n := by exact_mod_cast g.lo
  have high : (n:ℝ) ≤ (2:ℝ)^((d+1)^2) := by exact_mod_cast g.hi.le
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0 < n by have := g.huge;omega)
  have a := Real.log_le_log (by positivity) lo
  have b := Real.log_le_log pos high
  rw [Real.log_pow, Real.log_pow,←mul_assoc,←sq] at a
  rw [Real.log_pow] at b
  push_cast at b
  exact ⟨a,b⟩

theorem Regime.logs (g : Regime d n) : 0 ≤ Real.log n ∧
    (bits d:ℝ) ≤ (13/2)*Real.log n ∧ Real.log n≤(bits d:ℝ) := by
  have dim : 27≤(d:ℝ) := by exact_mod_cast g.dim
  obtain ⟨a,b⟩ := g.logarithms
  have l := mul_le_mul_of_nonneg_left log_two.1 (sq_nonneg (d:ℝ))
  have h := mul_le_mul_of_nonneg_left log_two.2 (sq_nonneg ((d:ℝ)+1))
  unfold bits
  push_cast
  refine ⟨?_,?_,?_⟩ <;> nlinarith
#print axioms TwoErasures.QuotientGrid.Regime.logs

noncomputable def factor (n : ℕ) := Real.exp (Real.sqrt (9*Real.log 2*Real.log n))

theorem log_cubed (d : ℕ) :
    Real.exp (3*(d:ℝ)*Real.log 2) = ((2:ℝ)^d)^3 := by
  rw [mul_assoc,show (3:ℝ)=↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem Regime.root_bounds (g : Regime d n) :
    ((2:ℝ)^d)^3 ≤ factor n ∧ factor n ≤ 8*((2:ℝ)^d)^3 := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have np := g.logs.1
  obtain ⟨a,b⟩ := g.logarithms
  unfold factor
  constructor
  · rw [←log_cubed,Real.exp_le_exp]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right a lp.le]
  · rw [show 8*((2:ℝ)^d)^3=(2^(d+1))^3 by rw [pow_succ 2 d];ring,←log_cubed,Real.exp_le_exp]
    apply (Real.sqrt_le_left (by positivity)).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right b lp.le]

noncomputable def error (n : ℕ) : ℝ :=
  2^128*(Real.log n)^13*factor n/Real.sqrt n

theorem Regime.smooth (g : Regime d n) : dyadic d n ≤ error n := by
  unfold dyadic error overhead
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul _ g.root_bounds.1 (by positivity) (by have := g.logs.1; positivity)
  have a := pow_le_pow_left₀ (by positivity) g.logs.2.1 13
  rw [mul_pow] at a
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0≤(96:ℝ)*2^85)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by have := g.logs.1; positivity)
#print axioms TwoErasures.QuotientGrid.Regime.smooth

theorem smooth_length (t : 2^262144 ≤ n) :
    |(ConstAsym.L n:ℝ)-referenceLength n| ≤ (n-4).factorial*error n :=
  (dyadic_length t).trans (mul_le_mul_of_nonneg_left (dim_bounds t).smooth (by positivity))
#print axioms TwoErasures.QuotientGrid.smooth_length
end QuotientGrid
end TwoErasures
