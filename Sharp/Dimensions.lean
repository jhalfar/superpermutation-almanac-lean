-- Adapted from Jakub Halfar's L-0046 for the intermediate range. See NOTICE.
import Sharp.Width

open Finset
namespace TwoErasures

namespace QuotientGrid

open Census

variable {d n l k M R w G V : ℕ}

def dimension (n : ℕ) := (Nat.log 2 n).sqrt

theorem dim_start (t : 2^729 ≤ n) : Regime (dimension n) n := by
  have pos : n≠0 := (lt_of_lt_of_le (by positivity) t).ne'
  have a := Nat.le_log_of_pow_le (by decide : 1<2) t
  unfold dimension
  refine ⟨Nat.le_sqrt.mpr a,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sqrt_le _)).trans (Nat.pow_log_le_self _ pos)
  · rw [sq]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))

theorem dim_bounds (t : 2^262144 ≤ n) : Regime (dimension n) n :=
  dim_start (le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide)) t)

theorem dim_512 (t : 2^262144 ≤ n) : 512 ≤ dimension n :=
  Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide : 1<2) t)

theorem Regime.huge (g : Regime d n) : 16 ≤ n := by
  have := g.dim
  refine le_trans ?_ g.lo
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0<2) (by nlinarith : 4 ≤ d*d)

theorem Window.scale (g : Window d n l) : (2*l)^d ≤ overhead d*(2*divisor d l) := by
  have a := g.start
  have h : (2*l)^d < overhead d*(divisor d l+1) := Nat.lt_mul_div_succ _ g.rate_pos
  exact h.le.trans (Nat.mul_le_mul_left _ (by omega))
#print axioms TwoErasures.QuotientGrid.dim_bounds
end QuotientGrid
end TwoErasures
