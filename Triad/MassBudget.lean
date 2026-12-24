-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-! Finite quantitative bookkeeping. U counts orders with no winner,
E open lists, W the sum of (i+1) N_i, V all emitted runs. Ω-u is
encoded by an equality to avoid truncated subtraction. -/
namespace Barrier.Cost
structure Totals where
  Ω : ℕ
  U : ℕ
  E : ℕ
  W : ℕ
  V : ℕ
  u : ℕ
  P : ℕ
  J : ℕ
  D : ℕ
  Q : ℕ

structure Records (t : Totals) (k c d : ℕ) : Prop where
  pos : 2 ≤ k
  splitΩ : t.Ω=t.u+t.P
  mass : (k-1)*t.V ≤ t.u+(k-1)*(t.W+2*t.E)
  miss : t.Ω ≤ t.U+2*(k-1)*t.E+(k-1)*t.V
  rare : k^3*(t.U+k*t.E) ≤ c*t.Ω
  first : k^2*t.W ≤ c*t.Ω
  pieces : k^2*t.J ≤ k^2*t.E+t.W
  close : t.D = 0
  charge : t.Q ≤ 2*t.V+2*t.W+2*t.D

structure Goals (t : Totals) (k C : ℕ) : Prop where
  missing : k*t.P ≤ C*t.Ω
  charge : k^2*t.Q ≤ 2*k*t.Ω+C*t.Ω
  contours : k^4*t.J ≤ C*t.Ω
  extras : k^5*t.D ≤ C*t.Ω

variable {t : Totals} {k c d : ℕ}

namespace Records
variable (r : Records t k c d)
include r

theorem tall {a : ℕ} (h : a≤3) : k^a*t.U ≤ c*t.Ω :=
  (Nat.mul_le_mul (Nat.pow_le_pow_right (by have := r.pos; omega) h) (Nat.le_add_right _ _)).trans r.rare

theorem ends {a : ℕ} (h : a≤4) : k^a*t.E ≤ c*t.Ω :=
  by
    have u : k^4*t.E ≤ k^3*(t.U+k*t.E) := by
      rw [show (4:ℕ)=3+1 by decide,pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := r.pos; omega) h)).trans (u.trans r.rare)

theorem extra : k^5*t.D ≤ d*c*t.Ω := by
  rw [r.close,Nat.mul_zero]
  exact Nat.zero_le _

theorem counts : k^4*t.J ≤ 2*c*t.Ω := by
  have a : k^4*t.J ≤ k^4*t.E+k^2*t.W := by
    have x := Nat.mul_le_mul_left (k^2) r.pieces
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,
        show k^2*k^2=k^4 by ring] at x
    exact x
  have := r.ends (by decide : 4≤4)
  have := r.first
  rw [Nat.mul_assoc 2]
  omega

theorem missing : k*t.P ≤ 6*c*t.Ω := by
  have b : t.P ≤ t.U+(k-1)*(t.W+4*t.E) := by
    have := r.splitΩ
    have m := r.mass
    have z := r.miss
    rw [Nat.mul_add,Nat.mul_left_comm (k-1) 2] at m
    rw [Nat.mul_assoc 2] at z
    rw [Nat.mul_add,Nat.mul_left_comm (k-1) 4]
    omega
  calc
    _ ≤ k*(t.U+k*(t.W+4*t.E)) := Nat.mul_le_mul_left _ (le_trans b
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    _ = k*t.U+k^2*t.W+4*(k^2*t.E) := by ring
    _ ≤ c*t.Ω+c*t.Ω+4*(c*t.Ω) := by
      have z := r.tall (by decide : 1≤3)
      rw [pow_one] at z
      exact Nat.add_le_add (Nat.add_le_add (by omega) r.first)
        (Nat.mul_le_mul_left _ (r.ends (by decide)))
    _ = _ := by ring

end Records
end Barrier.Cost
