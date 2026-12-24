-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Fiber

/-! Cancellation of the tag count and the comparison with rooted
permutations. Retain the actual track count through the union bound. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Nat
variable {a b g n A i j k : ℕ}

open Lift Assemble
variable {s T : ℕ} {r : Rates} {v p : ℝ}

theorem absorb (e : 2≤n) :
    2*((n:ℝ)+1)^2*n*((T:ℝ)*n^8)≤8*(n:ℝ)^11*T := by
  have t : 2≤(n:ℝ) := by exact_mod_cast e
  calc
    _ ≤ 2*(2*(n:ℝ))^2*n*((T:ℝ)*n^8) := by gcongr; linarith
    _ = 8*(n:ℝ)^11*T := by ring

theorem Composition.conditioned (h : Composition r g A b n) (e : 2≤n)
    (q : 0≤p) (u : 8*(n:ℝ)^11*T*p≤2)
    (m : v*mass r g A b s≤orderings g A b*p) :
    ((T:ℝ)*n^8)*(v/(3^s)^A)≤(volume n:ℝ) := by
  have t := m.trans (mul_le_mul_of_nonneg_right (h.penalty s) q)
  have y : v≤((n:ℝ)+1)^2*n.factorial*(3^s)^A*p := by
    apply le_of_mul_le_mul_right _ (h.positive s)
    exact t.trans_eq (by ac_rfl)
  have k : n.factorial=n*volume n := by
    unfold volume
    cases n
    · omega
    exact Nat.factorial_succ _
  rw [k,Nat.cast_mul] at y
  have b1 := (mul_le_mul_of_nonneg_right (absorb (T:=T) e) q).trans u
  have b2 : ((T:ℝ)*n^8)*((n+1)^2*n*p)≤1 := by linarith only [b1]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3^s)^A)
  rw [mul_assoc ((T:ℝ)*n^8),div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ)≤(T:ℝ)*n^8)
    _ = (((T:ℝ)*n^8)*((n+1)^2*n*p))*((volume n:ℝ)*(3^s)^A) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) b2

end
end Barrier.Sampling
