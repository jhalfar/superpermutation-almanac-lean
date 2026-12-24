-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.ExplicitThreshold
import Triad.ShortFallback

/-! Carry the finite inequalities all the way to a word, including
the range below the threshold of the track construction. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

open SuperpermutationUpperBound

theorem weaken {x y : ℕ} (h : HasSuperpermutationOfLengthAtMost n x) (b : x≤y) :
    HasSuperpermutationOfLengthAtMost n y := by
  obtain ⟨w,v,u⟩ := h
  exact ⟨w,v,u.trans b⟩

theorem relax {x y : ℕ} (h : HasSuperpermutationOfLengthAtMost n (Cost.envelope n x))
    (b : x≤y) : HasSuperpermutationOfLengthAtMost n (Cost.envelope n y) :=
  weaken h (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)

theorem by_design (a : Accuracy S L t D) (b : L≤3^S)
    (fine : 46≤D) (l : reserve S^800+45≤n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (reserve S^9)) := by
  have v : 45≤n := (Nat.le_add_left _ _).trans l
  obtain ⟨_,_,t⟩ := Assemble.core_data (n:=n) (by omega)
  have c : reserve S^800≤Assemble.core n := by omega
  exact relax (Assemble.endpoint v (explicit_sufficient a b fine c))
    (final_error (reserve_large a.start) (by
      refine (Nat.mul_le_mul_right _ (by decide : 6+premium≤3^61)).trans ?_
      rw [reserve,faultCap,←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := a.start;omega)))

set_option exponentiation.threshold 30000 in
theorem by_listing (v : 5≤n) (u : 4000000≤R) (p : n<R^800+45) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (R^4806)) := by
  have a : R≤R^800 := Nat.le_self_pow (by decide) _
  have t : n≤R^801 := by
    rw [pow_succ R 800]
    have b := Nat.mul_le_mul_left (R^800) (by omega : 2≤R)
    omega
  have f : n^6≤R^4806 := by
    have g := Nat.pow_le_pow_left t 6
    rw [←pow_mul] at g
    exact g
  exact weaken (concatenation n) ((coarse v).trans
    ((Nat.mul_le_mul_right _ f).trans (Nat.le_add_left _ _)))

theorem coefficient_size (D : ℕ) (fine : 46 ≤ D) :
    reserve (3^(D+3))^4806≤3^(3^(D+14)) := by
  have g : 43046721 ≤ (3:ℕ)^(D+3) := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 16 ≤ D+3)
  rw [reserve,←pow_mul,show D+14=D+3+11 by omega,pow_add _ (D+3) 11]
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  linarith only [g]

set_option exponentiation.threshold 30000 in
theorem quantitative (fine : 46≤D) (v : 5≤n) :
    HasSuperpermutationOfLengthAtMost n (Cost.envelope n (3^(3^(D+14)))) := by
  obtain ⟨L,t,a,b⟩ := explicit_accuracy D fine
  have p := reserve_large a.start
  apply relax _ (coefficient_size D fine)
  rcases le_or_gt (reserve (3^(D+3))^800+45) n with r|r
  · exact relax (by_design a b fine r) (Nat.pow_le_pow_right (by omega) (by decide))
  exact by_listing v p r

end
end Barrier.Effective
