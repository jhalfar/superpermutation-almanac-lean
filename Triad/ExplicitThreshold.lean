-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.ExplicitPrices

/-! A single integer threshold for the track construction. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

theorem single_rate : Rate (20/21) 21 := by constructor <;> norm_num

set_option exponentiation.threshold 6400 in
theorem explicit_windows (a : Accuracy S L t D) (b : L≤3^S)
    (l : reserve S^800≤n) : ∃ T, WindowSize S L n T := by
  have v := a.start
  have m := reserve_large v
  have p : (32*L)^2*3^2 ≤ reserve S := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide : 32≤3^4) b) 2)).trans ?_
    rw [←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g : reserve S≤reserve S^2 := Nat.le_self_pow (by decide) _
  have high : 3^197 ≤ reserve S :=
    Nat.pow_le_pow_right (by decide : 0<3) (by omega : 197≤20*S+67)
  have h : (reserve S^2)^21*3^197≤n^2 := by
    refine (Nat.mul_le_mul_left _ ((by decide : 3^197≤3^197).trans high)).trans ?_
    rw [←pow_mul,←pow_succ]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2*21+1≤800)).trans
      (l.trans (Nat.le_self_pow (by decide) _))
  obtain ⟨T,u,r,eq,w⟩ := root_size (M:=reserve S^2)
    ((by decide : 3^100≤3^197).trans (high.trans g)) h
  refine ⟨T,by omega,(reserve_more v).trans (g.trans u),a.dilute,by omega,r,eq,?_,?_⟩
  · have c : (n:ℝ)≤(T:ℝ)^12 := by exact_mod_cast w
    have f := pow_le_pow_left₀ (by positivity) c 4
    rw [←pow_mul] at f
    have y := (trial_rate S).quadratic (k:=48) (by decide) ((Nat.mul_le_mul_right _
      (by decide : 2*(2*48) ≤ 25600)).trans (reserve_denominator v)) u
    exact (mul_le_mul_of_nonneg_right f (pow_nonneg (trial_rate S).nonneg T)).trans y
  intro j z
  exact single_rate.quadratic (R:=reserve S) (by decide) (by omega) (u.trans z)

theorem explicit_sufficient (a : Accuracy S L t D) (b : L≤3^S)
    (fine : 46≤D) (l : reserve S^800≤k) :
    Assemble.Sufficient k (scoreLimit (reserve S)) := by
  intro n v d e
  obtain ⟨T,w⟩ := explicit_windows a b (n:=v.length) (e.symm ▸ l)
  obtain ⟨_,_,_,_,_,_,_,p⟩ := tracks_available a fine w d
  obtain ⟨_,_,_,_,_,_,s⟩ := p.samples
  exact s.report _ (trial_fee a.start)
end
end Barrier.Effective
