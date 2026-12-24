-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.GeometricFee
import Triad.ExplicitAccuracy

/-! An integer dominating the cost, dilution and the reciprocal
success probability of every trial. -/
namespace Barrier.Effective
noncomputable section
set_option exponentiation.threshold 1000
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

def reserve (S : ℕ) := 3^(20*S + 67)
def denom (S : ℕ) := 72*3^4*rent (register S)

theorem heads_size : heads.card=3^8 := heads_exact

theorem reserve_joint (v : 24≤S) : (25600*denom S)^6*sweepFee S ≤ reserve S^6 := by
  have shuffle (x y : ℕ) : 25600*(72*3^4*(x*3*y))=25600*72*3^4*3*x*y := by ring
  have b : 25600*denom S ≤ 3^(22+8+register S) := by
    rw [denom,rent,heads_size]
    calc
      _ = 25600*72*3^4*3*3^(8)*3^(register S) := shuffle _ _
      _ ≤ 3^22*3^(8)*3^(register S) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 3^(22+8+register S) := by rw [←pow_add,←pow_add]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 6)).trans ?_
  rw [reserve,sweepFee,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold register;omega)

theorem reserve_denominator (v : 24≤S) : 25600*denom S≤reserve S := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6≠0)).mp
  have p : 0<sweepFee S := Nat.pow_pos (by decide : 0<3)
  exact (Nat.le_mul_of_pos_right _ p).trans (reserve_joint v)

theorem reserve_fee (v : 24≤S) : 64*(12*capital S)≤reserve S^3 := by
  calc
    _ = 768*3^(extra S) := by rw [←mul_assoc];rfl
    _ ≤ 3^7*3^(extra S) := Nat.mul_le_mul_right _ (by decide)
    _ = 3^(7+extra S) := by rw [pow_add]
    _ ≤ _ := by rw [reserve,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold extra;omega)

theorem reserve_large (v : 24≤S) : 4000000≤reserve S :=
  le_trans (by decide : 4000000≤3^15) (Nat.pow_le_pow_right (by decide) (by omega))

theorem reserve_cap (v : 24≤S) : maxFee S≤(reserve S:ℝ)^3 := by
  have p : sweepFee S ≤ reserve S^3 := by
    rw [sweepFee,reserve,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold maxFee
  exact_mod_cast p

theorem reserve_more (v : 24≤S) : required S ≤ reserve S :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem required_large (S : ℕ) : 4000000≤required S :=
  le_trans (by decide : 4000000≤3^15) (Nat.pow_le_pow_right (by decide) (by omega))

theorem trial_rate (S : ℕ) : Rate (rejection S) (denom S) := by
  have p := rent_pos (register S)
  refine ⟨Nat.mul_pos (by decide) p,(rejection_bounds _).1,?_⟩
  rw [rejection,minChance,Wiring.delta,sub_sub_cancel,denom]
  push_cast
  have a : (0:ℝ)<rent (register S) := by exact_mod_cast p
  apply le_of_eq
  field_simp <;> ring

private theorem launch : Rate.start≤3*denom 24 := by
  rw [Rate.start,stairHeight,stairSpan,denom,rent,heads_size,register]
  decide

private theorem floor_price (S : ℕ) : denom 24 ≤ denom S := by
  have low : 80 ≤ register S := by unfold register;omega
  rw [denom,denom,rent,rent,heads_size,show register 24=80 by decide]
  exact Nat.mul_le_mul_left (72*3^4) (Nat.mul_le_mul_left (3^8*3)
    (Nat.pow_le_pow_right (by decide : 0<3) low))

theorem trial_fee (v : 24≤S) :
    Odds.coefficient (rejection S) (maxFee S)≤scoreLimit (reserve S) :=
  score_bound (trial_rate S) (launch.trans (Nat.mul_le_mul_left 3 (floor_price S)))
    ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 20≤25600)) 6)).trans
    (reserve_joint v)) le_rfl

set_option exponentiation.threshold 12000 in
theorem plateau_price (rate : Rate q (denom 24)) :
    Odds.coefficient q (maxFee 24) ≤ scoreLimit (262*3^116) := by
  refine plateau_bound (G:=sweepFee 24) rate ?_ le_rfl
  rw [Rate.start,denom,rent,heads_size,register,stairSpan,stairHeight,sweepFee]
  decide
end
end Barrier.Effective
