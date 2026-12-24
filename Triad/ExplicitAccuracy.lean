-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.FifthFactorial
import Triad.Balanced

/-! Concrete bounds on the precision parameters. The initial size
is exponential in D and the length of a matcher is exponential in
that initial size. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

def width (D : ℕ) : ℕ := 26*3^D+3^D/2+2*D+12

theorem tight_accuracy (D : ℕ) (fine : 46≤D) :
    ∃ L t, Accuracy (width D) L t D ∧ L≤3^(width D) := by
  let X := 3^D
  let m := 41*X
  let b := 3*2^m
  let t := 27*b
  let L := 6*t*3^(screen D)
  have p : 19683≤X := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 9≤D)
  have y : t/27=b := by unfold t;omega
  have v : t≤3^(26*X+4) := by
    unfold t b m
    rw [←Nat.mul_assoc,pow_add,pow_mul 2 41,pow_mul 3 26,mul_comm _ (3^4)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have c : L≤3^(26*X+D+9) := by
    calc
      _ ≤ 3^2*3^(26*X+4)*3^(screen D) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) v)
      _ ≤ _ := by
        rw [←pow_add,←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold screen;omega)
  have f : 3≤b := Nat.le_mul_of_pos_right _ (by positivity : 0<2^m)
  have u : 3≤t := by unfold t;omega
  have l : 100≤L := by
    have q : 100 ≤ 6*t := by unfold t; omega
    exact q.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : width D = 26*X+X/2+2*D+12 := rfl
  refine ⟨L,t,⟨by omega,by omega,v.trans (Nat.pow_le_pow_right (by decide)
    (by omega)),by omega,l,?_,Amplified.loose c v,?_⟩,
    c.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Cylinder.limit_le _).trans (show t/27≤t by omega)))
  intro x
  rw [y]
  have z := Triad.missed_upper b m le_rfl x
  rw [Cylinder.loss,show Cylinder.rule b=Cylinder.usual b from Cylinder.other m]
  change (missed b x).card*3^(D+5)≤_
  rw [pow_add]
  unfold m X at z
  nlinarith only [z, Nat.zero_le (3^b)]

theorem explicit_accuracy (D : ℕ) (fine : 46≤D) :
    ∃ L t, Accuracy (3^(D+3)) L t D ∧ L≤3^(3^(D+3)) := by
  obtain ⟨L,t,a,b⟩ := tight_accuracy D fine
  have h : D-4 < 3^(D-4) := Nat.lt_pow_self (by decide)
  have f := Nat.mul_le_mul_right (3^4) h.le
  rw [←pow_add,Nat.sub_add_cancel (by omega : 4≤D)] at f
  have q : width D ≤ 3^(D+3) := by
    rw [width,pow_add 3 D 3]
    norm_num
    omega
  have r := Nat.pow_le_pow_right (by decide : 0<3) q
  exact ⟨L,t,⟨a.start.trans q,a.tape,a.budget.trans (Nat.pow_le_pow_right (by decide) (by omega)),a.multiple,a.dilute,a.outside,
    a.enough.increase q,a.matchers⟩,b.trans r⟩

set_option exponentiation.threshold 40000 in
theorem estimate_tape (bound : t≤3^266) (pos : 0<t)
    (short : Cylinder.width t ≤ (2^75+9))
    (rate : ∀ c : Color, (Cylinder.loss t c).card*3^51≤200*3^t) :
    ∃ L, Accuracy 24 L (27*t) 46 ∧ L≤3^51 := by
  let L := 6*(2^75+9)*3^2
  have b : L ≤ 3^51 := by unfold L;decide
  have u : 100 ≤ L := by unfold L;decide
  have big : 27*t ≤ 3^269 := (Nat.mul_le_mul (by decide : 27≤3^3) bound).trans_eq (pow_add _ _ _).symm
  have y : 27*t/27=t := by omega
  refine ⟨L,⟨by decide,by omega,big,by omega,u,?_,Amplified.sharp b big,?_⟩,b⟩
  · rw [y]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ short)
  intro x
  rw [y]
  exact (rate x).trans (Nat.mul_le_mul_right _ (by decide))

theorem finite_accuracy :
    ∃ L t, Accuracy 24 L t 46 ∧ L≤3^51 := by
  obtain ⟨L,p⟩ := estimate_tape Cylinder.size_bounds.2 Cylinder.size_bounds.1
    (by rw [Cylinder.width,ite_eq_left rfl]) Cylinder.accurate
  exact ⟨L,_,p⟩

end
end Barrier.Effective
