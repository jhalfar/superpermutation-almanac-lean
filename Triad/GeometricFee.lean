-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.GeometricPower

/-! Price all tracks using a telescoping majorant. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

namespace Rate
variable (h : Rate q Z)
include h

theorem middle : Rate ((1+q)/2) (2*Z) := by
  have b := h.nonneg
  have z := h.positive
  refine ⟨by omega,by positivity,?_⟩
  push_cast
  linarith only [h.gap]

end Rate

namespace Rate
theorem shift_quartic (h : Rate q Z) {x : ℝ} (u : 8*(Z:ℝ) ≤ x) :
    (x+1)^4*((1+q)/2) ≤ x^4 := by
  let m := (1+q)/2
  have x0 : 0 ≤ x := (show 0 ≤ 8*(Z:ℝ) by positivity).trans u
  have gap : 1 ≤ (1-m)*(2*Z) := by simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using h.middle.gap
  have paid : 4 ≤ (1-m)*(x+1) := by
    have d : 0 ≤ 1-m := sub_nonneg.mpr h.middle.below.le
    linarith only [mul_le_mul_of_nonneg_left u d,gap,d]
  have cut := mul_le_mul_of_nonneg_right paid (show 0≤(x+1)^3 by positivity)
  change (x+1)^4*m ≤ x^4
  linarith only [cut, x0, sq_nonneg x, show 0≤x^2 by positivity]

theorem shift_all (h : Rate q Z) {x : ℝ} (u : 8*(Z:ℝ) ≤ x) (i : ℕ) :
    (x+i)^4*((1+q)/2)^i ≤ x^4 := by
  induction i
  · simp
  rename_i i ih
  have a := h.shift_quartic (u.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)))
  rw [Nat.cast_succ,←add_assoc,pow_succ' ((1+q)/2) i,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg h.middle.nonneg i)).trans ih

-- A fourth-moment majorant at the original rate. The difference
-- at consecutive arguments is bounded by the derivative at the right end.
def start : ℕ := (stairHeight+1)*stairSpan

def poly (z y : ℝ) : ℝ := y^4+4*z*y^3+12*z^2*y^2+24*z^3*y+24*z^4

theorem poly_pos (z y : ℝ) (p : 0≤z) (l : 0≤y) : 0≤poly z y := by
  unfold poly
  positivity

theorem batch_term (i : ℕ) :
    ((phase i:ℝ)+1)^4*(stairSpan:ℝ)^4 ≤ ((start:ℝ)+i)^4 := by
  have v : (phase i+1)*stairSpan ≤ start+i := by
    have d := Nat.div_mul_le_self i stairSpan
    rw [phase,stair,start,add_mul,add_mul,add_mul]
    omega
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast v) _

variable (h : Rate q Z)
include h

theorem difference {y : ℝ} (p : 0≤y) :
    y^4 ≤ (Z:ℝ)*poly Z y-q*((Z:ℝ)*poly Z (y+1)) := by
  have e := mul_le_mul_of_nonneg_right h.gap
    (poly_pos (Z:ℝ) (y+1) (by positivity) (by positivity))
  have a : (Z:ℝ)*poly Z (y+1) + y^4 ≤ (Z:ℝ)*poly Z y+poly Z (y+1) := by
    have v : (Z:ℝ)*poly Z y+poly Z (y+1)-((Z:ℝ)*poly Z (y+1) + y^4) =
        4*y^3+6*y^2+4*y+1+Z*(6*y^2+8*y+3)+Z^2*(12*y+8)+12*Z^3 := by
      unfold poly
      ring
    apply sub_nonneg.mp
    rw [v]
    positivity
  linarith only [e,a]

theorem fee (i : ℕ) :
    feeScale q i*(stairSpan:ℝ)^4 ≤
      6*Z*poly Z (start+i)*q^i-6*Z*poly Z (start+((i+1:ℕ):ℝ))*q^(i+1) := by
  have q0 := h.nonneg
  have v := (batch_term i).trans (h.difference (by positivity))
  calc
    _ = 6*q^i*(((phase i:ℝ)+1)^4*(stairSpan:ℝ)^4) := by unfold feeScale;ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left v (by positivity : 0≤6*q^i)).trans_eq (by
      rw [Nat.cast_succ,←add_assoc,pow_succ q i]
      ring)

theorem subtotal (n : ℕ) :
    (∑ i∈range n, feeScale q i)*(stairSpan:ℝ)^4 ≤
      6*Z*poly Z start-6*Z*poly Z (start+n)*q^n := by
  induction n
  · simp
  rename_i n ih
  rw [sum_range_succ,add_mul]
  exact (add_le_add ih (h.fee n)).trans_eq (by ring)

theorem batch_bound :
    wholeScale q*(stairSpan:ℝ)^4 ≤ 6*Z*poly Z start := by
  have q0 := h.nonneg
  have sp : 0<(stairSpan:ℝ)^4 := pow_pos (by exact_mod_cast stairSpan_pos) _
  apply (le_div_iff₀ sp).mp
  refine (fee_summable q0 h.below).tsum_le_of_sum_range_le ?_
  intro n
  have a := poly_pos (Z:ℝ) (start+n) (by positivity) (by positivity)
  exact (le_div_iff₀ sp).mpr ((h.subtotal n).trans (sub_le_self _ (by positivity)))

theorem fee_bound (w : start≤3*Z) : wholeScale q≤2*(↑(20*Z:ℕ):ℝ)^6 := by
  have a : (start:ℝ) ≤ 3*Z := by exact_mod_cast w
  have b : (1:ℝ)≤Z := by exact_mod_cast h.positive
  have c : poly Z start ≤ poly Z (3*Z) := by unfold poly;gcongr
  have d : 1≤(stairSpan:ℝ)^4 := one_le_pow₀ (by exact_mod_cast stairSpan_pos)
  calc
    _ ≤ wholeScale q*(stairSpan:ℝ)^4 := le_mul_of_one_le_right (scale_pos h.nonneg) d
    _ ≤ 6*Z*poly Z start := h.batch_bound
    _ ≤ 6*Z*poly Z (3*Z) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = 2358*(Z:ℝ)^5 := by unfold poly;ring
    _ ≤ 128000000*(Z:ℝ)^6 := by
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ b (by decide)) (by positivity) (by positivity)
    _ = _ := by push_cast;ring

end Rate

def scoreLimit (R : ℕ) := (6+premium)*faultCap+4*R^6

theorem score_bound {C : ℝ} {G : ℕ} (h : Rate q Z)
    (w : Rate.start≤3*Z) (u : (20*Z)^6*G≤R^6) (v : C≤G) :
    Odds.coefficient q C≤scoreLimit R := by
  have b := h.fee_bound w
  have t := mul_le_mul v b (scale_pos h.nonneg) (Nat.cast_nonneg _)
  have e : (↑(20*Z:ℕ):ℝ)^6*G ≤ (R:ℝ)^6 := by exact_mod_cast u
  rw [Odds.coefficient,scoreLimit]
  push_cast
  linarith only [t,e]

theorem plateau_bound {C : ℝ} {G P : ℕ} (h : Rate q Z)
    (pay : 3*Z*(Rate.start^4+4*Z*Rate.start^3+12*Z^2*Rate.start^2+
       24*Z^3*Rate.start+24*Z^4)*G≤P^6*stairSpan^4) (v : C≤G) :
    Odds.coefficient q C≤scoreLimit P := by
  have t := mul_le_mul v h.batch_bound
    (mul_nonneg (scale_pos h.nonneg) (by positivity)) (Nat.cast_nonneg _)
  have e : 3*(Z:ℝ)*Rate.poly Z Rate.start*G ≤ (P:ℝ)^6*(stairSpan:ℝ)^4 := by
    unfold Rate.poly
    exact_mod_cast pay
  have b : C * wholeScale q ≤ 2*(P:ℝ)^6 := by
    apply le_of_mul_le_mul_right _ (pow_pos (by exact_mod_cast stairSpan_pos : 0<(stairSpan:ℝ)) 4)
    linarith only [t,e]
  rw [Odds.coefficient,scoreLimit]
  push_cast
  linarith only [b]

theorem final_error (v : 4000000≤R) (paid : (6+premium)*faultCap≤R^8) :
    Assemble.error (scoreLimit R) 2≤R^9 := by
  have b : R^6≤R^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have a : 1≤R^8 := Nat.pow_pos (by omega)
  rw [pow_succ' R 8]
  apply le_trans _ (Nat.mul_le_mul_right (R^8) v)
  unfold Assemble.error Cost.budget Cost.allowance scoreLimit
  omega

end
end Barrier.Effective
