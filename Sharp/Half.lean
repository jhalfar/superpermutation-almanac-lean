import Sharp.Threshold
import AlmanacDefs
import ConstAsym.Remainder8

open Round4.Rate

namespace TwoErasures
open Census

variable {m n h : ℕ}

theorem expo (d : 16 ≤ m) :
    1+((degree m:ℝ)+1)*(1/2-3/(m:ℝ)) ≤ ((m^2-5*m : ℕ):ℝ) := by
  have dm : (16:ℝ) ≤ m := by exact_mod_cast d
  have big : 5*m ≤ m^2 := by nlinarith
  rw [Nat.cast_sub big]
  unfold degree
  push_cast
  have pos : 0 < (m:ℝ) := by linarith
  field_simp
  nlinarith

theorem power_estimate (a : Range m h n) :
    (24:ℝ)/saving m h ≤ (n:ℝ)^(-(1/2:ℝ)+3/(m:ℝ)) := by
  have dm : (16:ℝ) ≤ m := by exact_mod_cast a.dim
  have hb : (4096:ℝ) ≤ h := by exact_mod_cast a.base
  have h1 : (1:ℝ) ≤ h := by linarith
  have hp := a.pos
  have np : 0 < n := (show 0 < h^degree m by positivity).trans_le a.low
  have nr : 0 < (n:ℝ) := by positivity
  have rp : 0 ≤ (1/2:ℝ)-3/(m:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith)]
    linarith
  have en : (n:ℝ) ≤ (h:ℝ)^(degree m+1) := by
    have g : n ≤ h^(degree m+1) := by
      rw [pow_succ,mul_comm]
      exact a.high.trans (Nat.mul_le_mul_right _ (by have := a.base; omega))
    exact_mod_cast g
  have pn : (0:ℝ) < saving m h := by unfold saving; positivity
  rw [show -(1/2:ℝ)+3/(m:ℝ) = -(1/2-3/(m:ℝ)) by ring,Real.rpow_neg nr.le,←one_div,
    div_le_div_iff₀ pn (by positivity),one_mul]
  apply (mul_le_mul (by linarith : (24:ℝ) ≤ h)
    (Real.rpow_le_rpow nr.le en rp) (by positivity) (by positivity)).trans
  unfold saving
  rw [←Real.rpow_natCast_mul (by positivity),Nat.cast_add_one]
  rw [mul_comm,←Real.rpow_add_one (by linarith : (h:ℝ)≠0)]
  rw [Nat.cast_pow,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by rw [add_comm]; exact expo a.dim)
#print axioms TwoErasures.power_estimate

theorem scale_upper (dim : 16 ≤ m) (large : threshold m ^ degree m ≤ n) :
    Upper n ((n:ℝ)^(-(1/2:ℝ)+3/(m:ℝ))) := by
  obtain ⟨h,a,w,c,l⟩ := finite_upper dim large
  refine ⟨w,c,l.trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (add_le_add_right (power_estimate a) _) (by positivity)) _

theorem Upper.increase {x y : ℝ} (a : Upper n x) (le : x ≤ y) : Upper n y := by
  obtain ⟨w,c,l⟩ := a
  exact ⟨w,c,l.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (add_le_add_right le _) (by positivity)) _)⟩

theorem eventual_upper (ε : ℝ) (p : 0 < ε) :
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n → 16 ≤ n ∧ Upper n ((n:ℝ)^(-(1/2:ℝ)+ε)) := by
  let m := ⌈3/ε⌉₊+16
  have dim : 16 ≤ m := by unfold m; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have bound : 3/ε ≤ (m:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (by unfold m; omega : ⌈3/ε⌉₊ ≤ m))
  have le : 3/(m:ℝ) ≤ ε := (div_le_iff₀ mp).mpr (by rw [mul_comm]; exact (div_le_iff₀ p).mp bound)
  refine ⟨threshold m ^ degree m + 16,?_⟩
  intro n big
  refine ⟨by omega,(scale_upper dim (by omega : threshold m ^ degree m ≤ n)).increase ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)

/-- The lower estimate is the existing Fritsch–Halfar bound. -/

theorem lower_estimate (ε : ℝ) (p : 0 < ε) (hn : 16 ≤ n) :
    baseline n + 2*(n-4).factorial - (n-4).factorial*(n:ℝ)^(-(1/2:ℝ)+ε) ≤ ConstAsym.L n := by
  have lo : (16:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have core : 2/((n:ℝ)-4) ≤ (n:ℝ)^(-(1/2:ℝ)+ε) := by
    apply le_trans (b:=(4:ℝ)/n)
    · rw [div_le_div_iff₀ (by linarith) np]
      linarith
    rw [div_le_iff₀ np,←Real.rpow_add_one np.ne']
    apply le_trans (b:=(n:ℝ)^(1/2:ℝ))
    · rw [←Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) np.le).mpr (by linarith)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have lower := ConstAsym.lower2_ratio (n:=n) (by omega)
  unfold SuperpermutationBounds.F3 at lower
  have r := (Rat.cast_le (K:=ℝ)).mpr lower
  push_cast at r
  have fact : 0 < ((n-4).factorial : ℝ) := by positivity
  unfold baseline
  linarith only [(le_div_iff₀ fact).mp r,mul_le_mul_of_nonneg_right core fact.le]
#print axioms TwoErasures.eventual_upper
#print axioms TwoErasures.lower_estimate

noncomputable def referenceLength (n : ℕ) := baseline n + 2*(n-4).factorial

theorem half (ε : ℝ) (p : 0 < ε) :
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      |(ConstAsym.L n:ℝ)-referenceLength n| ≤ (n-4).factorial * (n:ℝ)^(-(1/2:ℝ)+ε) := by
  obtain ⟨n₀,u⟩ := eventual_upper ε p
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨big,w,c,l⟩ := u n hn
  have h : (ConstAsym.L n:ℝ) ≤ w.length := by exact_mod_cast ConstAsym.L_le_length c
  have other := lower_estimate ε p big
  unfold referenceLength
  exact abs_le.mpr ⟨by linarith only [other],by linarith only [h,l]⟩
#print axioms TwoErasures.half
end TwoErasures
