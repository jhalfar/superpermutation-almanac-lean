import Sharp.Finite

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M n m h k : ℕ}


def powerCost (a : ℕ) := 4*(2*(2*a+1))^(2*a+1)

theorem power_large {a : ℕ} (bound : powerCost a ≤ h) :
    (2*h^a)^2 ≤ 2^h := by
  let d := 2*a+1
  have pos : 0 < d := by unfold d; omega
  have q : (2*h^a)^2*(2*d)^d ≤ h^d := by
    change 4*(2*d)^d ≤ h at bound
    rw [mul_pow,←pow_mul,mul_comm a 2]
    change 2^2*h^(2*a)*(2*d)^d ≤ h^(2*a+1)
    rw [pow_succ h (2*a)]
    linarith only [Nat.mul_le_mul_left (h^(2*a)) bound]
  have e : 1*h ≤ 2*d*(1+h/d*(2-1)) := by
    have f := Nat.lt_mul_div_succ h pos
    norm_num
    linarith
  have g := ratio_growth (by decide : 1 ≤ 2) (by decide) e (Nat.div_mul_le_self h d) q
  simpa only [one_pow,mul_one] using g

def threshold (m : ℕ) :=
  4096 + 2*(2*(m^2+9))^(m^2+9) + (2*(m^2+9)+2) + budget m m 1 +
    2*degree m + powerCost (degree m)

theorem bracket {a B : ℕ} (pos : 0 < a) (le : B^a ≤ n) :
    ∃ h, B ≤ h ∧ h^a ≤ n ∧ n < (h+1)^a := by
  have ex : ∃ t : ℕ, n < (t+1)^a := ⟨n,(Nat.lt_succ_self _).trans_le (Nat.le_self_pow pos.ne' _)⟩
  let h := Nat.find ex
  have high : n < (h+1)^a := Nat.find_spec ex
  have low : B ≤ h := by
    by_contra! p
    exact high.not_ge ((Nat.pow_le_pow_left p a).trans le)
  refine ⟨h,low,?_,high⟩
  by_cases z : h=0
  · rw [z,zero_pow pos.ne']
    omega
  have v := Nat.find_min ex (show h-1 < h by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at v
  exact le_of_not_gt v

theorem scale_exists (d : 16 ≤ m) (large : threshold m ^ degree m ≤ n) :
    ∃ h, Range m h n := by
  obtain ⟨h,hb,lo,hi⟩ := bracket (by unfold degree; omega : 0 < degree m) large
  unfold threshold at hb
  have h2 : (h+1)^degree m ≤ 2*h^degree m :=
    safe_loss (by omega) (by omega) (by rw [Nat.add_sub_cancel_left,mul_one]; omega)
  have bound := hi.le.trans h2
  exact ⟨h,d,by omega,by omega,by omega,by omega,lo,bound,
    (Nat.pow_le_pow_left bound 2).trans (power_large (by omega))⟩

theorem finite_upper (d : 16 ≤ m) (large : threshold m ^ degree m ≤ n) :
    ∃ h, Range m h n ∧ Upper n (24/saving m h) := by
  obtain ⟨h,a⟩ := scale_exists d large
  exact ⟨h,a,a.upper⟩
#print axioms TwoErasures.Census.finite_upper
end Census
end TwoErasures
