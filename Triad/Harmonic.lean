import Triad.Balanced

/-! The leading constant of the miss probability is exactly three. -/
namespace Triad.Walk
noncomputable section
open Finset

def harm : ℕ → ℝ
  | 0 => 0
  | n+1 => harm n + 1/(n+1:ℝ)

def gap (k : ℕ) := (3*k+1:ℝ)*central k

def miss (n : ℕ) (d : Point) := 1 - chance n d

theorem harm_nonneg (k : ℕ) : 0 ≤ harm k := by
  induction k
  case zero => rw [harm]
  case succ k ih => rw [harm]; positivity

theorem harm_one (k : ℕ) (u : 1 ≤ k) : 1 ≤ harm k := by
  induction k,u using Nat.le_induction
  case base => norm_num [harm]
  case succ k _ ih =>
    rw [harm]
    exact le_add_of_le_of_nonneg ih (by positivity)

theorem gap_pos (k : ℕ) : 0 < gap k :=
  mul_pos (by positivity) (wt_pos _ _ _ _)

theorem gap_increment (k : ℕ) : gap k - gap (k+1) = adjacent k - central (k+1) := by
  apply mul_left_cancel₀ (show (3*(k:ℝ)+3)≠0 by positivity)
  unfold gap
  rw [Nat.cast_succ]
  linarith only [center_ratio k,adjacent_step k]

theorem exact_gap (k : ℕ) (c : Color) :
    visits (3*k) 0 - visits (3*k) (near c) = gap k := by
  induction k
  case zero =>
    have z : ¬Zero (near c) := by
      intro p
      have q := p c (up c)
      norm_num [near] at q
    norm_num [visits,atZero,z,show Zero 0 from fun _ _ => rfl,gap,central,wt]
  case succ k ih =>
    rw [triple_zero,triple_near]
    linarith only [ih,gap_increment k]

theorem gap_drop (k : ℕ) :
    (9*((k:ℝ)+1)^2) * (gap k - gap (k+1)) = gap k := by
  unfold gap
  rw [Nat.cast_succ]
  linarith only [congrArg (fun x : ℝ => (3*k+4)*x) (center_ratio k)]

theorem gap_mono (k : ℕ) : gap (k+1) ≤ gap k := by
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<9*(k+1:ℝ)^2 by positivity)
  rw [gap_drop]
  exact (gap_pos _).le

theorem estimate_step (k : ℕ) :
    gap (k+1)/(k+1:ℝ) ≤ 3*central (k+1) + 3*(gap k-gap (k+1)) := by
  have t := gap_mono k
  have a : (3*(k:ℝ)+3)*central (k+1) ≤ gap k := by
    refine le_trans ?_ t
    rw [gap,Nat.cast_succ]
    linarith only [show 0 < central (k+1) from wt_pos _ _ _ _]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<3*k+3 by positivity)
  have f : gap (k+1) = (3*k+4:ℝ)*central (k+1) := by
    rw [gap,Nat.cast_succ]
    ring
  linarith only [gap_drop k,a,congrArg (fun x : ℝ => (3*k+3)*x) f]

theorem potential_lower (k : ℕ) : gap k*(harm k+3) ≤ 3*visits (3*k) 0 := by
  induction k
  case zero => norm_num [gap,central,wt,harm,visits,atZero,show Zero 0 from fun _ _ => rfl]
  case succ k ih =>
    rw [harm,triple_zero]
    have e := estimate_step k
    rw [div_eq_mul_inv] at e
    rw [one_div]
    linarith only [e,ih,mul_le_mul_of_nonneg_right (gap_mono k) (harm_nonneg k)]

theorem upper_harm (k : ℕ) (c : Color) : miss (3*k) (near c) * (harm k+3) ≤ 3 := by
  have a : miss (3*k) (near c) * visits (3*k) 0 ≤ gap k := by
    unfold miss
    linarith only [first_hit (3*k) (near c),exact_gap k c]
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one (zero_le_start (3*k)))
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ harm k+3 by linarith [harm_nonneg k]),potential_lower k]

theorem potential_upper (k : ℕ) (u : 4 ≤ k) :
    visits (3*k) 0 ≤ (k:ℝ)*central k*(harm k+11/3) := by
  induction k,u using Nat.le_induction
  case base =>
    change visits (3*(0+1+1+1+1)) 0 ≤ _
    rw [triple_zero,triple_zero,triple_zero,triple_zero]
    norm_num [visits,atZero,show Zero 0 from fun _ _ => rfl,central,wt,Nat.factorial,harm]
  case succ k _ ih =>
    have e := ih.trans (mul_le_mul_of_nonneg_right (central_step k) (show 0 ≤ harm k+11/3 by linarith [harm_nonneg k]))
    rw [triple_zero,harm,Nat.cast_succ]
    have f : ((k:ℝ)+1)*(1/(k+1:ℝ))=1 := by field_simp
    linarith only [e,congrArg (fun x : ℝ => x*central (k+1)) f]

theorem miss_nonneg (t : ℕ) (d : Point) : 0 ≤ miss t d :=
  sub_nonneg.mpr (chance_le_one t d)

theorem miss_anti {t u : ℕ} (h : t ≤ u) (d : Point) : miss u d ≤ miss t d :=
  sub_le_sub_left (longer _ _ h _) _

theorem miss_zero (j : ℕ) (d : Point) (v : Zero d) : miss j d = 0 := by
  cases j <;> simp [miss,chance,atZero,v]

theorem miss_succ (j : ℕ) (d : Point) (v : ¬ Zero d) :
    miss (j+1) d = avg fun c => miss j (Incr d c) := by
  unfold miss
  rw [chance,ite_eq_right v]
  unfold avg
  ring

theorem renewal (n : ℕ) (d : Point) : visits n 0 - visits n d =
    ∑ j ∈ range (n+1), returns (n-j) 0 * miss j d := by
  induction n generalizing d
  case zero => simp [visits,returns,miss,chance,atZero,show Zero 0 from fun _ _ => rfl]
  case succ n ih =>
    by_cases v : Zero d
    · simp [at_zero _ v,miss_zero _ d v]
    rw [sum_range_succ',visits_succ (d:=0) n,visits]
    have p : miss 0 d = 1 := by simp [miss,chance,atZero,v]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,p,mul_one,miss_succ _ d v,atZero,ite_eq_right v]
    simp only [avg,div_eq_mul_inv,← mul_assoc,mul_add,sum_add_distrib,← sum_mul]
    linarith only [ih (Incr d 0),ih (Incr d 1),ih (Incr d 2)]

theorem rev_visits (n : ℕ) :
    ∑ j ∈ range (n+1), returns (n-j) 0 = visits n 0 := by
  induction n
  case zero => simp [visits,returns]
  case succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih,visits_succ]

theorem tail_renewal (k : ℕ) (d : Point) :
    ∑ j ∈ range (3*k+1), returns (6*k-(3*k+j)) 0 * miss (3*k+j) d ≤ visits (3*k) 0 * miss (3*k) d := by
  rw [← rev_visits,sum_mul]
  apply sum_le_sum
  intro i _
  rw [show 6*k-(3*k+i) = 3*k-i by omega]
  exact mul_le_mul_of_nonneg_left (miss_anti (by omega) d) (returns_nonneg _ _)

theorem central_anti {k j : ℕ} (e : k ≤ j) : central j ≤ central k := by
  induction j,e using Nat.le_induction
  case base => exact le_rfl
  case succ j _ ih => exact ((interleave j).1.trans (interleave j).2).trans ih

def partialMiss (k : ℕ) (d : Point) := ∑ j ∈ range k, miss (3*j) d

theorem head_renewal (k b : ℕ) (d : Point) (v : b ≤ k) :
    ∑ j ∈ range (3*b), returns (6*k-j) 0 * miss j d ≤ central k * partialMiss b d := by
  induction b
  case zero => simp [partialMiss]
  case succ b ih =>
    have u := ih (by omega)
    rw [show 3*(b+1)=3*b+2+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
    rw [center_off (n:=6*k-(3*b+2)) (by omega),center_off (n:=6*k-(3*b+1)) (by omega)]
    rw [show 6*k-3*b=3*(2*k-b) by omega,center_exact]
    have a := mul_le_mul_of_nonneg_right (central_anti (show k ≤ 2*k-b by omega)) (miss_nonneg (3*b) d)
    have t : partialMiss (b+1) d = partialMiss b d + miss (3*b) d := sum_range_succ _ _
    rw [t]
    linarith only [a,u]

theorem renew_bound (k : ℕ) (c : Color) : gap (2*k) ≤ central k * partialMiss k (near c) +
    visits (3*k) 0 * miss (3*k) (near c) := by
  rw [← exact_gap _ c,show 3*(2*k)=6*k by omega,renewal]
  rw [show 6*k+1=3*k+(3*k+1) by omega,sum_range_add]
  exact add_le_add (head_renewal _ _ _ le_rfl) (tail_renewal _ _)

theorem harm_three (k : ℕ) (u : 2 ≤ k) : 3/2 ≤ harm k := by
  induction k,u using Nat.le_induction
  case base => norm_num [harm]
  case succ k _ ih =>
    rw [harm]
    exact le_add_of_le_of_nonneg ih (by positivity)

theorem harm_four (k : ℕ) (u : 4 ≤ k) : 2 ≤ harm k := by
  induction k,u using Nat.le_induction
  case base => norm_num [harm]
  case succ k _ ih =>
    rw [harm]
    exact le_add_of_le_of_nonneg ih (by positivity)

theorem avg_step (k : ℕ) :
    3*k/(harm k+3/2) + 3/(harm k+3) ≤ 3*(k+1)/(harm (k+1)+3/2) := by
  by_cases e : k=0 ∨ k=1
  · rcases e with rfl|rfl <;> norm_num [harm]
  have z := harm_three k (by omega)
  rw [harm]
  field_simp
  nlinarith only [z,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) k)]

theorem average_bound (k : ℕ) (c : Color) : partialMiss k (near c) ≤ 3*k/(harm k+3/2) := by
  induction k
  case zero => simp [partialMiss]
  case succ k ih =>
    have p : 0 < harm k + 3 := by linarith [harm_nonneg k]
    have t : partialMiss (k+1) (near c) = partialMiss k (near c) + miss (3*k) (near c) := sum_range_succ _ _
    rw [t,Nat.cast_succ]
    exact (add_le_add ih ((le_div_iff₀ p).mpr (upper_harm k c))).trans (avg_step k)

theorem times_central (m k : ℕ) (u : k ≤ m) : (k:ℝ)*central k ≤ m*central m := by
  induction m,u using Nat.le_induction
  case base => exact le_rfl
  case succ m _ ih =>
    rw [Nat.cast_succ]
    exact ih.trans (central_step m)

theorem sandwich_estimate (k : ℕ) (u : 4 ≤ k) (c : Color) :
    3 ≤ 3/(harm k+3/2) + (harm k+11/3)*miss (3*k) (near c) := by
  have t := times_central (2*k) k (by omega)
  have f : 3*((k:ℝ)*central k) ≤ gap (2*k) := by
    unfold gap
    linarith only [t,show 0 < central (2*k) from wt_pos _ _ _ _]
  have z := mul_le_mul_of_nonneg_left (average_bound k c) (show 0 ≤ central k from (wt_pos _ _ _ _).le)
  have p := mul_le_mul_of_nonneg_right (potential_upper k u) (miss_nonneg (3*k) (near c))
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ) * central k from mul_pos (by positivity) (wt_pos _ _ _ _))
  simp only [div_eq_mul_inv] at z ⊢
  linarith only [f,z,p,renew_bound k c]

theorem lower_estimate (h x : ℝ) (u : 2 ≤ h)
    (v : 3 ≤ 3/(h+3/2) + (h+11/3)*x) : 3 ≤ x*(h+6) := by
  have e : 0 < h+3/2 := by linarith
  have b : 0 < h+11/3 := by linarith
  have w : 0 < h+6 := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos e b)
  rw [← sub_le_iff_le_add',div_eq_mul_inv] at v
  have t := mul_le_mul_of_nonneg_right v (mul_pos e w).le
  field_simp at t
  linarith only [u,mul_le_mul_of_nonneg_right t w.le]

theorem small_estimate (k : ℕ) (u : k ≤ 3) (c : Color) :
    3 ≤ (1-visits (3*k) (near c))*(harm k+6) := by
  have z : ¬Zero (near c) := by
    intro p
    have q := p c (up c)
    norm_num [near] at q
  have e : k=0 ∨ k=0+1 ∨ k=0+1+1 ∨ k=0+1+1+1 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> (try simp only [triple_near]) <;> norm_num [visits,atZero,z,adjacent,wt,Nat.factorial,harm]

theorem lower_harm (k : ℕ) (c : Color) : 3 ≤ miss (3*k) (near c)*(harm k+6) := by
  rcases le_or_gt 4 k with u|u
  · exact lower_estimate _ _ (harm_four k u) (sandwich_estimate k u c)
  have f := horizon (3*k) 0 (near c)
  simp only [Nat.add_zero,visits,atZero,show Zero 0 from fun _ _ => rfl,ite_true,mul_one] at f
  apply (small_estimate k (by omega) c).trans
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left f _) (by linarith [harm_nonneg k])

theorem triple_bounds (k : ℕ) (c : Color) :
    3/(harm k+6) ≤ miss (3*k) (near c) ∧ miss (3*k) (near c) ≤ 3/(harm k+3) := by
  have v := harm_nonneg k
  exact ⟨(div_le_iff₀ (by linarith)).mpr (lower_harm k c),(le_div_iff₀ (by linarith)).mpr (upper_harm k c)⟩

end
end Triad.Walk

namespace Triad
open Walk

theorem harmonic_bounds (t : ℕ) (c : Color) :
    3/(harm ((t+2)/3)+6) ≤ ((missed t c).card:ℝ)/3^t ∧
    ((missed t c).card:ℝ)/3^t ≤ 3/(harm (t/3)+3) := by
  have f : ((missed t c).card:ℝ)/3^t = miss t (near c) := by
    rw [missed_card,mul_div_cancel_right₀ _ (by positivity)]
    rfl
  rw [f]
  exact ⟨(triple_bounds _ c).1.trans (miss_anti (by omega) _),(miss_anti (by omega) _).trans (triple_bounds _ c).2⟩

end Triad

#print axioms Triad.harmonic_bounds
