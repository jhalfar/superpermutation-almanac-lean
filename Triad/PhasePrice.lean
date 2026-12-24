-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.ProductLoss
import Mathlib.Tactic.IntervalCases

/-! The first three levels have at most nine short beacons in total.
Only the terminal level can use the full set of kinds. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem gradual (n : ℕ) :
    (∑ i∈range n, 1/(3:ℝ)^width i)+(24-(n%16:ℕ)+2*((4-n:ℕ):ℝ))/(3:ℝ)^(n/16+9) ≤ 32/(3:ℝ)^9 := by
  induction n
  · norm_num
  rename_i n ih
  rw [sum_range_succ,add_assoc]
  apply le_trans _ ih
  apply add_le_add_right
  by_cases z : n<4
  · interval_cases n <;> norm_num [width]
  have e : width n=n/16+9 := by unfold width;omega
  rw [e,show 4-n=0 by omega,show 4-(n+1)=0 by omega]
  simp only [Nat.cast_zero,mul_zero,add_zero]
  by_cases y : n%16=15
  · have h : (n+1)/16+9=n/16+9+1 := by omega
    rw [h,pow_succ _ (n/16+9),y,show (n+1)%16=0 by omega,div_mul_eq_div_div]
    have d : 0<(3:ℝ)^(n/16+9) := by positivity
    generalize (3:ℝ)^(n/16+9)=w at d ⊢
    field_simp
    norm_num
  rw [show (n+1)/16=n/16 by omega,show (n+1)%16=n%16+1 by omega,Nat.cast_add,Nat.cast_one,←add_div]
  exact le_of_eq (by ring)

theorem phase_head (n : ℕ) (u : 3≤n) :
    ∑ i∈range n, 1/(3:ℝ)^phaseWidth i ≤ 3/27 + 32/3^9 := by
  have v : (((n%16:ℕ)):ℝ)≤24 := by exact_mod_cast (show n%16≤24 by omega)
  have h := le_trans (le_add_of_nonneg_right (div_nonneg (add_nonneg (sub_nonneg.mpr v) (by positivity))
    (by positivity))) (gradual n)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sum_range_add] at h ⊢
  have rest (i : ℕ) : phaseWidth (3+i)=width (3+i) :=
    ite_eq_right (by omega : ¬3+i<3)
  simp only [rest]
  exact add_le_add (by norm_num [Finset.sum_range_succ,phaseWidth])
    (le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)) h)

theorem sparse_loss (H : ℕ) :
    ∑ u∈stages H, 1/(3:ℝ)^phaseWidth u.2 ≤ 2/5 := by
  have dis : Disjoint (range 3 ×ˢ range (max 3 H)) (range kinds ×ˢ {max 3 H}) := by
    rw [disjoint_left]
    intro u a b
    have e := mem_singleton.mp (mem_product.mp b).2
    exact (ne_of_lt (mem_range.mp (mem_product.mp a).2)) e
  rw [stages,sum_union dis,sum_product,sum_product]
  simp only [sum_singleton,sum_const,card_range,nsmul_eq_mul]
  have z : phaseWidth (max 3 H)=width (max 3 H) :=
    ite_eq_right (by omega : ¬max 3 H<3)
  have t : 1/(3:ℝ)^phaseWidth (max 3 H) ≤ 1/3^8 := by
    rw [z]
    exact one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by unfold width;omega))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (phase_head _ (le_max_left 3 H)) (by positivity))
    (mul_le_mul_of_nonneg_left t (by positivity))) ?_
  rw [kinds]
  norm_num

theorem phase_loss (H : ℕ) :
    ∑ u∈stages H, 1/(3:ℝ)^phaseWidth u.2 ≤ 1/2 :=
  (sparse_loss _).trans (by norm_num)

theorem phase_card (H : ℕ) :
    (options H).card≤(phaseDeck H).card ∧ (phaseDeck H).card≤2*(options H).card := by
  simp only [phaseDeck,options,range_card,card_erase_of_mem (strings_zero _),strings_card]
  exact ⟨prod_le_prod (fun _ _ => Nat.sub_le _ _),half_product _ (phase_loss H)⟩

end
end Barrier.Lift.Wiring
