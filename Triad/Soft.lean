import Triad.Suppression

-- Discount a prefix erased at one specified gap.
namespace Barrier.Lottery
noncomputable section
open Finset
open scoped Classical
variable {A B : ℕ→Type} {k n a : ℕ} {q : ℝ}

theorem product_excess (f : ℕ → ℝ) (c : ℕ → ℕ) (large : 4≤a) (half : 1≤2*q)
    (low : ∀ i<k, 0≤f i) (high : ∀ i<k, f i≤q)
    (small : ∀ i<k, (a:ℝ)*(c i:ℝ)*f i≤1) :
    (a:ℝ)*((∑ i∈range k, c i : ℕ):ℝ)*(∏ i∈range k, f i)≤4*q^k := by
  have pq : 0≤q := by linarith
  induction k
  · simp
  rename_i k ih
  have l := low k (Nat.lt_succ_self _)
  have old := ih (fun i h => low _ (Nat.lt_succ_of_lt h))
    (fun i h => high _ (Nat.lt_succ_of_lt h)) (fun i h => small _ (Nat.lt_succ_of_lt h))
  rw [sum_range_succ,prod_range_succ,Nat.cast_add,pow_succ]
  by_cases z : c k=0
  · rw [z,Nat.cast_zero,add_zero,←mul_assoc,←mul_assoc]
    exact mul_le_mul old (high k (Nat.lt_succ_self _)) l (by positivity)
  have lb : 4≤(a:ℝ) := by exact_mod_cast large
  have pos : 1≤(c k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have s := small k (Nat.lt_succ_self _)
  have cut : 2*f k≤q := by
    have d : 4≤(a:ℝ)*c k := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right d l]
  have bb : (∏ i∈range k, f i)≤q^k := by
    calc
      _ ≤ ∏ _∈range k, q := prod_le_prod₀
        (fun i h => low i (Nat.lt_succ_of_lt (mem_range.mp h)))
        (fun i h => high i (Nat.lt_succ_of_lt (mem_range.mp h)))
      _ = _ := by simp
  have nn : 0≤∏ i∈range k, f i := prod_nonneg (fun i h => low i (Nat.lt_succ_of_lt (mem_range.mp h)))
  rw [mul_add,add_mul,←mul_assoc,mul_mul_mul_comm (a:ℝ) (c k:ℝ)]
  have t := mul_le_mul_of_nonneg_right old l
  have u := mul_le_mul_of_nonneg_left cut (pow_nonneg pq k)
  have v := mul_le_mul_of_nonneg_left half (pow_nonneg pq k)
  have w := mul_le_mul_of_nonneg_right s nn
  linarith

namespace Suppress
variable {p : (i : ℕ) → Lottery (A i)} {r : (i : ℕ) → Lottery (B i)}
  {block : (i : ℕ) → ((j : ℕ) → A j) → B i → Prop}
  (h : Suppress p r n q block) (G : (i : ℕ) → A i → Prop)

def screened (i : ℕ) (u : A i) := if G i u then min 1 (h.factor i u) else 0

def screen : Suppress p r n q (fun i x v => block i x v ∧ G i (x i)) := by
  refine ⟨h.screened G,?_,?_⟩
  · intro i l x
    unfold screened
    split
    · exact le_min ((r i).prob_le _)
        (((r i).prob_mono fun _ t => t.1).trans (h.cap i l x))
    rename_i z
    apply le
    intro v
    simp [flag,z]
  intro i l
  refine le_trans ?_ (h.mean _ l)
  apply mono
  intro u
  unfold screened
  split
  · exact min_le_right _ _
  exact h.positive l _

include h
theorem charged (l : k<n) (c : ℕ→ℕ) (large : 4≤a) (half : 1≤2*q)
    (small : ∀ i<k, (a:ℝ)*(c i:ℝ)*(p i).prob (G i)≤1)
    {P : ((i : ℕ) → A i) → ((i : ℕ) → B i) → Prop}
    (T : A k → B k → Prop)
    (test : ∀ x y, P x y → (∀ i∈range k, block i x (y i) ∧ G i (x i)) ∧ T (x k) (y k)) :
    (a:ℝ)*((∑ i∈range k, c i : ℕ):ℝ)*(draws p n).avg (fun x => (draws r n).prob (P x)) ≤
      4*q^k*(p k).avg (fun u => (r k).prob (T u)) := by
  let z := h.screen G
  have sm (i : ℕ) (lo : i<k) : (a:ℝ)*(c i:ℝ)*(p i).avg (z.factor i)≤1 := by
    refine le_trans ?_ (small i lo)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mono
    intro u
    change h.screened G i u ≤ flag (G i u)
    by_cases b : G i u
    · simpa only [screened,flag,b,ite_true] using min_le_left (1:ℝ) (h.factor i u)
    simp [screened,flag,b]
  have e := product_excess (fun i => (p i).avg (z.factor i)) c large half
    (fun i m => (p i).nonneg (z.positive (m.trans l))) (fun i m => z.mean i (m.trans l)) sm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e ((p k).nonneg
    (fun u => (r k).prob_pos (T u))))
  rw [mul_assoc ((a:ℝ)*_) _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← together p z.factor (fun u => (r k).prob (T u)) l]
  apply mono
  intro x
  refine le_trans ((draws r n).prob_mono (test x)) ?_
  simp only [prob,flag_and,every_flag]
  rw [together r (fun i t => flag (block i x t)*flag (G i (x i))) (fun v => flag (T (x k) v)) l]
  rw [← show (∏ i∈range k, (r i).prob (fun v => block i x v ∧ G i (x i)))=
    (∏ i∈range k, (r i).avg (fun t => flag (block i x t)*flag (G i (x i)))) by simp only [prob,flag_and]]
  exact mul_le_mul_of_nonneg_right (z.fixed l.le x) ((r k).prob_pos _)

end Suppress
end
end Barrier.Lottery
