import Mosaic.Selection

/- A small total weight may be spread over many sources. Instead of deleting
a whole vertex for each nonzero pair, retain a budget at each vertex. -/
namespace Triad.Interlace.Mosaic.Toll
noncomputable section
open scoped Classical
open Finset
variable {B : Type} [Fintype B] (A : B → B → ℕ)

def bill (x y : B) : ℕ := A x y + A y x
def rate (x : B) : ℕ := ∑ y, bill A x y
def total := ∑ x, rate A x
def small := univ.filter (fun x => rate A x * Fintype.card B ≤ 2*total A)

theorem many (e : 0 < total A) : Fintype.card B ≤ 2 * (small A).card := by
  let V := Fintype.card B
  have b : (small A)ᶜ.card * (2*total A) ≤ total A * V := by
    calc
      _ = ∑ _x ∈ (small A)ᶜ, 2 * total A := by rw [sum_const]; rfl
      _ ≤ ∑ x ∈ (small A)ᶜ, rate A x * V := by
        apply sum_le_sum
        intro x h
        have v := mem_compl.mp h
        simp only [small,mem_filter,mem_univ,true_and,not_le] at v
        exact v.le
      _ ≤ ∑ x : B, rate A x * V :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = total A * V := by rw [total,sum_mul]
  have z : 2 * (small A)ᶜ.card ≤ V := by
    apply Nat.le_of_mul_le_mul_left _ e
    rw [show total A * (2 * (small A)ᶜ.card) = (small A)ᶜ.card * (2*total A) by ring]
    exact b
  rw [card_compl] at z
  dsimp only [V] at z
  omega

def fee (s : Finset B) := ∑ x ∈ s, ∑ y ∈ s, if x=y then 0 else A x y

omit [Fintype B] in
theorem fee_add {s : Finset B} {x : B} (h : x ∉ s) :
    fee A (insert x s) = fee A s + ∑ y ∈ s, bill A x y := by
  unfold fee
  rw [sum_insert h,sum_insert h,ite_eq_left rfl,zero_add]
  have e : (∑ y ∈ s, if x=y then 0 else A x y)=∑ y ∈ s, A x y := by
    refine sum_congr rfl ?_
    intro y hy
    exact ite_eq_right (fun p : x=y => h (p.symm ▸ hy))
  rw [e]
  have f (i) (d : i ∈ s) :
      (∑ y ∈ insert x s, if i=y then 0 else A i y) = A i x + ∑ y ∈ s, if i=y then 0 else A i y := by
    rw [sum_insert h,ite_eq_right (fun z : i=x => h (z ▸ d))]
  rw [sum_congr rfl f, sum_add_distrib]
  simp only [bill,sum_add_distrib]
  omega

def profit (w : ℕ) (s : Finset B) := ((w*s.card:ℕ):ℤ) - (fee A s:ℤ)

theorem opt (w : ℕ) (d : ∀ x, w ≤ A x x) :
    ∃ t : Finset B, t ⊆ small A ∧
      (∀ i ∈ t, ∑ j ∈ t.erase i, A i j ≤ w) ∧
      (∀ i ∈ small A, w ≤ ∑ j ∈ t, bill A i j) := by
  obtain ⟨t,ct,m⟩ := exists_max_image (small A).powerset (profit A w)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have g := mem_powerset.mp ct
  refine ⟨t,g,?_,?_⟩
  · intro i hi
    have e := m (t.erase i) (mem_powerset.mpr ((erase_subset i t).trans g))
    have q := fee_add A (s:=t.erase i) (notMem_erase i t)
    rw [insert_erase hi] at q
    unfold profit at e
    rw [card_erase_of_mem hi] at e
    have r := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    have h : w*(t.card-1)+w=w*t.card := by
      rw [← Nat.mul_succ,show (t.card-1).succ=t.card by omega]
    have u : ∑ j ∈ t.erase i, A i j ≤ ∑ j ∈ t.erase i, bill A i j :=
      sum_le_sum fun _ _ => Nat.le_add_right _ _
    omega
  intro i hi
  by_cases a : i ∈ t
  · exact (d i).trans ((Nat.le_add_right _ (A i i)).trans
      (single_le_sum (f:=bill A i) (fun _ _ => Nat.zero_le _) a))
  have e := m (insert i t) (mem_powerset.mpr (insert_subset hi g))
  unfold profit at e
  rw [card_insert_of_notMem a,Nat.mul_succ,fee_add A a] at e
  omega

theorem doubled : total A = 2 * ∑ x, ∑ y, A x y := by
  simp only [total,rate,bill,sum_add_distrib]
  rw [sum_comm (f:=fun i j => A j i),two_mul]

theorem pick (w : ℕ) (d : ∀ x, w ≤ A x x) (q : 0 < total A) :
    ∃ t : Finset B, (∀ i ∈ t, ∑ j ∈ t.erase i, A i j ≤ w) ∧
      w*Fintype.card B ^ 2 ≤ 8 * (∑ x, ∑ y, A x y) * t.card := by
  obtain ⟨t,g,h,z⟩ := opt A w d
  refine ⟨t,h,?_⟩
  let V := Fintype.card B
  have b : (small A).card * w ≤ ∑ j ∈ t, rate A j := by
    calc
      _ = ∑ _x ∈ small A, w := by rw [sum_const];rfl
      _ ≤ ∑ x ∈ small A, ∑ j ∈ t, bill A x j := sum_le_sum z
      _ = ∑ j ∈ t, ∑ x ∈ small A, bill A j x := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => Nat.add_comm _ _
      _ ≤ _ := sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have f : (small A).card * w * V ≤ t.card * (2*total A) := by
    apply (Nat.mul_le_mul_right V b).trans
    rw [sum_mul]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=t) (fun i hi => (mem_filter.mp (g hi)).2)
  calc
    _ = V * w * V := by unfold V; ring
    _ ≤ 2*(small A).card * w * V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (many A q))
    _ = 2*((small A).card*w*V) := by ring
    _ ≤ 2*(t.card*(2*total A)) := Nat.mul_le_mul_left _ f
    _ = _ := by rw [doubled];ring

end
end Triad.Interlace.Mosaic.Toll
