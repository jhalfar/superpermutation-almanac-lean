import Mosaic.Mean

namespace Triad.Interlace.Mosaic.Lottery
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I J : Type} [Fintype I] [Fintype J] (F : Faithful s 1 I)
  (p : J → Layout I s)

def safe : Finset J :=
  univ.filter (fun i => ∀ j, j ≠ i → ¬clash F (p i) (p j))

def paint (i : J) : Finset (Arc s 1) :=
  univ.filter (fun x => ∃ j, j ≠ i ∧ touched F (p i) (p j) x)

def stain (i : J) : Finset (Arc s 1) :=
  (paint F p i).filter (fun x => ∃ z ∈ within x, z ∈ paint F p i)

def damage (i : J) :=
  if i ∈ safe F p then
    37 * s * (paint F p i).card + 3 * s^2 * (stain F p i).card
  else Fintype.card (Arc s 1)

theorem one {T : Type} {t : Finset T} {x : T} (a : x ∈ t) (f : T → ℕ) (g : 1 ≤ f x) :
    1 ≤ ∑ j ∈ t, f j :=
  g.trans (single_le_sum (fun j _ => Nat.zero_le (f j)) a)

omit [Fintype I] in
theorem collisions (i : J) (e : i ∉ safe F p) :
    1 ≤ ∑ j ∈ univ.erase i, if clash F (p i) (p j) then 1 else 0 := by
  simp only [safe, mem_filter, mem_univ, true_and] at e
  push Not at e
  obtain ⟨j,h,g⟩ := e
  apply one (mem_erase.mpr ⟨h,mem_univ _⟩)
  simp only [ite_eq_left g, le_refl]

omit [Fintype I] in
theorem paint_bound (i : J) :
    (paint F p i).card ≤ ∑ j ∈ univ.erase i, (faces F (p i) (p j)).card := by
  apply le_trans _ (card_biUnion_le)
  apply card_le_card
  intro x hx
  obtain ⟨j,h,g⟩ := (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,g⟩⟩

omit [Fintype I] in
theorem stain_pair (i : J) (e : i ∈ safe F p) (x z : Arc s 1)
    (u : x ∈ paint F p i) (v : z ∈ paint F p i) :
    1 ≤ (∑ j ∈ univ.erase i, if pair2 F x z (p i,p j) then 1 else 0) +
      (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        if pair3 F x z (p i,p j,p k) then 1 else 0) := by
  obtain ⟨j,hj,tj⟩ := (mem_filter.mp u).2
  obtain ⟨k,hk,tk⟩ := (mem_filter.mp v).2
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hj,mem_univ _⟩
  by_cases q : k = j
  · subst k
    apply le_add_right
    apply one hj'
    have h : pair2 F x z (p i,p j) := ⟨(mem_filter.mp e).2 j hj,tj,tk⟩
    rw [ite_eq_left h]
  · apply le_add_left
    apply one hj'
    apply one (mem_erase.mpr ⟨q,mem_erase.mpr ⟨hk,mem_univ _⟩⟩)
    have h : pair3 F x z (p i,p j,p k) := ⟨tj,tk⟩
    rw [ite_eq_left h]

theorem reorder {U : Type} (t : Finset U) (f : U → Arc s 1 → Arc s 1 → ℕ) :
    (∑ j ∈ t, ∑ x, ∑ z ∈ within x, f j x z) =
    ∑ x, ∑ z ∈ within x, ∑ j ∈ t, f j x z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

omit [Fintype I] in
theorem stain_bound (i : J) (e : i ∈ safe F p) :
    (stain F p i).card ≤ (∑ j ∈ univ.erase i, twinFee F (p i,p j)) +
      (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, trioFee F (p i,p j,p k)) := by
  simp only [twinFee, trioFee, reorder]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ stain F p i, 1 := by simp
    _ ≤ _ := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (stain F p i)) (fun _ _ _ => Nat.zero_le _))
      apply sum_le_sum
      intro x c
      rw [← sum_add_distrib]
      obtain ⟨a,z,h,t⟩ := mem_filter.mp c
      apply one h
      exact stain_pair F p i e x z a t

theorem damage_bound (i : J) :
    damage F p i ≤ (∑ j ∈ univ.erase i, charge2 F (p i,p j)) +
      (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, charge3 F (p i,p j,p k)) := by
  simp only [charge2, charge3, sum_add_distrib, ← mul_sum]
  unfold damage
  by_cases e : i ∈ safe F p
  · rw [ite_eq_left e]
    have a := Nat.mul_le_mul_left (37*s) (paint_bound F p i)
    have b := Nat.mul_le_mul_left (3*s^2) (stain_bound F p i e)
    rw [mul_add] at b
    omega
  · rw [ite_eq_right e]
    have a := Nat.mul_le_mul_left (Fintype.card (Arc s 1)) (collisions F p i e)
    rw [mul_one] at a
    omega

theorem damages :
    (∑ i, damage F p i) ≤ toll2 (charge2 F) p + toll3 (charge3 F) p := by
  unfold toll2 toll3
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => damage_bound F p i)

def expense (i : J) := 37 * s * (paint F p i).card + 3 * s^2 * (stain F p i).card

omit [Fintype I] in
theorem balance :
    (∑ i, damage F p i) + (safe F p).card * Fintype.card (Arc s 1) =
    Fintype.card J * Fintype.card (Arc s 1) + ∑ i ∈ safe F p, expense F p i := by
  let A := Fintype.card (Arc s 1)
  have e : (∑ i, (damage F p i + (if i ∈ safe F p then A else 0))) =
      ∑ i, (A + (if i ∈ safe F p then expense F p i else 0)) := by
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ safe F p
    · simp [damage,h,expense,A,add_comm]
    · simp [damage,h,A]
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, card_univ] at e
  exact e

theorem budget (h : 2 * (toll2 (charge2 F) p + toll3 (charge3 F) p) ≤
      Fintype.card J * Fintype.card (Arc s 1)) :
    Fintype.card J * Fintype.card (Arc s 1) + 2 * (∑ i ∈ safe F p, expense F p i) ≤
    2 * ((safe F p).card * Fintype.card (Arc s 1)) := by
  have b := balance F p
  have d := damages F p
  omega

end
end Triad.Interlace.Mosaic.Lottery
