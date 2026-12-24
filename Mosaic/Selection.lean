import Interlace.Density
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Pack a finite symmetric relation by retaining low degree vertices. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a h : ℕ} {I B C : Type}

variable [Fintype B] (A : B → B → Prop)

def near (x : B) : Finset B := univ.filter (A x)
def edges := ∑ x : B, (near A x).card
def light : Finset B := univ.filter (fun x => (near A x).card * Fintype.card B ≤ 2*edges A)
def independent (t : Finset B) := ∀ i ∈ t, ∀ j ∈ t, A i j → i = j

theorem many (e : 0 < edges A) : Fintype.card B ≤ 2 * (light A).card := by
  let V := Fintype.card B
  have b : (light A)ᶜ.card * (2*edges A) ≤ edges A * V := by
    calc
      _ = ∑ _x ∈ (light A)ᶜ, 2 * edges A := by rw [sum_const]; rfl
      _ ≤ ∑ x ∈ (light A)ᶜ, (near A x).card * V := by
        apply sum_le_sum
        intro x h
        have v := mem_compl.mp h
        simp only [light,mem_filter,mem_univ,true_and,not_le] at v
        exact v.le
      _ ≤ ∑ x : B, (near A x).card * V :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = edges A * V := by rw [edges,sum_mul]
  have z : 2 * (light A)ᶜ.card ≤ V := by
    apply Nat.le_of_mul_le_mul_left _ e
    rw [show edges A * (2 * (light A)ᶜ.card) = (light A)ᶜ.card * (2*edges A) by ring]
    exact b
  rw [card_compl] at z
  dsimp only [V] at z
  omega

theorem net (r : ∀ i, A i i) (w : ∀ i j, A i j → A j i) :
    ∃ t : Finset B, t ⊆ light A ∧ independent A t ∧
      light A ⊆ t.biUnion (near A) := by
  let choices := (light A).powerset.filter (independent A)
  have f : choices.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [independent]
  obtain ⟨t,ct,m⟩ := exists_max_image choices card f
  obtain ⟨u,v⟩ := mem_filter.mp ct
  have g := mem_powerset.mp u
  refine ⟨t,g,v,?_⟩
  intro i hi
  by_contra h
  have p : ∀ j ∈ t, ¬ A j i := by
    intro j hj a
    exact h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
  have n : i ∉ t := fun y => p i y (r i)
  have l : independent A (insert i t) := by
    intro j hj k hk a
    rcases mem_insert.mp hj with b | b
    · subst j
      rcases mem_insert.mp hk with b | b
      · exact b.symm
      exact False.elim (p k b (w i k a))
    rcases mem_insert.mp hk with d | d
    · subst k
      exact False.elim (p j b a)
    exact v _ b _ d a
  have ht := m (insert i t) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi g),l⟩)
  rw [card_insert_of_notMem n] at ht
  omega

theorem select (e : 0 < edges A) (r : ∀ i, A i i) (w : ∀ i j, A i j → A j i) :
    ∃ t : Finset B, independent A t ∧ Fintype.card B ^ 2 ≤ 4 * edges A * t.card := by
  obtain ⟨t,g,v,z⟩ := net A r w
  refine ⟨t,v,?_⟩
  let V := Fintype.card B
  have b : (light A).card * V ≤ t.card * (2*edges A) := by
    calc
      _ ≤ (∑ x ∈ t, (near A x).card) * V :=
        Nat.mul_le_mul_right _ ((card_le_card z).trans (card_biUnion_le))
      _ = ∑ x ∈ t, (near A x).card * V := by rw [sum_mul]
      _ ≤ ∑ _x ∈ t, 2 * edges A :=
        sum_le_sum (fun x hx => (mem_filter.mp (g hx)).2)
      _ = t.card * (2*edges A) := by rw [sum_const]; rfl
  calc
    _ = V * V := pow_two _
    _ ≤ 2 * (light A).card * V := Nat.mul_le_mul_right _ (many A e)
    _ = 2 * ((light A).card * V) := mul_assoc _ _ _
    _ ≤ 2 * (t.card * (2 * edges A)) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

end
end Triad.Interlace.Mosaic
