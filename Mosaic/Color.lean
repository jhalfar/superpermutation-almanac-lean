import Mosaic.Selection

/- Greedy coloring with a strict degree bound. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

variable [Fintype B] [Fintype C] (A : B → B → Prop)

def proper (A : B → B → Prop) (t : Finset B) (f : B → C) :=
  ∀ i ∈ t, ∀ j ∈ t, A i j → f i=f j → i=j

theorem color (w : ∀ i j, A i j → A j i)
    (n : 0 < Fintype.card C) (h : ∀ i, (near A i).card < Fintype.card C)
    (t : Finset B) : ∃ f : B → C, proper A t f := by
  induction t using Finset.induction_on
  · obtain ⟨x⟩ := Fintype.card_pos_iff.mp n
    exact ⟨fun _ => x, by simp [proper]⟩
  rename_i i t no ih
  obtain ⟨f,b⟩ := ih
  have g : ((near A i).image f).card < (univ : Finset C).card :=
    card_image_le.trans_lt (h i)
  obtain ⟨c,_,absent⟩ := exists_mem_notMem_of_card_lt_card g
  let k := fun j => if j=i then c else f j
  have r : ∀ j ∈ t, k j = f j := by
    intro j hj
    have d : j ≠ i := fun e => no (e ▸ hj)
    simp [k,d]
  have l : ∀ j ∈ t, A i j → k j ≠ k i := by
    intro j hj z e
    rw [r j hj] at e
    apply absent
    have y : k i=c := by simp [k]
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,z⟩,e.trans y⟩
  refine ⟨k,?_⟩
  intro u hu v hv e q
  rcases mem_insert.mp hu with a | a
  · subst u
    rcases mem_insert.mp hv with d | d
    · exact d.symm
    exact False.elim (l v d e q.symm)
  rcases mem_insert.mp hv with d | d
  · subst v
    exact False.elim (l u a (w u i e) q)
  rw [r _ a,r _ d] at q
  exact b u a v d e q

end
end Triad.Interlace.Mosaic
