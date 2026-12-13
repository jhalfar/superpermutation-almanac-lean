import Sharp.Tail

open Finset
namespace TwoErasures

namespace Census
open Deletion

variable {M N H B E R k h w t : ℕ}


theorem survivors (m : Margin M (t+1+1+1) R h w) :
    ∃ U : Finset (Sample (t+1+1)), (∀ f ∈ U, Useful M R w f) ∧
      (M-2*R)^(t+1+1) ≤ 2*U.card := by
  let S := box M R
  let N := M-2*R
  let H := R-10
  let u := cube (t+1+1) S
  let a := few (t+1+1) S (interval R H)
  let b := few (t+1+1) S (interval (M-R-H) H)
  let g := miss (t+1) (M-R) H S
  let z := danger t w S
  let bad := (a ∪ b) ∪ (g ∪ z)
  refine ⟨u \ bad,?_,?_⟩
  · intro f member
    obtain ⟨x,y⟩ := mem_sdiff.mp member
    simp only [bad,mem_union,not_or] at y
    have c := not_few (I:=interval R H) x y.1.1
    have l := not_few (I:=interval (M-R-H) H) x y.1.2
    refine ⟨mem_cube.mp x,no_danger x y.2.2,?_⟩
    intro r lo hi
    exact dense m.mark (by have := m.narrow; omega) rfl rfl x y.2.1 c l lo hi
  have := m.narrow
  have ha : 16*a.card ≤ N^(t+1+1) :=
    edges_few m rfl rfl (Ico_subset_Ico (le_refl _) (by omega))
  have hb : 16*b.card ≤ N^(t+1+1) :=
    edges_few m rfl rfl (Ico_subset_Ico (by omega) (by omega))
  have hg : 8*g.card ≤ N^(t+1+1) := interior_few m rfl rfl rfl
  have hz : 4*z.card ≤ N^(t+1+1) := rare_pairs m rfl rfl
  have badsize : 2*bad.card ≤ N^(t+1+1) := by
    have := card_union_le (a∪b) (g∪z)
    have := card_union_le a b
    have := card_union_le g z
    unfold bad
    omega
  have card : u.card=N^(t+1+1) := by rw [show u=cube _ S from rfl,card_cube,box_size]
  have diff := le_card_sdiff bad u
  change N^(t+1+1) ≤ _
  omega

theorem Margin.abundant (m : Margin M k R h w) (bound : M ≤ 2^w) :
    Abundant M k R (4*h^8) := by
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1+1+1 := ⟨k-3,by have := m.cuts; omega⟩
  obtain ⟨H,good,big⟩ := survivors m
  apply enough_shapes H good m.mark (by have := m.narrow; omega) bound
  exact m.many.trans ((Nat.mul_le_mul_left _ big).trans_eq (by ring))
#print axioms TwoErasures.Census.Margin.abundant
end Census
end TwoErasures
