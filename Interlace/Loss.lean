import Interlace.Height

/-! Counting failed tapes and boundary points in the selected copy. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
variable {s a L : ℕ} {I B C : Type}

namespace Pack
variable (P : Pack s a I B C)

def ready (w : I → Color) (c : Color) :=
  ∃ (i : B) (x : Arc s a), P.put (i,x)=w ∧ x.live c

variable [Fintype I]

def loss (c : Color) := univ.filter fun w => ¬P.ready w c

theorem boundary (g : 3*a+L=s) (c : Color) :
    Fintype.card {x : Arc s a // ¬ x.live c} * L ≤ 4 * Fintype.card (Arc s a) := by
  have t : L+1 ≤ 2*(L/2+1) := by omega
  calc
    _ ≤ s*(L+1)*L := Nat.mul_le_mul_right _ (Arc.scarce g c)
    _ ≤ s*(2*(L/2+1))*(2*(L/2+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ t) (by omega)
    _ = 4*(s*(L/2+1)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Arc.enough g)

variable [Fintype B]

theorem losses (c : Color) :
    (P.loss c).card ≤ P.lost.card + Fintype.card B*Fintype.card {x : Arc s a // ¬ x.live c} := by
  let A := univ.filter fun x : Arc s a => ¬x.live c
  have sub : P.loss c ⊆ P.lost ∪ ((univ ×ˢ A).map P.put) := by
    intro w q
    apply mem_union.mpr
    by_cases h : P.hit w
    · obtain ⟨⟨b,x⟩,e⟩ := h
      right
      exact mem_map.mpr ⟨(b,x),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,fun v => (mem_filter.mp q).2 ⟨b,x,e,v⟩⟩⟩,e⟩
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  have f := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map,card_product,card_univ] at f
  simpa only [A,Fintype.card_subtype] using f

theorem total_loss (g : 3*a+L=s) (l : 2^106≤L) (p : P.dense 512) (c : Color) :
    (P.loss c).card*3^68≤25*3^(Fintype.card I) := by
  let T := 3^(Fintype.card I)
  have f : P.lost.card * 2^106 ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 106≤512))).trans p
  have h : Fintype.card B*Fintype.card (Arc s a)≤T := (Nat.le_add_left _ _).trans P.total.le
  have bound : Fintype.card {x : Arc s a // ¬ x.live c} * 2^106 ≤ 4 * Fintype.card (Arc s a) :=
    (Nat.mul_le_mul_left _ l).trans (boundary g c)
  have u : (P.loss c).card * 2^106 ≤ 5*T := by
    calc
      _ ≤ (P.lost.card + Fintype.card B*Fintype.card {x : Arc s a // ¬ x.live c})*2^106 :=
        Nat.mul_le_mul_right _ (P.losses c)
      _ ≤ T + Fintype.card B*(4*Fintype.card (Arc s a)) := by
        rw [add_mul,mul_assoc]
        exact Nat.add_le_add f (Nat.mul_le_mul_left _ bound)
      _ = T + 4*(Fintype.card B*Fintype.card (Arc s a)) := by ring
      _ ≤ T + 4*T := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) T
      _ = _ := by ring
  have r : 5 * 3^68 ≤ 25 * 2^106 := by decide
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2^106)
  calc
    _ = (P.loss c).card * 2^106 * 3^68 := by ring
    _ ≤ 5*T * 3^68 := Nat.mul_le_mul_right _ u
    _ = T*(5*3^68) := by ring
    _ ≤ T*(25*2^106) := Nat.mul_le_mul_left _ r
    _ = _ := by unfold T;ring

end Pack
end
end Triad.Interlace
