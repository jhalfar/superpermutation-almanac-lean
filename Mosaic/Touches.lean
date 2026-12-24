import Mosaic.Graph

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a L : ℕ} {I : Type} (F : Faithful s a I)

def touched (u v : Layout I s) (x : Arc s a) :=
  ∃ y, ∃ j : I × Fin s, ∀ k, k≠j → image F u x k = image F v y k

abbrev Trio (F : Faithful s a I) :=
  (u : Layout I s) × (v : Layout I s) × {x // touched F u v x}

def receipt (p : Trio F) : Note I s a :=
  let j := p.2.2.2.choose_spec.choose
  ((p.2.2.1,p.2.2.2.choose,fun i => encode (p.1 i) (p.2.1 i)),
    j,(p.1 j.1).2 j.2,(p.2.1 j.1).2 j.2)

theorem receipt_slots (p : Trio F) (i : I) :
    ((unpack F (receipt F p) i).1.1,(unpack F (receipt F p) i).2.1) =
      ((p.1 i).1,(p.2.1 i).1) := by
  have v := decode_slots (F.word (receipt F p).1.1 i) (F.word (receipt F p).1.2.1 i)
    (p.1 i) (p.2.1 i)
  exact Prod.ext v.1 v.2

theorem receipt_colors (p : Trio F) (i : I) (j : Fin s) :
    colors F (receipt F p) i j=((p.1 i).2 j,(p.2.1 i).2 j) := by
  unfold colors
  split
  · rename_i h
    change ((p.1 (receipt F p).2.1.1).2 (receipt F p).2.1.2,
      (p.2.1 (receipt F p).2.1.1).2 (receipt F p).2.1.2)=_
    rw [←h]
  rename_i h
  have a := decode_background (x:=F.word (receipt F p).1.1 i)
    (y:=F.word (receipt F p).1.2.1 i) (p.1 i) (p.2.1 i) j
    (p.2.2.2.choose_spec.choose_spec _ h)
  exact Prod.ext a.1 a.2

theorem receipt_inj : Function.Injective (receipt F) := by
  rintro ⟨u,⟨v,⟨x,p⟩⟩⟩ ⟨u',⟨v',⟨x',q⟩⟩⟩ h
  have index (i : I) : (u i).1=(u' i).1 ∧ (v i).1=(v' i).1 := by
    have d := receipt_slots F ⟨u,⟨v,⟨x,p⟩⟩⟩ i
    rw [h] at d
    exact Prod.mk.inj (d.symm.trans (receipt_slots F ⟨u',⟨v',⟨x',q⟩⟩⟩ i))
  have bg (i : I) (j : Fin s) : (u i).2 j=(u' i).2 j ∧ (v i).2 j=(v' i).2 j := by
    have d := receipt_colors F ⟨u,⟨v,⟨x,p⟩⟩⟩ i j
    rw [h] at d
    exact Prod.mk.inj (d.symm.trans (receipt_colors F ⟨u',⟨v',⟨x',q⟩⟩⟩ i j))
  have hu : u=u' := funext (fun i => Prod.ext (index i).1 (funext fun j => (bg i j).1))
  have b : v=v' := funext (fun i => Prod.ext (index i).2 (funext fun j => (bg i j).2))
  have e : x=x' := congrArg (fun z : Note I s a => z.1.1) h
  subst u' v' x'
  rfl

variable [Fintype I]

def faces (u v : Layout I s) := univ.filter (touched F u v)

def hits := ∑ u, ∑ v, (faces F u v).card

theorem hits_count : hits F = Fintype.card (Trio F) := by
  rw [Fintype.card_sigma,hits]
  apply sum_congr rfl
  intro u _
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro v _
  rw [Fintype.card_subtype]
  rfl

theorem hits_bound (l : Fintype.card I=s) :
    hits F ≤ (Fintype.card (Arc s a))^2 * ((s*s+3*s)*3^s)^s * (s*s*(3*3)) := by
  rw [hits_count]
  have z := Fintype.card_le_of_injective _ (receipt_inj F)
  simp only [Note,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,l] at z
  exact z.trans_eq (by ring)

theorem normalized_hits (l : Fintype.card I=s) (g : 16 ∣ s) :
    hits F * 3^(s*s) ≤
      (Fintype.card (Arc s a))^2 * (32*(Fintype.card (Layout I s))^2) * (s*s*(3*3)) := by
  apply (Nat.mul_le_mul_right _ (hits_bound F l)).trans
  rw [Nat.mul_right_comm, Nat.mul_assoc ((Fintype.card (Arc s a))^2),volume l]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale g))

end
end Triad.Interlace.Mosaic
