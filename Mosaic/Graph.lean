import Mosaic.Factor
import Mosaic.Color

/- The chosen copies have pairwise Hamming distance at least two. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
variable {s a r m t : ℕ} {I B C D : Type}

-- Within a fixed copy every arc agrees outside a short set of sites.
def Pack.Short (P : Pack s a I B C) (m : ℕ) :=
  ∃ use : B → Finset I, (∀ b, (use b).card≤m) ∧
    ∀ b x y i, P.put (b,x) i ≠ P.put (b,y) i → i ∈ use b

theorem Pack.short_series {P : Pack s a I B C} [Fintype I] [AddCommGroup C]
    (w : P.Short m) (r : ℕ) [NeZero r] : (P.series r).Short m := by
  obtain ⟨use,card,cover⟩ := w
  refine ⟨fun f => (use f.val.1.2).image (fun i => (f.val.1.1,i)),fun f =>
    card_image_le.trans (card _),?_⟩
  rintro f x y ⟨j,i⟩ ne
  change writeAt (f,x) (j,i)≠writeAt (f,y) (j,i) at ne
  by_cases e : j=f.val.1.1
  · subst j
    simp only [writeAt,ite_true] at ne
    exact mem_image.mpr ⟨i,cover _ _ _ _ ne,rfl⟩
  simp [writeAt,e] at ne

end
end Triad.Interlace

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

variable (p : B × Arc s a ↪ (I → Color))

def adjacent (u v : B) :=
  ∃ x y i, ∀ j, j ≠ i → p (u,x) j = p (v,y) j

theorem swap (u v : B) (h : adjacent p u v) : adjacent p v u := by
  obtain ⟨x,y,i,b⟩ := h
  exact ⟨y,x,i,fun j g => (b j g).symm⟩

abbrev Nb (u : B) := {v // adjacent p u v}
variable (u : B)

def key (v : Nb p u) : Arc s a × I × Color :=
  let x := v.2.choose
  let y := v.2.choose_spec.choose
  let i := v.2.choose_spec.choose_spec.choose
  (x,i,p (v.1,y) i)

def dest (z : Arc s a × I × Color) (i : I) :=
  if i=z.2.1 then z.2.2 else p (u,z.1) i

theorem target (v : Nb p u) :
    dest p u (key p u v) = p (v.1,v.2.choose_spec.choose) := by
  funext i
  by_cases b : i = v.2.choose_spec.choose_spec.choose
  · simp [dest,key,b]
  simpa [dest,key,b] using v.2.choose_spec.choose_spec.choose_spec i b

theorem key_inj : Function.Injective (key p u) := by
  intro v w h
  have g := target p u v
  rw [h, target] at g
  exact Subtype.ext (Prod.mk.inj (p.injective g)).1.symm

variable [Fintype I] [Fintype B] [Fintype C]

theorem valence :
    (near (adjacent p) u).card ≤ Fintype.card (Arc s a) * (Fintype.card I * 3) := by
  have z := Fintype.card_le_of_injective _ (key_inj p u)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype] at z
  exact z

theorem labelled (n : 0 < Fintype.card C)
    (bound : Fintype.card (Arc s a)*(Fintype.card I*3)<Fintype.card C) :
    ∃ f : B → C, ∀ {i j : B}, adjacent p i j → f i=f j → i=j := by
  obtain ⟨f,w⟩ := color _ (swap p) n (fun u => (valence p u).trans_lt bound) univ
  exact ⟨f,fun {i j} => w i (mem_univ _) j (mem_univ _)⟩

variable (F : Faithful s a I) {t : Finset (Layout I s)}

def embedding (h : independent (clash F) t) :
    t × Arc s a ↪ (I × Fin s → Color) where
  toFun := fun z => image F z.1.val z.2
  inj' := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    have d : u=v := Subtype.ext (h _ u.2 _ v.2 ⟨x,y,e⟩)
    subst v
    exact Prod.ext rfl (F.word.injective (scatter_inj u.1 e))

end
end Triad.Interlace.Mosaic

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

theorem decode_slots (x y : Color) (u v : Slot s) :
    (decode x y (encode u v)).1.1=u.1 ∧ (decode x y (encode u v)).2.1=v.1 := by
  by_cases a : u.1=v.1
  · simp [encode,a,decode]
  simp [encode,a,decode]

theorem decode_background {x y : Color} (u v : Slot s) (i : Fin s)
    (h : place u x i = place v y i) :
    (decode x y (encode u v)).1.2 i = u.2 i ∧
    (decode x y (encode u v)).2.2 i = v.2 i := by
  by_cases a : u.1=v.1
  · by_cases c : i=v.1
    · simp [encode,a,decode,c]
    simp [place,a,c] at h
    simp [encode,a,decode,c,h]
  by_cases b : i=u.1
  · simp [place,b,a] at h
    simp [encode,a,decode,b,h]
  by_cases c : i=v.1
  · simp [place,c,Ne.symm a] at h
    simp [encode,a,decode,c,Ne.symm a,h]
  simp [place,b,c] at h
  simp [encode,a,decode,b,c,h]

variable (F : Faithful s a I)

def contact (u v : Layout I s) :=
  ∃ x y, ∃ j : I × Fin s, ∀ k, k≠j → image F u x k = image F v y k

theorem contact_symm (u v : Layout I s) (h : contact F u v) : contact F v u := by
  obtain ⟨x,y,j,e⟩ := h
  exact ⟨y,x,j,fun k q => (e k q).symm⟩

abbrev Pairing (F : Faithful s a I) := (u : Layout I s) × {v // contact F u v}
abbrev Note (I : Type) (s a : ℕ) :=
  (Arc s a × Arc s a × (I → Code s)) × (I × Fin s) × Color × Color

def ticket (p : Pairing F) : Note I s a :=
  let j := p.2.2.choose_spec.choose_spec.choose
  ((p.2.2.choose,p.2.2.choose_spec.choose,fun i => encode (p.1 i) (p.2.1 i)),
    j,(p.1 j.1).2 j.2,(p.2.1 j.1).2 j.2)

def unpack (n : Note I s a) (i : I) := decode (F.word n.1.1 i) (F.word n.1.2.1 i) (n.1.2.2 i)

theorem ticket_slots (p : Pairing F) (i : I) :
    ((unpack F (ticket F p) i).1.1,(unpack F (ticket F p) i).2.1) =
      ((p.1 i).1,(p.2.1 i).1) := by
  have v := decode_slots (F.word (ticket F p).1.1 i) (F.word (ticket F p).1.2.1 i)
    (p.1 i) (p.2.1 i)
  exact Prod.ext v.1 v.2

def colors (n : Note I s a) (i : I) (j : Fin s) :=
  if (i,j)=n.2.1 then n.2.2 else
    ((unpack F n i).1.2 j,(unpack F n i).2.2 j)

theorem ticket_colors (p : Pairing F) (i : I) (j : Fin s) :
    colors F (ticket F p) i j=((p.1 i).2 j,(p.2.1 i).2 j) := by
  unfold colors
  split
  · rename_i h
    change ((p.1 (ticket F p).2.1.1).2 (ticket F p).2.1.2,
      (p.2.1 (ticket F p).2.1.1).2 (ticket F p).2.1.2)=_
    rw [←h]
  rename_i h
  have a := decode_background (x:=F.word (ticket F p).1.1 i)
    (y:=F.word (ticket F p).1.2.1 i) (p.1 i) (p.2.1 i) j
    (p.2.2.choose_spec.choose_spec.choose_spec _ h)
  exact Prod.ext a.1 a.2

theorem ticket_inj : Function.Injective (ticket F) := by
  rintro ⟨u,⟨v,p⟩⟩ ⟨u',⟨v',q⟩⟩ h
  have index (i : I) : (u i).1=(u' i).1 ∧ (v i).1=(v' i).1 := by
    have d := ticket_slots F ⟨u,⟨v,p⟩⟩ i
    rw [h] at d
    exact Prod.mk.inj (d.symm.trans (ticket_slots F ⟨u',⟨v',q⟩⟩ i))
  have bg (i : I) (j : Fin s) : (u i).2 j=(u' i).2 j ∧ (v i).2 j=(v' i).2 j := by
    have d := ticket_colors F ⟨u,⟨v,p⟩⟩ i j
    rw [h] at d
    exact Prod.mk.inj (d.symm.trans (ticket_colors F ⟨u',⟨v',q⟩⟩ i j))
  have a : u=u' := funext (fun i => Prod.ext (index i).1 (funext fun j => (bg i j).1))
  have b : v=v' := funext (fun i => Prod.ext (index i).2 (funext fun j => (bg i j).2))
  subst u' v'
  rfl

variable [Fintype I]

theorem contact_count : edges (contact F) = Fintype.card (Pairing F) := by
  rw [Fintype.card_sigma,edges]
  apply sum_congr rfl
  intro u _
  rw [Fintype.card_subtype]
  rfl

theorem contact_bound (l : Fintype.card I=s) :
    edges (contact F) ≤ (Fintype.card (Arc s a))^2 * ((s*s+3*s)*3^s)^s * (s*s*(3*3)) := by
  rw [contact_count]
  have z := Fintype.card_le_of_injective _ (ticket_inj F)
  simp only [Note,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,l] at z
  exact z.trans_eq (by ring)

theorem normalized_contact (l : Fintype.card I=s) (g : 16 ∣ s) :
    edges (contact F) * 3^(s*s) ≤
      (Fintype.card (Arc s a))^2 * (32*(Fintype.card (Layout I s))^2) * (s*s*(3*3)) := by
  apply (Nat.mul_le_mul_right _ (contact_bound F l)).trans
  rw [Nat.mul_right_comm, Nat.mul_assoc ((Fintype.card (Arc s a))^2),volume l]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale g))

theorem contact_cells (l : Fintype.card I=s) (g : 16 ∣ s) (q : 0 < s)
    (h : 0 < Fintype.card (Arc s a)) :
    ∃ t : Finset (Layout I s), independent (contact F) t ∧
      3^(s*s) ≤ 128*(s*s*(3*3))*(Fintype.card (Arc s a))^2*t.card := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (l.symm ▸ q : 0 < Fintype.card I)
  have self (u) : contact F u u := ⟨x,x,(i,⟨0,q⟩),fun _ _ => rfl⟩
  have pos : 0 < edges (contact F) := by
    rw [contact_count]
    let u : Layout I s := fun _ => (⟨0,q⟩,fun _ => 0)
    exact Fintype.card_pos_iff.mpr ⟨u,⟨u,self u⟩⟩
  obtain ⟨t,a1,a2⟩ := select (contact F) pos self (contact_symm F)
  refine ⟨t,a1,?_⟩
  let V := Fintype.card (Layout I s)
  have z : 0 < V^2 := by
    unfold V
    rw [volume l]
    positivity
  apply Nat.le_of_mul_le_mul_left _ z
  calc
    _ ≤ 4 * edges (contact F) * t.card * 3^(s*s) := Nat.mul_le_mul_right _ a2
    _ = 4 * t.card * (edges (contact F)*3^(s*s)) := by ring
    _ ≤ 4 * t.card * ((Fintype.card (Arc s a))^2 * (32*V^2) * (s*s*(3*3))) :=
      Nat.mul_le_mul_left _ (normalized_contact F l g)
    _ = _ := by ring


theorem contact_pack [Nonempty C] (l : 0 < Fintype.card I) (q : 0 < s)
    {t : Finset (Layout I s)} (h : independent (contact F) t) :
    ∃ P : Pack s a (I × Fin s) t C, P.Short (Fintype.card I) := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp l
  have v : independent (clash F) t := by
    rintro u a w b ⟨x,y,e⟩
    exact h u a w b ⟨x,y,(k,⟨0,q⟩),fun j _ => congrFun e j⟩
  refine ⟨⟨embedding F v,fun _ => Classical.arbitrary C,?_,?_⟩,?_⟩
  · intro i x c y p
    exact expose i.1 (F.step.mpr p)
  · intro i j x c y _ b
    have d : i=j := by
      obtain ⟨k,_,_,e⟩ := b
      exact Subtype.ext (h _ i.2 _ j.2 ⟨x,y,k,e⟩)
    subst j
    exact ⟨rfl,F.step.mp (reflect_turn i.1 b)⟩
  refine ⟨fun b => univ.image (fun i => (i,(b.val i).1)),fun b =>
    card_image_le.trans (card_univ.le),?_⟩
  rintro b x y ⟨i,j⟩ ne
  apply mem_image.mpr
  refine ⟨i,mem_univ i,Prod.ext rfl ?_⟩
  by_contra e
  change image F b.val x (i,j) ≠ image F b.val y (i,j) at ne
  exact ne (by simp [image,scatter,place,Ne.symm e])

end
end Triad.Interlace.Mosaic
