import Mosaic.Near

namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I : Type} (F : Faithful s 1 I) (x z : Arc s 1)

abbrev Twin := {p // pair2 F x z p}

def item (p : Twin F x z) : Trio F := ⟨p.val.1,p.val.2,x,p.property.2.1⟩

theorem item_inj : Function.Injective (item F x z) := by
  rintro ⟨⟨u,v⟩,a⟩ ⟨⟨w,t⟩,b⟩ e
  have g : u=w := congrArg Sigma.fst e
  have f : v=t := congrArg (fun q : Trio F => q.2.1) e
  subst w t
  rfl

abbrev ShortNote (I : Type) (s : ℕ) :=
  Arc s 1 × (I → Code s) × (Color × Color) × (Fin s ⊕ Spot I s × Color)

def firstIndex (p : Code s) : Fin s := (pairSlot p.1).1
def secondIndex (p : Code s) : Fin s := (pairSlot p.1).2

theorem firstIndex_slot (a b : Slot s) : firstIndex (encode a b)=a.1 := by
  by_cases e : a.1=b.1 <;> simp [firstIndex,pairSlot,encode,e]

def restoreTie (p : Code s) (d : Color) : Code s := (.inr (firstIndex p,d),p.2)

def shorten (i : I) (p : ShortNote I s) : Note I s 1 × Fin s :=
  match p.2.2.2 with
  | .inl f => (((x,p.1,p.2.1),(i,firstIndex (p.2.1 i)),p.2.2.1),f)
  | .inr (j,v) =>
    (((x,p.1,Function.update p.2.1 i (restoreTie (p.2.1 i) v)),j,p.2.2.1),secondIndex (p.2.1 i))

theorem code_tie (a b : Slot s) (h : a.1=b.1) (f : Fin s) :
    ∃ (q : Code s) (d : Color), restoreTie q d=encode a b ∧ secondIndex q=f := by
  refine ⟨(.inl (a.1,f),a.2),b.2 a.1,?_,rfl⟩
  simp only [encode,ite_eq_left h]
  rfl

theorem tie_out (i : I) (a b : Layout I s) (h : (a i).1=(b i).1) (f : Fin s) :
    ∃ (q : I → Code s) (d : Color),
    Function.update q i (restoreTie (q i) d)=(fun l => encode (a l) (b l)) ∧ secondIndex (q i)=f := by
  obtain ⟨u,d,e,y⟩ := code_tie _ _ h f
  let q := Function.update (fun l => encode (a l) (b l)) i u
  have m : q i=u := Function.update_self _ _ _
  refine ⟨q,d,?_,by rw [m,y]⟩
  rw [m,e]
  funext k
  by_cases t : k=i
  · rw [t,Function.update_self]
  simp [q,t]

theorem note_out {t : Finset I}
    (l : ∀ i, F.word x i≠F.word z i → i∈t) (d : x≠z) (p : Twin F x z) (f : Fin s) :
    ∃ b : ↥t × ShortNote I s, shorten x b.1.val b.2=(receipt F (item F x z p),f) := by
  let a := p.val.1
  let b := p.val.2
  let y := p.property.2.1.choose
  let j := p.property.2.1.choose_spec.choose
  let h := ((a j.1).2 j.2,(b j.1).2 j.2)
  let code := fun i => encode (a i) (b i)
  have st : ∀ k, k≠j → image F a x k=image F b y k := p.property.2.1.choose_spec.choose_spec
  obtain ⟨i,o,r⟩ := special_case F d p.property.1 st p.property.2.2
  rcases r with r|r
  · refine ⟨(⟨i,l _ o⟩,y,code,h,.inl f),?_⟩
    change (((x,y,code),(i,firstIndex (code i)),h),f)=(((x,y,code),j,h),f)
    rw [show firstIndex (code i)=(a i).1 from firstIndex_slot _ _]
    exact congrArg (fun m => (((x,y,code),m,h),f)) r.symm
  obtain ⟨w,q,g,k⟩ := tie_out i a b r f
  refine ⟨(⟨i,l _ o⟩,y,w,h,.inr (j,q)),?_⟩
  change (((x,y,Function.update w i (restoreTie (w i) q)),j,h),secondIndex (w i))=(((x,y,code),j,h),f)
  rw [g,k]

variable [Fintype I]

theorem short_size (l : Fintype.card I=s) :
    Fintype.card (ShortNote I s)=Fintype.card (Arc s 1)*((s*s+3*s)*3^s)^s*(9*(s+s*s*3)) := by
  simp only [ShortNote,Spot,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,l,
    Color,Fintype.card_fin]
  ring

theorem twin_price (c : z∈within x) :
    Fintype.card (Twin F x z)*s ≤ 3*Fintype.card (ShortNote I s) := by
  obtain ⟨d,w⟩ := (mem_filter.mp c).2
  obtain ⟨t,a,b⟩ := locations F w
  let f (p : Twin F x z × Fin s) := (note_out F x z b d p.1 p.2).choose
  have g : Function.Injective f := by
    intro p q e
    have u := (note_out F x z b d p.1 p.2).choose_spec
    change shorten x (f p).1.val (f p).2=_ at u
    rw [e] at u
    have v := u.symm.trans (note_out F x z b d q.1 q.2).choose_spec
    exact Prod.ext (item_inj F x z (receipt_inj F (Prod.mk.inj v).1)) (Prod.mk.inj v).2
  have e := Fintype.card_le_of_injective f g
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at e
  exact e.trans (Nat.mul_le_mul_right _ a)
theorem bound2 (l : Fintype.card I=s) (g : 16 ∣ s) (c : z∈within x) :
    Fintype.card (Twin F x z) * 3^(s*s) ≤
      3456 * Fintype.card (Arc s 1) * s * Fintype.card (Layout I s)^2 := by
  have p := Bypass.length_min x
  have f := twin_price F x z c
  rw [short_size l] at f
  have r : 9*(s+s*s*3) ≤ 36*s*s := by
    have d : s≤s*s := Nat.le_mul_of_pos_right _ (by omega)
    rw [show 36*s*s=36*(s*s) by ring]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<s by omega)
  rw [Nat.mul_right_comm,volume l]
  apply (Nat.mul_le_mul_right _ f).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r))).trans
  have h := Nat.mul_le_mul_left (3*Fintype.card (Arc s 1)*(36*s*s)) (scale g)
  refine le_trans ?_ (h.trans_eq (by ring))
  exact le_of_eq (by ring)

end
end Triad.Interlace.Mosaic
