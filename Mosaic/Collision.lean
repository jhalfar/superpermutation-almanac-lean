import Mosaic.Selection
import Mosaic.Scatter
import Mathlib.Data.Fintype.Sigma

/- Count pairs of layouts by encoding one background instead of two. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

abbrev Code (s : ℕ) := ((Fin s × Fin s) ⊕ Fin s × Color) × (Fin s → Color)

def encode (u v : Slot s) : Code s :=
  if u.1 = v.1 then (.inr (u.1,v.2 u.1), u.2)
  else (.inl (u.1,v.1), fun k => if k=v.1 then v.2 k else u.2 k)

def decode (x y : Color) (z : Code s) : Slot s × Slot s :=
  match z.1 with
  | .inl (j,k) => ((j,fun i => if i=k then y else z.2 i),
                  (k,fun i => if i=j then x else z.2 i))
  | .inr (j,t) => ((j,z.2),(j, fun i => if i=j then t else z.2 i))

theorem recover {x y : Color} (u v : Slot s) (h : place u x = place v y) :
    decode x y (encode u v) = (u,v) := by
  obtain ⟨j,r⟩ := u
  obtain ⟨k,w⟩ := v
  by_cases a : j=k
  · subst k
    simp only [encode,ite_true,decode]
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    funext i
    have d := congrFun h i
    by_cases b : i=j
    · simp [b]
    simpa [place,b] using d
  simp [encode,a,decode, -Prod.mk.injEq]
  apply Prod.ext
  · refine Prod.ext rfl ?_
    funext i
    have d := congrFun h i
    by_cases b : i=k
    · subst i
      simpa [place,Ne.symm a] using d.symm
    simp [b]
  refine Prod.ext rfl ?_
  funext i
  have d := congrFun h i
  by_cases b : i=j
  · subst i
    simpa [place,a] using d
  by_cases g : i=k
  · simp [g,Ne.symm a]
  simpa [place,b,g] using d

variable (F : Faithful s a I)

abbrev Event (F : Faithful s a I) := (u : Layout I s) × {v // clash F u v}

def name (p : Event F) : Arc s a × Arc s a × (I → Code s) :=
  (p.2.2.choose, p.2.2.choose_spec.choose, fun i => encode (p.1 i) (p.2.1 i))

theorem recover_at (p : Event F) (i : I) :
    decode (F.word (name F p).1 i) (F.word (name F p).2.1 i) ((name F p).2.2 i) =
      (p.1 i, p.2.1 i) := by
  apply recover
  exact funext (fun j => congrFun p.2.2.choose_spec.choose_spec (i,j))

theorem name_inj : Function.Injective (name F) := by
  rintro ⟨u,⟨v,p⟩⟩ ⟨u',⟨v',q⟩⟩ h
  have g : ∀ i, (u i,v i)=(u' i,v' i) := by
    intro i
    have d := recover_at F ⟨u,⟨v,p⟩⟩ i
    rw [h] at d
    exact d.symm.trans (recover_at F ⟨u',⟨v',q⟩⟩ i)
  have a : u=u' := funext (fun i => (Prod.mk.inj (g i)).1)
  have b : v=v' := funext (fun i => (Prod.mk.inj (g i)).2)
  subst u' v'
  rfl

variable [Fintype I]

theorem edge_count : edges (clash F) = Fintype.card (Event F) := by
  rw [Fintype.card_sigma,edges]
  apply sum_congr rfl
  intro u _
  rw [Fintype.card_subtype]
  rfl

theorem code_size : Fintype.card (Code s) = (s*s+3*s)*3^s := by
  simp only [Code,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin]
  ring

theorem volume (l : Fintype.card I=s) :
    Fintype.card (Layout I s) = (s*3^s)^s := by
  simp only [Layout,Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,l]

theorem edge_bound (l : Fintype.card I=s) :
    edges (clash F) ≤ (Fintype.card (Arc s a))^2 * ((s*s+3*s)*3^s)^s := by
  rw [edge_count]
  have z := Fintype.card_le_of_injective _ (name_inj F)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,code_size,l,← mul_assoc,← pow_two] at z
  exact z

end
end Triad.Interlace.Mosaic
