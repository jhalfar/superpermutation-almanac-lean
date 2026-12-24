import Mosaic.One

/- Expose a single physical cell for each logical coordinate. -/
namespace Triad.Interlace.Mosaic
noncomputable section
open scoped Classical
open Finset
variable {s a : ℕ} {I B C : Type}

abbrev Slot (s : ℕ) := Fin s × (Fin s → Color)

def place (u : Slot s) (x : Color) (j : Fin s) :=
  if j = u.1 then x else u.2 j

abbrev Layout (I : Type) (s : ℕ) := I → Slot s

def scatter (u : Layout I s) (x : I → Color) (p : I × Fin s) :=
  place (u p.1) (x p.1) p.2

theorem collect (u : Layout I s) (x : I → Color) (i : I) :
    scatter u x (i,(u i).1) = x i := by
  simp only [scatter,place,ite_true]

theorem scatter_inj (u : Layout I s) : Function.Injective (scatter u) := by
  intro x y g
  funext i
  rw [← collect u x i, ← collect u y i, g]

theorem expose (u : Layout I s) {x y : I → Color} {c : Color} (p : Turn x c y) :
    Turn (scatter u x) c (scatter u y) := by
  obtain ⟨i,f,g,q⟩ := p
  refine ⟨(i,(u i).1),(collect _ _ _).trans f,(collect _ _ _).trans g,?_⟩
  rintro ⟨k,j⟩ n
  by_cases b : k=i
  · subst k
    have d : j ≠ (u i).1 := fun e => n (Prod.ext rfl e)
    simp [scatter,place,d]
  simp only [scatter,q k b]

theorem reflect_turn (u : Layout I s) {x y : I → Color} {c : Color}
    (p : Turn (scatter u x) c (scatter u y)) : Turn x c y := by
  obtain ⟨⟨i,j⟩,f,g,q⟩ := p
  have e : j = (u i).1 := by
    by_contra n
    simp [scatter,place,n] at f g
    have d : ∀ c : Color, c ≠ up c := by decide
    exact d c (f.symm.trans g)
  subst j
  rw [collect] at f g
  refine ⟨i,f,g,?_⟩
  intro k b
  rw [← collect u x k,← collect u y k]
  exact q _ (fun h => b (Prod.mk.inj h).1)

def image (F : Faithful s a I) (u : Layout I s) (x : Arc s a) :=
  scatter u (F.word x)

def clash (F : Faithful s a I) (u v : Layout I s) :=
  ∃ x y, image F u x = image F v y

theorem clash_symm (F : Faithful s a I) (u v : Layout I s) (h : clash F u v) : clash F v u := by
  obtain ⟨x,y,b⟩ := h
  exact ⟨y,x,b.symm⟩

end
end Triad.Interlace.Mosaic
