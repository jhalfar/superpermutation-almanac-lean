import Interlace.Arc
import Mathlib.Algebra.Group.Prod

/-! A packing encodes disjoint copies of a circle inside a ternary
cube. Equal labels suffice to recognize all physical steps between
encoded configurations. The initial circle has four positions. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a L : ℕ} {I B C : Type} {c : Color}

def Turn (x : I → Color) (c : Color) (y : I → Color) :=
  ∃ i, x i=c ∧ y i=up c ∧ ∀ j, j≠i → x j=y j

structure Pack (s a : ℕ) (I B C : Type) where
  put : B × Arc s a ↪ (I → Color)
  ink : B → C
  write : ∀ {i x c y}, Arc.forward x c y → Turn (put (i,x)) c (put (i,y))
  read : ∀ {i j x c y}, ink i=ink j → Turn (put (i,x)) c (put (j,y)) → i=j ∧ x.forward c y

namespace Seed
abbrev Code := Fin 4 × Color

def mark (d : Code) (i : Color) : ℤ :=
  if i=0 then d.1.val else if i=1 then d.1.val+1+bit 1 d.2
    else d.1.val+2+bit 1 d.2+bit 2 d.2

def index (x : Arc 4 1) : Code :=
  (⟨(x.p 0).toNat,by have u := x.hi;omega⟩,
    if x.p 1 - x.p 0=2 then 1 else if x.p 2 - x.p 1=2 then 2 else 0)

theorem index_mark (x : Arc 4 1) (i : Color) : mark (index x) i=x.p i := by
  have g := x.gaps
  have h := x.lo
  by_cases h1 : x.p 1 - x.p 0=2 <;> by_cases h2 : x.p 2 - x.p 1=2 <;> fin_cases i <;>
    simp [mark,index,h1,h2,bit,Int.max_eq_left h] <;> omega

theorem index_inj : Function.Injective index := by
  intro x y he
  ext i
  rw [←index_mark x,he,index_mark]

def word (d : Code) (i : Fin 4) : Color :=
  let v : ℤ := (i-d.1).val
  if v < 1+bit 1 d.2 then 1 else if v < 2+bit 1 d.2+bit 2 d.2 then 2 else 0

set_option maxHeartbeats 1500000 in
theorem literal_inj : ∀ i j : Fin 4, ∀ b d : Color,
    (∀ p : Fin 4, word (i,b) p=word (j,d) p) → i=j ∧ b=d := by
  decide

theorem word_inj : Function.Injective word := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  have v := literal_inj i j b d (congrFun h)
  exact Prod.ext v.1 v.2

def drift (q : Code) (c : Color) (r : Code) :=
  mark r 0 - mark q 0 + bit 0 c

def localStep (q : Code) (c : Color) (r : Code) :=
  (4:ℤ) ∣ drift q c r ∧ ∀ i, mark r i=mark q i-bit i c+drift q c r

instance (q : Code) (c : Color) (r : Code) : Decidable (localStep q c r) := by
  unfold localStep
  infer_instance

instance (q r : Tape 4) (c : Color) : Decidable (Turn q c r) := by
  unfold Turn
  infer_instance

set_option maxHeartbeats 3200000 in
theorem literal : ∀ i j : Fin 4, ∀ b d c : Color,
    localStep (i,b) c (j,d) ↔ Turn (word (i,b)) c (word (j,d)) := by
  decide

theorem correspondence (x y : Arc 4 1) (c : Color) :
    x.forward c y ↔ Turn (word (index x)) c (word (index y)) := by
  rw [←literal (index x).1 (index y).1 (index x).2 (index y).2 c]
  change x.forward c y ↔ localStep (index x) c (index y)
  simp only [localStep,drift,index_mark]
  constructor
  · rintro ⟨k,d,b⟩
    have e := b 0
    rw [show y.p 0 - x.p 0 + bit 0 c=k by omega]
    exact ⟨d,b⟩
  rintro ⟨d,b⟩
  exact ⟨_,d,b⟩

def base : Pack 4 1 (Fin 4) Unit (Fin 1) where
  put := ⟨fun z => word (index z.2),fun _ _ h => Prod.ext (Subsingleton.elim _ _) (index_inj (word_inj h))⟩
  ink := fun _ => 0
  write := fun h => (correspondence _ _ _).mp h
  read := fun _ h => ⟨Subsingleton.elim _ _,(correspondence _ _ _).mpr h⟩

end Seed
end
end Triad.Interlace
