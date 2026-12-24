import Mosaic.Layout

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset

structure Chart (I : Type) (m : ℕ) where
  hit : (I → Color) → Prop
  acts : (I → Color) → Color → Prop
  watch : (I → Color) → Finset I
  width : ∀ w, (watch w).card ≤ m
  ready : ∀ {w c}, acts w c → hit w
  forward : ∀ {w c}, acts w c → ∃ v, hit v ∧ Turn w c v
  back : ∀ {w c}, acts w c → ∃ v, hit v ∧ Turn v (down c) w
  fixed : ∀ {w v c}, hit w → hit v → Turn w c v → watch w=watch v
  paid : ∀ {w v c i}, hit w → hit v → Turn w c v → w i≠v i → i ∈ watch w
  stable : ∀ {w v c}, hit w → hit v → Turn w c v → (acts w c ↔ acts v (up c))
  unique : ∀ {w v z c}, hit w → hit v → hit z → Turn w c v → Turn w c z → v=z
  once : ∀ {w v z c}, hit w → hit v → hit z → Turn v c w → Turn z c w → v=z

namespace Layout
variable {s : ℕ} {I B C : Type} [Fintype I] {P : Pack s 1 I B C} (R : Layout P)
variable {w v z : Film I} {i j : B} {c : Color}

def hit (w : Film I) := ∃ i, R.here i w
def acts (w : Film I) (c : Color) := ∃ i, R.active i w c

theorem on_copy (h : R.here i w) : R.acts w c ↔ R.active i w c := by
  constructor
  · rintro ⟨j,a⟩
    exact R.locate_eq (R.enabled a) h ▸ a
  exact fun a => ⟨_,a⟩

def cover (use : B → Finset I) (i : B) : Finset (I ⊕ Pad) :=
  ((use i).image .inl) ∪ (univ.image .inr)

omit [Fintype I] in
theorem cover_size {use : B → Finset I} (p : ∀ i, (use i).card≤s) (i : B) :
    (cover use i).card ≤ s+9 := by
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (p _)) (card_image_le.trans ?_))
  rw [card_univ]
  decide

def watch (use : B → Finset I) (w : Film I) : Finset (I ⊕ Pad) :=
  if h : R.hit w then cover use h.choose else ∅

theorem seen (use : B → Finset I) (h : R.here i w) : R.watch use w=cover use i := by
  have a : R.hit w := ⟨_,h⟩
  rw [watch,dite_eq_left a,R.locate_eq a.choose_spec h]

theorem different {use : B → Finset I}
    (p : ∀ i x y k, P.put (i,x) k ≠ P.put (i,y) k → k ∈ use i)
    (h : R.here i w) (g : R.here i v) (k : I ⊕ Pad) (d : w k≠v k) :
    k ∈ R.watch use w := by
  rw [R.seen use h]
  obtain ⟨x,f,rfl,_⟩ := R.locate h
  obtain ⟨y,l,rfl,_⟩ := R.locate g
  rcases k with k|k
  · exact mem_union_left _ (mem_image.mpr ⟨k,p i x y k d,rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)

def chart (short : P.Short s) : Chart (I ⊕ Pad) (s+9) := by
  let use := short.choose
  obtain ⟨p,q⟩ := short.choose_spec
  refine ⟨R.hit,R.acts,R.watch use,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w
    unfold watch
    split
    · exact cover_size p _
    simp
  · rintro w c ⟨i,h⟩
    exact ⟨_,R.enabled h⟩
  · rintro w c ⟨i,h⟩
    obtain ⟨v,f,t⟩ := R.forward h
    exact ⟨_,⟨_,f⟩,t⟩
  · rintro w c ⟨i,h⟩
    obtain ⟨v,f,t⟩ := R.back h
    exact ⟨_,⟨_,f⟩,t⟩
  · rintro w v c ⟨i,h⟩ ⟨j,g⟩ t
    rw [R.seen use h,R.seen use g,R.internal h g t]
  · rintro w v c k ⟨i,h⟩ ⟨j,g⟩ t d
    obtain rfl := R.internal h g t
    exact R.different q h g k d
  · rintro w v c ⟨i,h⟩ ⟨j,g⟩ t
    obtain rfl := R.internal h g t
    rw [R.on_copy h,R.on_copy g]
    exact R.stable h g t
  · rintro w v z c ⟨i,h⟩ ⟨j,g⟩ ⟨k,f⟩ t u
    obtain rfl := R.internal h g t
    obtain rfl := R.internal h f u
    exact R.unique h g f t u
  rintro w v z c ⟨i,h⟩ ⟨j,g⟩ ⟨k,f⟩ t u
  obtain rfl := R.internal g h t
  obtain rfl := R.internal f h u
  exact R.once h g f t u

end Layout
end
end Triad.Interlace.Bypass
