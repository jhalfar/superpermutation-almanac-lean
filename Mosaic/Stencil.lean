import Mosaic.Amplify

/- Orbits of the three moving boundaries that can be used without confusable contacts. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
open Finset
variable {s a L t m : ℕ} {I B C D : Type} {c : Color}

namespace Arc

def orbit (x : Arc s a) (c : Color) (i : Color) := gap s x.p i - bit i c

theorem orbit_next {x y : Arc s a} (e : x.forward c y) : x.orbit c = y.orbit (up c) := by
  obtain ⟨k,_,f⟩ := e
  funext i
  have shift : ∀ i c : Color, bit (down i) c = bit i (up c) := by decide
  unfold orbit gap
  rw [f,f,shift]
  omega

def anchor (x : Arc s a) : Fin s :=
  ⟨(x.p 0).toNat,by have := x.lo;have := x.hi;omega⟩

theorem fixed {x y : Arc s a} (b : x.anchor = y.anchor)
    (h : x.orbit c = y.orbit c) : x=y := by
  have t := congrArg Fin.val b
  have a1 := congrFun h 1
  have a2 := congrFun h 2
  change (x.p 0).toNat=(y.p 0).toNat at t
  simp only [orbit,gap_one,gap_two] at a1 a2
  have e := x.lo
  have f := y.lo
  ext j
  have h : j=0 ∨ j=1 ∨ j=2 := (by decide : ∀ i : Color, i=0 ∨ i=1 ∨ i=2) j
  rcases h with rfl|rfl|rfl <;> omega

def clean (D : Finset (Arc s a)) (x : Arc s a) (c : Color) :=
  ∀ y ∈ D, ∀ e, x.orbit c ≠ y.orbit e

theorem stays {x y : Arc s a} (D : Finset (Arc s a)) (p : x.forward c y) :
    clean D x c ↔ clean D y (up c) := by
  simp only [clean,orbit_next p]

theorem outside {D : Finset (Arc s a)} {x : Arc s a} (p : clean D x c) :
    x ∉ D := fun h => p x h c rfl

theorem discarded (D : Finset (Arc s a)) (c : Color) :
    Fintype.card {x : Arc s a // ¬ clean D x c} ≤ D.card * 3 * s := by
  let X := {x : Arc s a // ¬ clean D x c}
  have witness (x : X) : ∃ f : ↥D × Color, x.val.orbit c = f.1.val.orbit f.2 := by
    have h := x.property
    unfold clean at h
    push Not at h
    obtain ⟨y,e,d,k⟩ := h
    exact ⟨(⟨y,e⟩,d),k⟩
  let code (x : X) := ((witness x).choose,x.1.anchor)
  have f : Function.Injective code := by
    intro x y he
    obtain ⟨e,j⟩ := Prod.mk.inj he
    apply Subtype.ext
    apply fixed (c:=c) j
    rw [(witness x).choose_spec,(witness y).choose_spec,e]
  simpa only [X,Fintype.card_prod,Fintype.card_coe,Color,Fintype.card_fin] using
    Fintype.card_le_of_injective _ f

end Arc

structure Stencil (L : ℕ) (P : Pack s a I B C) where
  paint : B → Color × Color
  dirt : B → Finset (Arc s a)
  small : ∀ b, (dirt b).card * 3 * s * L ≤ Fintype.card (Arc s a)
  guarded : ∀ {i j : B} {x y : Arc s a} {c : Color}, x ∉ dirt i →
    paint i = paint j → Turn (P.put (i,x)) c (P.put (j,y)) → i=j

theorem boundary_two (g : 3*a+L=s) (c : Color) :
    Fintype.card {x : Arc s a // ¬ x.live c} * L ≤ 2 * Fintype.card (Arc s a) := by
  calc
    _ ≤ s*(L+1)*L := Nat.mul_le_mul_right _ (Arc.scarce g c)
    _ ≤ s*(L+1)*(L+2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc,←Arc.exact_card g,mul_comm]

namespace Stencil
variable {P : Pack s a I B C} (S : Stencil L P)

def complete (w : I → Color) (c : Color) :=
  ∃ (b : B) (x : Arc s a), P.put (b,x)=w ∧ x.live c ∧ Arc.clean (S.dirt b) x c

def lost [Fintype I] (c : Color) := univ.filter (fun w => ¬ S.complete w c)

def reject (b : B) (c : Color) :=
  univ.filter (fun x : Arc s a => ¬(x.live c ∧ Arc.clean (S.dirt b) x c))

theorem few (g : 3*a+L=s) (b : B) (c : Color) :
    (S.reject b c).card * L ≤ 3 * Fintype.card (Arc s a) := by
  let A := univ.filter (fun x : Arc s a => ¬ x.live c)
  let U := univ.filter (fun x : Arc s a => ¬ Arc.clean (S.dirt b) x c)
  have v : S.reject b c ⊆ A ∪ U := by
    intro x h
    have d := (mem_filter.mp h).2
    by_cases q : x.live c
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun p => d ⟨q,p⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  have n : A.card*L ≤ 2*Fintype.card (Arc s a) := by
    simpa only [A,Fintype.card_subtype] using boundary_two g c
  have r : U.card*L ≤ Fintype.card (Arc s a) := by
    simpa only [U,Fintype.card_subtype] using
      (Nat.mul_le_mul_right L (Arc.discarded (S.dirt b) c)).trans (S.small b)
  apply (Nat.mul_le_mul_right _ ((card_le_card v).trans (card_union_le _ _))).trans
  rw [add_mul]
  omega

variable [Fintype I] [Fintype B]

theorem estimate (g : 3*a+L=s) (c : Color) :
    (S.lost c).card * L ≤ P.lost.card * L + Fintype.card B * (3 * Fintype.card (Arc s a)) := by
  let R : Finset (B × Arc s a) := univ.biUnion (fun b => (S.reject b c).image (Prod.mk b))
  have sub : S.lost c ⊆ P.lost ∪ (R.map P.put) := by
    intro w q
    apply mem_union.mpr
    by_cases h : P.hit w
    · obtain ⟨⟨b,x⟩,e⟩ := h
      right
      refine mem_map.mpr ⟨(b,x),mem_biUnion.mpr ⟨b,mem_univ _,?_⟩,e⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun v => (mem_filter.mp q).2 ⟨b,x,e,v⟩⟩,rfl⟩
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  have f := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map] at f
  apply (Nat.mul_le_mul_right L f).trans
  rw [add_mul]
  apply Nat.add_le_add_left
  have v : R.card ≤ ∑ b, (S.reject b c).card := card_biUnion_le.trans
    (sum_le_sum (fun b _ => card_image_le))
  apply (Nat.mul_le_mul_right L v).trans
  rw [sum_mul]
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s:=univ) (fun b _ => S.few g b c)

theorem total (g : 3*a+L=s) (l : 0 < L) (u : L ≤ 2^m) (p : P.dense m)
    {z : ℕ} (cost : 4*z ≤ 25*L) (c : Color) :
    (S.lost c).card*z ≤ 25*3^(Fintype.card I) := by
  let T := 3^(Fintype.card I)
  have f : P.lost.card*L ≤ T := (Nat.mul_le_mul_left _ u).trans p
  have h : Fintype.card B*Fintype.card (Arc s a)≤T := (Nat.le_add_left _ _).trans P.total.le
  have w : (S.lost c).card * L ≤ 4*T := by
    apply (S.estimate g c).trans
    rw [mul_left_comm _ 3]
    omega
  apply Nat.le_of_mul_le_mul_right _ l
  calc
    _ = (S.lost c).card*L*z := by ring
    _ ≤ 4*T*z := Nat.mul_le_mul_right _ w
    _ = T*(4*z) := by ring
    _ ≤ T*(25*L) := Nat.mul_le_mul_left _ cost
    _ = _ := by unfold T;ring

end Stencil
end
end Triad.Interlace
