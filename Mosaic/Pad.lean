import Mosaic.Stencil

namespace Triad.Interlace.Bypass
noncomputable section
open Finset

abbrev Pad := Color × Color
def clear (p : Pad) := p.1

def address (b c i : Color) : Pad := (i,b+c*i)

def sheet (b c : Color) (p : Pad) := p.2 = b+c*p.1

def dye (j : Color) (t : Fin 4) (i : Color) : Color :=
  if i.val<t.val then up j else j

def glyph (b c j : Color) (t : Fin 4) (p : Pad) : Color :=
  if p.2=b+c*p.1 then p.1 + dye j t (p.1-down c) else p.1

def carries (c j : Color) (t : Fin 4) : Color :=
  down c+j+⟨t.val%3,Nat.mod_lt _ (by decide)⟩

def oneApart {I : Type} (x y : I → Color) :=
  ∃ k, ∀ i, i≠k → x i=y i

variable {b c d e j k l : Color} {t u : Fin 4}

theorem first (b c : Color) : glyph b c 0 0 = clear := by
  funext p
  simp [glyph,clear,dye]

theorem last (b c : Color) : glyph b c 2 3 = clear := by
  funext p
  have a : ∀ i : Color, dye 2 3 i = 0 := by decide
  simp [glyph,clear,a]

theorem join (b c j : Color) : glyph b c j 3 = glyph b c (up j) 0 := by
  have a : ∀ i : Color, dye j 3 i = dye (up j) 0 i := by decide +revert
  funext p
  unfold glyph
  rw [a]

theorem paint (b c j i : Color) (t : Fin 4) :
    glyph b c j t (address b c (down c+i)) = down c+i+dye j t i := by
  simp [glyph,address]

theorem tick (b c j : Color) (h : u.val=t.val+1) :
    Turn (glyph b c j t) (carries c j t) (glyph b c j u) := by
  let i : Color := ⟨t.val,by omega⟩
  have v : dye j t i = j := by simp [dye,i]
  have w : dye j u i = up j := by simp [dye,i,h]
  have a : carries c j t = down c+i+j := by
    have e : (⟨t.val%3,Nat.mod_lt _ (by decide)⟩ : Color)=i :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [carries,e,add_right_comm]
  refine ⟨address b c (down c+i),?_,?_,?_⟩
  · rw [paint,v,a]
  · rw [paint,w,a,up,up,← add_assoc]
  intro p n
  by_cases q : p.2=b+c*p.1
  · have ne : p.1-down c≠i := by
      intro o
      apply n
      have := congrArg (down c + ·) o
      rw [add_sub_cancel] at this
      exact Prod.ext this (q.trans (congrArg (fun z => b+c*z) this))
    have nt : (p.1-down c).val≠t.val := fun d => ne (Fin.ext d)
    have o : (p.1-down c).val<t.val ↔ (p.1-down c).val<u.val := by omega
    simp [glyph,q,dye,o]
  simp [glyph,q]

theorem apart_symm {I : Type} {x y : I → Color} (p : oneApart x y) : oneApart y x := by
  obtain ⟨k,e⟩ := p
  exact ⟨k,fun i h => (e i h).symm⟩

theorem affine (b c d e k : Color)
    (a : ∀ i : Color, i≠k → b+c*i=d+e*i) : b=d ∧ c=e := by
  decide +revert

theorem middle (a : oneApart (glyph b c 1 t) (glyph d e j u)) : b=d ∧ c=e := by
  obtain ⟨p,h⟩ := a
  apply affine b c d e p.1
  intro i ne
  have q := h (address b c i) (fun g => ne (congrArg Prod.fst g))
  by_contra v
  have l : ∀ (t : Fin 4) (m : Color), dye 1 t m ≠ 0 := by decide
  simp [address,glyph,v,l] at q

theorem glyph_eq (p : glyph b c j t = glyph b c k u) :
    (j=k ∧ t=u) ∨ (up j=k ∧ t=3 ∧ u=0) ∨ (up k=j ∧ t=0 ∧ u=3) := by
  have a : ∀ i, dye j t i = dye k u i := by
    intro i
    have e := congrFun p (address b c (down c+i))
    rw [paint,paint] at e
    exact add_left_cancel e
  exact (by decide : ∀ (j k : Color) (t u : Fin 4), (∀ i, dye j t i = dye k u i) →
    (j=k ∧ t=u) ∨ (up j=k ∧ t=3 ∧ u=0) ∨ (up k=j ∧ t=0 ∧ u=3)) j k t u a

theorem clear_iff (b c j : Color) (t : Fin 4) :
    glyph b c j t = clear ↔ (j=0 ∧ t=0) ∨ (j=2 ∧ t=3) := by
  constructor
  · intro p
    have q := glyph_eq (p.trans (first b c).symm)
    clear p
    decide +revert
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact first _ _
  exact last _ _

theorem apart_dye (a : oneApart (glyph b c j t) (glyph b c k u)) :
    ∃ h : Color, ∀ i, i≠h → dye j t i = dye k u i := by
  obtain ⟨p,h⟩ := a
  refine ⟨p.1-down c,?_⟩
  intro i ne
  have v : address b c (down c+i) ≠ p := by
    intro g
    apply ne
    rw [← g,address]
    simp
  have n := h _ v
  rw [paint,paint] at n
  exact add_left_cancel n

theorem clear_edge (a : oneApart clear (glyph b c j t)) :
    (j=0 ∧ t.val≤1) ∨ (j=2 ∧ 2≤t.val) := by
  rw [← first b c] at a
  exact (by decide : ∀ (j : Color) (t : Fin 4),
    (∃ h : Color, ∀ i, i≠h → dye 0 0 i = dye j t i) →
    (j=0 ∧ t.val≤1) ∨ (j=2 ∧ 2≤t.val)) j t (apart_dye a)

theorem step (a : oneApart (glyph b c j t) (glyph b c j u)) :
    t.val≤u.val+1 ∧ u.val≤t.val+1 := by
  exact (by decide : ∀ (j : Color) (t u : Fin 4),
    (∃ h : Color, ∀ i, i≠h → dye j t i = dye j u i) →
    t.val≤u.val+1 ∧ u.val≤t.val+1) j t u (apart_dye a)

theorem neither {I : Type} {x y : I → Color} {c d : Color} (p : Turn x c y) (q : Turn y d x) : False := by
  obtain ⟨i,a,b,h⟩ := p
  obtain ⟨j,l,m,r⟩ := q
  by_cases e : i=j
  · subst j
    rw [a] at m
    rw [b] at l
    exact (by decide : ∀ x y, x=up y → up x = y → False) c d m l
  have t := r i e
  rw [a,b] at t
  exact up_ne _ t

theorem turn_ne {I : Type} {x y : I → Color} {c : Color} (p : Turn x c y) : x≠y := by
  obtain ⟨i,a,b,_⟩ := p
  intro q
  exact ne_up c ((a.symm.trans (congrFun q i)).trans b)

theorem turn_label {I : Type} {x y : I → Color} {c d : Color} (p : Turn x c y) (q : Turn x d y) : c=d := by
  obtain ⟨i,a,b,h⟩ := p
  obtain ⟨j,l,m,r⟩ := q
  by_cases e : i=j
  · subst j
    exact a.symm.trans l
  have t := r i e
  rw [a,b] at t
  exact (ne_up _ t).elim

theorem turn_apart {I : Type} {x y : I → Color} {c : Color} (p : Turn x c y) : oneApart x y := by
  obtain ⟨i,a,b,h⟩ := p
  exact ⟨i,h⟩

theorem tick_iff : Turn (glyph b c j t) d (glyph b c j u) ↔
    u.val=t.val+1 ∧ d=carries c j t := by
  constructor
  · intro p
    have a := step (turn_apart p)
    have ne : t≠u := fun h => turn_ne p (h ▸ rfl)
    have ok : u.val=t.val+1 := by
      by_contra x
      exact neither p (tick b c j (by omega))
    exact ⟨ok,turn_label p (tick b c j ok)⟩
  rintro ⟨a,rfl⟩
  exact tick b c j a

theorem lin (c j : Color) (l : u.val=t.val+1) :
    carries c j u = up (carries c j t) := by
  decide +revert

theorem crossing (c j : Color) : carries c (up j) 0 = up (carries c j 3) := by
  decide +revert

theorem emit (c : Color) :
    carries c 0 0 = down c ∧ carries c 0 3 = down c ∧ carries c 1 0=c ∧
    carries c 1 3=c ∧ carries c 2 0=up c ∧ carries c 2 3=up c := by
  decide +revert

theorem center_clear (b c : Color) (t : Fin 4) : ¬oneApart clear (glyph b c 1 t) := by
  intro p
  have a := clear_edge p
  rcases a with h|h
  · exact (by decide : (1:Color)≠0) h.1
  exact (by decide : (1:Color)≠2) h.1

open scoped Classical in
theorem same_mark {I : Type} [Fintype I] {x y : I → Color}
    (p : Turn x c y) : (∑ i,x i) ≠ (∑ i,y i) := by
  obtain ⟨i,a,b,h⟩ := p
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => y j) (mem_univ i)]
  have l : ∑ k ∈ univ.erase i,x k = ∑ k ∈ univ.erase i,y k :=
    sum_congr rfl fun k z => h k (mem_erase.mp z).1
  rw [l,a,b]
  exact fun q => ne_up _ (add_right_cancel q)

end
end Triad.Interlace.Bypass
