import Mosaic.Pulse
import Interlace.Links

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
namespace Chart
variable {m r t : ℕ} [NeZero r] {I : Type}
variable (A : Chart I m) (f : Fin t ≃ Fin r × I)
variable {x y z : Tape t} {i j : Fin t} {c : Color}

def castTape (x : Tape t) : Roll r I := x ∘ f.symm

omit [NeZero r] in
theorem cast_inj : Function.Injective (castTape f) := by
  intro x y g
  funext i
  simpa only [castTape,Function.comp_apply,Equiv.symm_apply_apply] using congrFun g (f i)

omit [NeZero r] in
theorem switch_iff : Turn (castTape f x) c (castTape f y) ↔ ∃ i, Switch x y c i := by
  constructor
  · rintro ⟨k,h,g,p⟩
    refine ⟨f.symm k,h,g,?_⟩
    intro l d
    have e := p (f l) (fun u => d (f.eq_symm_apply.mpr u))
    simpa only [castTape,Function.comp_apply,Equiv.symm_apply_apply] using e
  rintro ⟨k,h,g,p⟩
  refine ⟨f k,by simpa only [castTape,Function.comp_apply,Equiv.symm_apply_apply] using h,by simpa only [castTape,Function.comp_apply,Equiv.symm_apply_apply] using g,?_⟩
  intro l d
  exact p (f.symm l) (fun u => d (f.symm_apply_eq.mp u))

variable [Fintype I]

def code (x : Tape t) := A.stamp (castTape f x)
def use (x : Tape t) := (A.observe (castTape f x)).image f.symm
def valid (x : Tape t) (c : Color) := A.lit (castTape f x) c
def lost (c : Color) : Finset (Tape t) := univ.filter (fun x => ¬ A.valid f x c)
def go (x : Tape t) (c : Color) (i : Fin t) :=
  A.valid f x c ∧ ∃ y, Switch x y c i ∧ A.code f x=A.code f y
def backAt (y : Tape t) (c : Color) (i : Fin t) :=
  A.valid f y c ∧ ∃ x, Switch x y (down c) i ∧ A.code f x=A.code f y

theorem relation (p : Switch x y c i) (e : A.code f x=A.code f y) :
    A.related (castTape f x) c (castTape f y) :=
  ⟨(switch_iff f).mpr ⟨_,p⟩,e⟩

theorem go_iff : (∃ i, A.go f x c i) ↔ A.valid f x c := by
  refine ⟨fun ⟨i,p⟩ => p.1,?_⟩
  intro h
  obtain ⟨y,d,e⟩ := A.advance h
  let z : Tape t := y ∘ f
  have g : castTape f z=y := by funext l; simp [castTape,z]
  rw [←g] at d e
  obtain ⟨i,p⟩ := (switch_iff f).mp d
  exact ⟨_,h,z,p,e⟩

theorem back_iff : (∃ i, A.backAt f y c i) ↔ A.valid f y c := by
  refine ⟨fun ⟨i,p⟩ => p.1,?_⟩
  intro h
  obtain ⟨x,d,e⟩ := A.retreat h
  let z : Tape t := x ∘ f
  have g : castTape f z=x := by funext l; simp [castTape,z]
  rw [←g] at d e
  obtain ⟨i,p⟩ := (switch_iff f).mp d
  exact ⟨_,h,z,p,e⟩

theorem go_once (p : A.go f x c i) (q : A.go f x c j) : i=j := by
  obtain ⟨h,y,a,e⟩ := p
  obtain ⟨_,z,b,d⟩ := q
  have t := A.next_unique (A.acts_on h) (A.relation f a e) (A.relation f b d)
  obtain rfl := cast_inj f t
  exact Pack.eq_site a b

theorem back_once (p : A.backAt f y c i) (q : A.backAt f y c j) : i=j := by
  obtain ⟨h,x,a,e⟩ := p
  obtain ⟨_,z,b,d⟩ := q
  have t := A.prev_unique (A.acts_on h) (A.relation f a e) (A.relation f b d)
  obtain rfl := cast_inj f t
  exact Pack.eq_site a b

theorem funded (a : Switch x y c i) (p : A.go f x c i) : A.code f x=A.code f y := by
  obtain ⟨_,z,b,d⟩ := p
  suffices z=y by exact this ▸ d
  funext k
  by_cases e : k=i
  · rw [e,a.2.1,b.2.1]
  exact (b.2.2 k e).symm.trans (a.2.2 k e)

theorem refund (a : Switch x y c i) (p : A.backAt f y (up c) i) : A.code f x=A.code f y := by
  obtain ⟨_,z,b,d⟩ := p
  rw [down_up] at b
  suffices z=x by exact this ▸ d
  funext k
  by_cases e : k=i
  · rw [e,a.1,b.1]
  exact (b.2.2 k e).trans (a.2.2 k e).symm

theorem opposite (a : Switch x y c i) : A.go f x c i ↔ A.backAt f y (up c) i := by
  constructor
  · intro p
    have e := A.funded f a p
    exact ⟨(A.follows (A.relation f a e)).mp p.1,x,by rw [down_up];exact a,e⟩
  intro p
  have e := A.refund f a p
  exact ⟨(A.follows (A.relation f a e)).mpr p.1,y,a,e⟩

theorem restricted (a : Switch x y c i) (p : A.backAt f y (up c) j)
    (e : A.code f x=A.code f y) : i=j :=
  A.back_once f ⟨p.1,x,by rw [down_up];exact a,e⟩ p

omit [Fintype I] in
theorem size (x : Tape t) : (A.use f x).card≤m := card_image_le.trans (A.small _)

theorem guard (a : Switch x y c i) (e : A.code f x=A.code f y) : A.use f x=A.use f y := by
  rw [use,use,A.unchanged (A.relation f a e)]

theorem hook (p : A.go f x c i) : i∈A.use f x := by
  obtain ⟨h,y,a,e⟩ := p
  refine mem_image.mpr ⟨f i,A.covers (A.relation f a e) (A.acts_on h) ?_,f.symm_apply_apply _⟩
  simp only [castTape,Function.comp_apply,Equiv.symm_apply_apply,a.1,a.2.1]
  exact ne_up c

theorem raised (p : A.backAt f y c i) : i∈A.use f y := by
  obtain ⟨x,a,e⟩ := p.2
  rw [← A.guard f a e]
  exact A.hook f ((A.opposite f a).mpr (by rw [up_down];exact p))

end Chart
end
end Triad.Interlace.Bypass
