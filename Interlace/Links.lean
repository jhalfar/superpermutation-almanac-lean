import Interlace.Place
import Triad.Heights

/-! A reversible partial motion on the ambient color tapes.
The index of the modified site is unique in both directions. -/
namespace Triad.Interlace
noncomputable section
open scoped Classical
variable {s a t : ℕ} {B C : Type}

namespace Pack
variable (P : Pack s a (Fin t) B C) {w v u : Tape t} {c : Color} {i j : Fin t}

def link (w v : Tape t) (c : Color) :=
  ∃ (b : B) (x y : Arc s a), P.put (b,x)=w ∧ P.put (b,y)=v ∧ x.forward c y

def go (w : Tape t) (c : Color) (i : Fin t) :=
  ∃ v, P.link w v c ∧ Switch w v c i

def back (v : Tape t) (c : Color) (i : Fin t) :=
  ∃ w, P.link w v (down c) ∧ Switch w v (down c) i

theorem next_unique (p : P.link w v c) (q : P.link w u c) : v=u := by
  obtain ⟨b,x,y,rfl,rfl,d⟩ := p
  obtain ⟨b',x',z,e,rfl,h⟩ := q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (P.put.injective e)
  rw [d.unique h]

theorem prev_unique (p : P.link w v c) (q : P.link u v c) : w=u := by
  obtain ⟨b,x,y,rfl,rfl,d⟩ := p
  obtain ⟨b',z,y',rfl,e,h⟩ := q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (P.put.injective e)
  rw [d.once h]

theorem site_go (p : P.go w c i) : w i=c := p.choose_spec.2.1

theorem site_back (p : P.back v c i) : v i=c := p.choose_spec.2.2.1.trans (up_down c)

theorem eq_site (p : Switch w v c i) (q : Switch w v c j) : i=j := by
  by_contra h
  have e := q.2.2 i h
  rw [p.1,p.2.1] at e
  exact (by decide : ∀ i : Color, i≠up i) c e

theorem go_once (p : P.go w c i) (q : P.go w c j) : i=j := by
  obtain ⟨v,a,b⟩ := p
  obtain ⟨u,d,e⟩ := q
  rw [P.next_unique a d] at b
  exact eq_site b e

theorem back_once (p : P.back v c i) (q : P.back v c j) : i=j := by
  obtain ⟨w,a,b⟩ := p
  obtain ⟨u,d,e⟩ := q
  rw [P.prev_unique a d] at b
  exact eq_site b e

theorem has_go : (∃ i, P.go w c i) ↔ P.ready w c := by
  constructor
  · rintro ⟨i,v,⟨b,x,y,rfl,rfl,d⟩,_⟩
    exact ⟨b,x,rfl,d.present.1⟩
  rintro ⟨b,x,rfl,p⟩
  obtain ⟨y,d⟩ := p.forward
  obtain ⟨i,q⟩ := P.write (i:=b) d
  exact ⟨i,P.put (b,y),⟨b,x,y,rfl,rfl,d⟩,q⟩

theorem has_back : (∃ i, P.back v c i) ↔ P.ready v c := by
  constructor
  · rintro ⟨i,w,⟨b,x,y,rfl,rfl,d⟩,_⟩
    exact ⟨b,y,rfl,by simpa only [up_down] using d.present.2⟩
  rintro ⟨b,y,rfl,p⟩
  obtain ⟨x,d⟩ := p.reverse
  obtain ⟨i,q⟩ := P.write (i:=b) d
  exact ⟨i,P.put (b,x),⟨b,x,y,rfl,rfl,d⟩,q⟩

theorem matched (e : Switch w v c i) : P.go w c i ↔ P.link w v c := by
  refine ⟨?_,fun h => ⟨v,h,e⟩⟩
  rintro ⟨u,h,a⟩
  suffices u=v by rwa [←this]
  funext k
  by_cases d : k=i
  · rw [d,a.2.1,e.2.1]
  exact (a.2.2 k d).symm.trans (e.2.2 k d)

theorem opposite (e : Switch w v c i) : P.go w c i ↔ P.back v (up c) i := by
  rw [P.matched e,back,down_up]
  refine ⟨fun h => ⟨w,h,e⟩,?_⟩
  rintro ⟨u,h,a⟩
  suffices u=w by rwa [←this]
  funext k
  by_cases d : k=i
  · rw [d,a.1,e.1]
  exact (a.2.2 k d).trans (e.2.2 k d).symm

end Pack
end
end Triad.Interlace
