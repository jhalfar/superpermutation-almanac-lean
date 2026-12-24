import Mosaic.Pad

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {x y z a b : Arc s 1} {c d j k : Color}

def hop (x y : Arc s 1) := ∃ c, x.forward c y
def beside (x y : Arc s 1) := hop x y ∨ hop y x
def nextTo (x y : Arc s 1) := x=y ∨ beside x y

theorem beside.symm (p : beside x y) : beside y x := Or.symm p
theorem nextTo.symm (p : nextTo x y) : nextTo y x :=
  p.imp Eq.symm beside.symm

def trace (x : Arc s 1) := x.p 0 + x.p 1 + x.p 2

theorem count_bit (v : Color) : bit 0 v + bit 1 v + bit 2 v = 1 := by decide +revert

theorem length_min (x : Arc s 1) : 3≤s := by
  have := x.gaps
  omega

theorem hop.amount (p : hop x y) : ∃ v : ℤ, (s:ℤ) ∣ v ∧ trace y = trace x - 1 + 3*v := by
  obtain ⟨i,v,w,d⟩ := p
  refine ⟨v,w,?_⟩
  have := count_bit i
  simp only [trace,d]
  omega

theorem beside.amount (p : beside x y) :
    ∃ v : ℤ, (s:ℤ) ∣ v ∧ ∃ a : ℤ, (a=1 ∨ a= -1) ∧ trace y = trace x + a + 3*v := by
  rcases p with p|p
  · obtain ⟨v,w,b⟩ := p.amount
    exact ⟨v,w,-1,Or.inr rfl,by omega⟩
  obtain ⟨v,w,b⟩ := p.amount
  exact ⟨-v,dvd_neg.mpr w,1,Or.inl rfl,by omega⟩

theorem triangle (xy : beside x y) (yz : beside y z) (zx : beside z x) : False := by
  obtain ⟨v,l,a,p,f⟩ := xy.amount
  obtain ⟨u,m,b,q,g⟩ := yz.amount
  obtain ⟨w,n,c,r,h⟩ := zx.amount
  have d : (s:ℤ) ∣ v+u+w := dvd_add (dvd_add l m) n
  have y := length_min x
  have t := bounded_zero d (by omega) (by omega)
  omega

theorem hop.no_return (p : hop x y) (q : hop y x) : False := by
  obtain ⟨v,l,f⟩ := p.amount
  obtain ⟨u,m,g⟩ := q.amount
  omega

theorem beside.ne (p : beside x y) : x≠y := by
  rintro rfl
  exact triangle p p p

theorem color_eq (p : x.forward c y) (q : x.forward d y) : c=d := by
  obtain ⟨v,l,f⟩ := p
  obtain ⟨u,m,g⟩ := q
  by_contra n
  have a : bit c d=0 := ite_eq_right n
  have b : bit d c=0 := ite_eq_right (Ne.symm n)
  have w : y.p c = x.p c -1 + v := (f c).trans (by rw [bit_self])
  have z : y.p d = x.p d -1 + u := (g d).trans (by rw [bit_self])
  have h := f d
  have t := g c
  omega

theorem near1 (p : x.forward c y) : beside x y := Or.inl ⟨c,p⟩
theorem near2 (p : x.forward c y) : beside y x := (near1 p).symm

structure Bridge (x : Arc s 1) (c : Color) where
  left : Arc s 1
  right : Arc s 1
  enter : left.forward (down c) x
  leave : x.forward c right

namespace Bridge
variable (p : Bridge x c) (q : Bridge x d)

theorem exists_of_live (h : x.live c) : Nonempty (Bridge x c) := by
  obtain ⟨a,l⟩ := h.reverse
  obtain ⟨b,r⟩ := h.forward
  exact ⟨a,b,l,r⟩

instance : Subsingleton (Bridge x c) := by
  refine ⟨?_⟩
  rintro ⟨a,b,l,r⟩ ⟨d,e,m,n⟩
  obtain rfl := l.once m
  obtain rfl := r.unique n
  rfl

def point (p : Bridge x c) (j : Color) := if j=0 then p.left else if j=1 then x else p.right

@[simp] theorem start : p.point 0=p.left := rfl
@[simp] theorem center : p.point 1=x := rfl
@[simp] theorem finish : p.point 2=p.right := rfl

theorem shell (j : Color) : nextTo x (p.point j) := by
  unfold point
  split
  · exact Or.inr (near2 p.enter)
  split
  · exact Or.inl rfl
  exact Or.inr (near1 p.leave)

theorem orientation (j : Color) :
    (j=0 ∧ (p.point j).forward (down c) x) ∨ (j=1 ∧ p.point j=x) ∨
    (j=2 ∧ x.forward c (p.point j)) := by
  rcases (by decide : ∀ i : Color, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,p.enter⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  exact Or.inr (Or.inr ⟨rfl,p.leave⟩)

theorem agree (h : p.point j = q.point k) : j=k ∧ (j=1 ∨ c=d) := by
  have v := p.orientation j
  rw [h] at v
  rcases v with ⟨rfl,u⟩|⟨rfl,u⟩|⟨rfl,u⟩
  · rcases q.orientation k with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
    · exact ⟨rfl,Or.inr (by simpa using congrArg up (color_eq u t))⟩
    · exact ((near1 u).ne t).elim
    exact (hop.no_return ⟨_,u⟩ ⟨_,t⟩).elim
  · rcases q.orientation k with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
    · exact ((near1 t).ne u).elim
    · exact ⟨rfl,Or.inl rfl⟩
    exact ((near2 t).ne u).elim
  rcases q.orientation k with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
  · exact (hop.no_return ⟨_,u⟩ ⟨_,t⟩).elim
  · exact ((near2 u).ne t).elim
  exact ⟨rfl,Or.inr (color_eq u t)⟩

theorem passes (h : (p.point j).forward l (q.point k)) :
    (j=0 ∧ k=1 ∧ l=down c) ∨ (j=1 ∧ k=2 ∧ l=d) := by
  have u := near1 h
  rcases p.orientation j with ⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,v⟩
  · rcases q.orientation k with ⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩
    · exact (triangle u (near1 w) (near2 v)).elim
    · exact Or.inl ⟨rfl,rfl,color_eq h v⟩
    exact (triangle u (near2 w) (near2 v)).elim
  · rcases q.orientation k with ⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩
    · exact (hop.no_return ⟨_,h⟩ ⟨_,w⟩).elim
    · exact (u.ne (v.trans w.symm)).elim
    exact Or.inr ⟨rfl,rfl,color_eq h w⟩
  rcases q.orientation k with ⟨rfl,w⟩|⟨rfl,w⟩|⟨rfl,w⟩
  · exact (triangle u (near1 w) (near1 v)).elim
  · exact (hop.no_return ⟨_,h⟩ ⟨_,v⟩).elim
  exact (triangle u (near2 w) (near1 v)).elim

end Bridge

abbrev Stage := Color × Fin 4
def number (a : Stage) := a.1.val*4 + a.2.val

def openStage (a : Stage) := 0<number a ∧ number a<11

theorem same_number {a b : Stage} (h : number a=number b) : a=b := by
  apply Prod.ext
  · apply Fin.ext
    unfold number at h
    omega
  apply Fin.ext
  unfold number at h
  omega

theorem base_iff (b c : Color) (a : Stage) :
    glyph b c a.1 a.2 ≠ clear ↔ openStage a := by
  rw [ne_eq,clear_iff]
  exact (by decide : ∀ (v : Color) (i : Fin 4), (¬ ((v=0 ∧ i=0) ∨ (v=2 ∧ i=3))) ↔ (0<number (v,i) ∧ number (v,i)<11)) a.1 a.2

theorem touch_clear {a : Stage} {b c : Color}
    (i : openStage a) (h : oneApart clear (glyph b c a.1 a.2)) :
    a=(0,1) ∨ a=(2,2) := by
  exact (by decide : ∀ (v : Color) (t : Fin 4), (0<number (v,t) ∧ number (v,t)<11) → (v=0 ∧ t.val≤1) ∨ (v=2 ∧ 2≤t.val) → (v,t)=((0:Color),1) ∨ (v,t)=(2,2)) a.1 a.2 i (clear_edge h)

theorem same_height {b : Color} {i j : Stage} (h : i.1=j.1)
    (e : glyph b c i.1 i.2 = glyph b c j.1 j.2) : i=j := by
  rcases glyph_eq e with ⟨_,q⟩|⟨q,_⟩|⟨q,_⟩
  · exact Prod.ext h q
  · exact (up_ne _ (q.trans h.symm)).elim
  exact (up_ne _ (q.trans h)).elim

theorem level_gap {b : Color} {i j : Stage} (h : i.1.val+1=j.1.val)
    (e : glyph b c i.1 i.2 = glyph b c j.1 j.2) :
    i.2=3 ∧ j.2=0 ∧ number j=number i+1 := by
  rcases glyph_eq e with ⟨q,_⟩|⟨_,m,n⟩|⟨q,_⟩
  · rw [q] at h
    omega
  · refine ⟨m,n,?_⟩
    unfold number
    rw [m,n]
    omega
  exact (by decide : ∀ (d e : Color), d.val+1=e.val → up e=d → False) i.1 j.1 h q |>.elim

theorem next_stage {i j : Stage} (a : number j = number i+1) :
    (i.1=j.1 ∧ j.2.val=i.2.val+1) ∨ (i.1.val+1=j.1.val ∧ i.2=3 ∧ j.2=0) := by
  unfold number at a
  by_cases h : i.1=j.1
  · rw [h] at a
    exact Or.inl ⟨h,by omega⟩
  have v : i.1.val ≠ j.1.val := fun e => h (Fin.ext e)
  have e : i.2.val=3 := by omega
  have f : j.2.val=0 := by omega
  exact Or.inr ⟨by omega,Fin.ext e,Fin.ext f⟩

theorem next_carry {i j : Stage} (h : number j = number i+1) :
    carries c j.1 j.2 = up (carries c i.1 i.2) := by
  rcases next_stage h with ⟨a,d⟩ | ⟨m,r,l⟩
  · rw [← a]
    exact lin _ _ d
  have v := (by decide : ∀ i j : Color, i.val+1=j.val → j=up i) i.1 j.1 m
  rw [l,r,v,crossing]

end
end Triad.Interlace.Bypass
