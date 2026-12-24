import Mosaic.Chart

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
open Triad.Cylinder.Tile

namespace Chart
variable {m r : ℕ} [NeZero r] {I : Type} (A : Chart I m)
abbrev Roll (r : ℕ) (I : Type) := Fin r × I → Color
variable {x y z : Roll r I} {w v : I → Color} {c : Color}

def flags (x : Roll r I) (j : Fin r) := A.hit (Cylinder.Tile.sheet x j)
def win (x : Roll r I) := pick (A.flags x)
def middle (x : Roll r I) := Cylinder.Tile.sheet x (A.win x)
def ok (x : Roll r I) := A.hit (A.middle x)
def lit (x : Roll r I) (c : Color) := A.acts (A.middle x) c

theorem ok_iff : A.ok x ↔ ∃ k, A.flags x k :=
  ⟨fun h => ⟨A.win x,h⟩,fun h => Pack.picked h⟩

def replace (x : Roll r I) (w : I → Color) : Roll r I :=
  fun i => if i.1=A.win x then w i.2 else x i

theorem installed (x : Roll r I) (w : I → Color) :
    Cylinder.Tile.sheet (A.replace x w) (A.win x)=w := by
  funext i
  simp [Cylinder.Tile.sheet,replace]

theorem untouched (x : Roll r I) (w : I → Color) (j : Fin r) (d : j≠A.win x) :
    Cylinder.Tile.sheet (A.replace x w) j=Cylinder.Tile.sheet x j := by
  funext i
  simp [Cylinder.Tile.sheet,replace,d]

theorem reselect (a : A.ok x) (g : A.hit w) : A.flags (A.replace x w)=A.flags x := by
  funext j
  unfold flags
  by_cases d : j=A.win x
  · rw [d,A.installed]
    exact propext (iff_of_true g a)
  rw [A.untouched x w j d]

theorem retain (a : A.ok x) (g : A.hit w) : A.win (A.replace x w)=A.win x :=
  congrArg pick (A.reselect a g)

theorem read (a : A.ok x) (g : A.hit w) : A.middle (A.replace x w)=w := by
  rw [middle,A.retain a g,A.installed]

theorem undo (a : A.ok x) (g : A.hit w) :
    A.replace (A.replace x w) (A.middle x)=x := by
  funext i
  rw [replace,A.retain a g]
  split
  · rename_i h
    exact congrArg x (Prod.ext h.symm rfl)
  rename_i h
  exact ite_eq_right h

variable [Fintype I]

def outside (x : Roll r I) (j : Fin r) : Color :=
  if j=A.win x then 0 else ∑ i, x (j,i)

def stamp (x : Roll r I) : Color × Color :=
  (∑ j, indicator (A.flags x j), ∑ j, A.outside x j)

theorem same_stamp (a : A.ok x) (g : A.hit w) : A.stamp x=A.stamp (A.replace x w) := by
  rw [stamp,stamp,A.reselect a g]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold outside
  rw [A.retain a g]
  split
  · rfl
  rename_i d
  exact congrArg (fun z : I → Color => ∑ i,z i) (A.untouched x w j d).symm

def related (x : Roll r I) (c : Color) (y : Roll r I) :=
  Turn x c y ∧ A.stamp x=A.stamp y

theorem extract (a : A.related x c y) :
    A.win x=A.win y ∧ (A.ok x ↔ A.ok y) ∧ Turn (A.middle x) c (A.middle y) ∧
    ∀ j, j≠A.win x → Cylinder.Tile.sheet x j=Cylinder.Tile.sheet y j := by
  obtain ⟨⟨⟨j,i⟩,h,k,t⟩,p⟩ := a
  have d : Cylinder.one x y (j,i) := ⟨by rw [h,k];exact ne_up _,t⟩
  have l := Prod.mk.inj p
  have f : A.flags x=A.flags y := by
    funext g
    by_cases b : g=j
    · subst g
      apply propext
      apply flag_eq
      exact single l.1 fun m n => by rw [flags,flags,sheet_away d n]
    rw [flags,flags,sheet_away d b]
  have e : A.win x=A.win y := congrArg pick f
  have w : j=A.win x := by
    by_contra b
    have r : A.outside x j=A.outside y j :=
      single l.2 fun g n => by
        unfold outside
        rw [e]
        simp only [show ∀ i, x (g,i)=y (g,i) from fun i => congrFun (sheet_away d n) i]
    rw [outside,outside,←e,ite_eq_right b,ite_eq_right b] at r
    exact (sheet_one d).1 (single r (sheet_one d).2)
  refine ⟨e,by rw [ok_iff,ok_iff,f],?_,fun g n => sheet_away d (w.symm ▸ n)⟩
  rw [middle,middle,←e,←w]
  exact ⟨i,h,k,(sheet_one d).2⟩

theorem slot {i : Fin r × I} (a : A.related x c y) (d : x i≠y i) : i.1=A.win x := by
  by_contra n
  exact d (congrFun ((A.extract a).2.2.2 _ n) i.2)

theorem left_replace (a : A.related x c y) : A.replace x (A.middle y) = y := by
  obtain ⟨e,_,_,t⟩ := A.extract a
  funext i
  rw [replace]
  split
  · rename_i h
    exact congrArg y (Prod.ext (e.symm.trans h.symm) rfl)
  rename_i h
  exact congrFun (t _ h) i.2

theorem right_replace (a : A.related x c y) : A.replace y (A.middle x) = x := by
  obtain ⟨e,_,_,t⟩ := A.extract a
  funext i
  rw [replace,←e]
  split
  · rename_i h
    exact congrArg x (Prod.ext h.symm rfl)
  rename_i h
  exact congrFun (t _ h).symm i.2

omit [Fintype I] in
theorem acts_on (h : A.lit x c) : A.ok x := A.ready h

theorem follows (a : A.related x c y) : A.lit x c ↔ A.lit y (up c) := by
  obtain ⟨_,e,t,_⟩ := A.extract a
  constructor
  · intro h
    exact (A.stable (A.acts_on h) (e.mp (A.acts_on h)) t).mp h
  intro h
  exact (A.stable (e.mpr (A.acts_on h)) (A.acts_on h) t).mpr h

theorem next_unique (h : A.ok x) (a : A.related x c y) (b : A.related x c z) : y=z := by
  obtain ⟨_,e,t,_⟩ := A.extract a
  obtain ⟨_,f,u,_⟩ := A.extract b
  have p := A.unique h (e.mp h) (f.mp h) t u
  exact (A.left_replace a).symm.trans ((congrArg (A.replace x) p).trans (A.left_replace b))

theorem prev_unique (h : A.ok x) (a : A.related y c x) (b : A.related z c x) : y=z := by
  obtain ⟨_,e,t,_⟩ := A.extract a
  obtain ⟨_,f,u,_⟩ := A.extract b
  have p := A.once h (e.mpr h) (f.mpr h) t u
  exact (A.right_replace a).symm.trans ((congrArg (A.replace x) p).trans (A.right_replace b))

theorem advance (h : A.lit x c) : ∃ y, A.related x c y := by
  obtain ⟨v,g,i,p,q,t⟩ := A.forward h
  refine ⟨A.replace x v,⟨(A.win x,i),p,(congrFun (A.installed x v) i).trans q,?_⟩,A.same_stamp (A.acts_on h) g⟩
  rintro ⟨j,l⟩ n
  by_cases a : j=A.win x
  · subst j
    exact (t _ fun d => n (Prod.ext rfl d)).trans (congrFun (A.installed x v) l).symm
  exact (congrFun (A.untouched x v j a) l).symm

theorem retreat (h : A.lit x c) : ∃ y, A.related y (down c) x := by
  obtain ⟨v,g,i,p,q,t⟩ := A.back h
  refine ⟨A.replace x v,⟨(A.win x,i),(congrFun (A.installed x v) i).trans p,q,?_⟩,(A.same_stamp (A.acts_on h) g).symm⟩
  rintro ⟨j,l⟩ n
  by_cases a : j=A.win x
  · subst j
    exact (congrFun (A.installed x v) l).trans (t _ fun d => n (Prod.ext rfl d))
  exact congrFun (A.untouched x v j a) l

def observe (x : Roll r I) : Finset (Fin r × I) :=
  if A.ok x then (A.watch (A.middle x)).image (Prod.mk (A.win x)) else ∅

omit [Fintype I] in
theorem small (x : Roll r I) : (A.observe x).card≤m := by
  rw [observe]
  split
  · exact card_image_le.trans (A.width _)
  simp

theorem unchanged (a : A.related x c y) : A.observe x=A.observe y := by
  obtain ⟨e,f,t,g⟩ := A.extract a
  rw [observe,observe,←f,←e]
  split
  · rename_i h
    rw [A.fixed h (f.mp h) t]
  rfl

theorem covers {i : Fin r × I} (a : A.related x c y) (h : A.ok x) (q : x i≠y i) : i∈A.observe x := by
  obtain ⟨e,f,t,g⟩ := A.extract a
  have p := A.slot a q
  rw [observe,ite_eq_left h]
  refine mem_image.mpr ⟨i.2,A.paid h (f.mp h) t ?_,Prod.ext p.symm rfl⟩
  rw [middle,middle,←e,←p]
  exact q

end Chart
end
end Triad.Interlace.Bypass
