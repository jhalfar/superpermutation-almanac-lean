import Mosaic.Film

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I B C : Type} {x y z a : Arc s 1} {c d e : Color}
variable {P : Pack s 1 I B C} {i j : B} {u v : Stage} {f g : Pad → Color}

def close (x y : Arc s 1) :=
  ∃ a b, nextTo x a ∧ nextTo a b ∧ nextTo b y

structure Layout (P : Pack s 1 I B C) where
  marked : B → Finset (Arc s 1)
  discard : B → Finset (Arc s 1)
  localize : ∀ {i j x c y}, i≠j → Turn (P.put (i,x)) c (P.put (j,y)) → x ∈ marked i ∧ y ∈ marked j
  isolated : ∀ {i x y}, x ∈ marked i → x ∉ discard i → y ∈ marked i → close x y → x=y

namespace Layout
variable (R : Layout P)

def alive (i : B) (x : Arc s 1) (c : Color) :=
  x.live c ∧ Arc.clean (R.discard i) x c

def bypass (i : B) (x : Arc s 1) (c : Color) :=
  x ∈ R.marked i ∧ R.alive i x c

theorem along (p : x.forward c y) : R.alive i x c ↔ R.alive i y (up c) :=
  and_congr (iff_of_true p.present.1 p.present.2) (Arc.stays _ p)

theorem boundary (h : R.bypass i x c) (n : beside x y) : y ∉ R.marked i := by
  intro t
  exact n.ne (R.isolated h.1 (Arc.outside h.2.2) t ⟨x,y,Or.inl rfl,Or.inr n,Or.inl rfl⟩)

theorem remove (h : R.bypass i x c) (k : R.bypass i y d) (p : Bridge x c) (q : Bridge y d)
    {l m : Color} (a : nextTo (p.point l) (q.point m)) : x=y :=
  R.isolated h.1 (Arc.outside h.2.2) k.1 ⟨_,_,p.shell _,a,(q.shell _).symm⟩

theorem marked_center (h : R.bypass i x c) (p : Bridge x c)
    {l : Color} (k : p.point l ∈ R.marked i) : l=1 := by
  rcases p.orientation l with ⟨_,n⟩|⟨a,_⟩|⟨_,n⟩
  · exact (R.boundary h (near2 n) k).elim
  · exact a
  exact (R.boundary h (near1 n) k).elim

variable [Fintype I] {w w' : Film I}

def here (i : B) (w : Film I) : Prop :=
  (∃ x, x ∉ R.marked i ∧ w=plain P i x) ∨
    ∃ x c, ∃ (p : Bridge x c) (u : Stage), R.bypass i x c ∧ openStage u ∧ w=film P i p u

def active (i : B) (w : Film I) (d : Color) : Prop :=
  (∃ x, x ∉ R.marked i ∧ w=plain P i x ∧ R.alive i x d) ∨
    ∃ x c, ∃ (p : Bridge x c) (u : Stage), R.bypass i x c ∧ openStage u ∧
      w=film P i p u ∧ d=carries c u.1 u.2

theorem enabled (h : R.active i w d) : R.here i w := by
  rcases h with ⟨x,g,rfl,_⟩|⟨x,c,p,u,h,g,rfl,_⟩
  · exact Or.inl ⟨x,g,rfl⟩
  exact Or.inr ⟨x,c,p,u,h,g,rfl⟩

theorem plain_active (h : x ∉ R.marked i) :
    R.active i (plain P i x) c ↔ R.alive i x c := by
  refine ⟨?_,fun t => Or.inl ⟨x,h,rfl,t⟩⟩
  rintro (⟨y,_,m,p⟩|⟨z,k,q,t,_,g,l,_⟩)
  · exact (plain_eq.mp m).2.symm ▸ p
  exact (film_ne g l.symm).elim

theorem locate (h : R.here i w) :
    ∃ x f, w=atPad P i x f ∧ (x ∈ R.marked i →
      ∃ (c : Color) (t : Fin 4), f=glyph (shade P i x) c 1 t) := by
  rcases h with ⟨x,g,rfl⟩|⟨x,c,p,u,h,g,rfl⟩
  · exact ⟨x,clear,rfl,fun a => (g a).elim⟩
  refine ⟨p.point u.1,light P i x c u,rfl,?_⟩
  intro b
  have t := R.marked_center h p b
  refine ⟨c,u.2,?_⟩
  rw [light,t,p.center]

theorem locate_eq (h : R.here i w) (k : R.here j w) : i=j := by
  obtain ⟨x,g,rfl,_⟩ := R.locate h
  obtain ⟨y,f,m,_⟩ := R.locate k
  exact (atPad_eq.mp m).1

theorem internal (h : R.here i w) (k : R.here j w') (p : Turn w c w') : i=j := by
  obtain ⟨x,g,rfl,r⟩ := R.locate h
  obtain ⟨y,f,rfl,t⟩ := R.locate k
  rcases atPad_turn.mp p with ⟨m,rfl⟩|⟨a,_⟩
  · by_contra v
    have d := R.localize v m
    obtain ⟨c,u,a⟩ := r d.1
    obtain ⟨b,w,l⟩ := t d.2
    have q : oneApart (glyph (shade P i x) c 1 u) (glyph (shade P j y) b 1 w) :=
      ⟨(0,0),fun j _ => congrFun (a.symm.trans l) j⟩
    exact same_mark m (middle q).1
  exact a

variable {p : Bridge x c}

theorem film_active (h : R.bypass i x c) (a : openStage u) :
    R.active i (film P i p u) d ↔ d=carries c u.1 u.2 := by
  refine ⟨?_,fun t => Or.inr ⟨x,c,p,u,h,a,rfl,t⟩⟩
  rintro (⟨y,_,m,_⟩|⟨y,k,q,t,n,_,l,r⟩)
  · exact (film_ne a m).elim
  have b := (atPad_eq.mp l).2.1
  obtain rfl := R.remove h n p q (Or.inl b)
  obtain ⟨rfl,rfl⟩ := film_eq l
  exact r

theorem stage_active (h : R.bypass i x c) (u : Stage) :
    R.active i (film P i p u) (carries c u.1 u.2) := by
  by_cases a : openStage u
  · exact (R.film_active h a).mpr rfl
  have z : u=(0,0) ∨ u=(2,3) := by
    unfold openStage number at a
    rcases (show u.1.val*4+u.2.val=0 ∨ u.1.val*4+u.2.val=11 by omega) with g|g
    · exact Or.inl (same_number g)
    exact Or.inr (same_number g)
  rcases z with rfl|rfl
  · rw [film_start,(emit c).1]
    apply (R.plain_active (R.boundary h (near2 p.enter))).mpr
    rw [R.along p.enter,up_down]
    exact h.2
  rw [film_end,(emit c).2.2.2.2.2]
  exact (R.plain_active (R.boundary h (near1 p.leave))).mpr ((R.along p.leave).mp h.2)

theorem film_right (h : R.bypass i x c) (a : openStage u)
    (k : R.here i w) (t : Turn (film P i p u) d w) :
    ∃ v, w=film P i p v ∧ number v=number u+1 ∧ d=carries c u.1 u.2 := by
  rcases k with ⟨y,_,rfl⟩|⟨y,f,q,v,l,_,rfl⟩
  · have g := (plain_out a t).1
    subst y
    rw [← film_end P i p] at t
    exact ⟨(2,3),(film_end _ _ _).symm,with_stage.mp t⟩
  have b : nextTo (p.point u.1) (q.point v.1) := by
    rcases local_turn.mp t with ⟨m,_⟩|⟨m,_⟩
    · exact Or.inr (near1 m)
    exact Or.inl m
  obtain rfl := R.remove h l p q b
  obtain rfl := film_label t
  obtain rfl := Subsingleton.elim p q
  exact ⟨v,rfl,with_stage.mp t⟩

theorem film_left (h : R.bypass i x c) (a : openStage u)
    (k : R.here i w) (t : Turn w d (film P i p u)) :
    ∃ v, w=film P i p v ∧ number u=number v+1 ∧ d=carries c v.1 v.2 := by
  rcases k with ⟨y,_,rfl⟩|⟨y,f,q,v,l,_,rfl⟩
  · have g := (plain_in a t).1
    subst y
    rw [← film_start P i p] at t
    exact ⟨(0,0),(film_start _ _ _).symm,with_stage.mp t⟩
  have b : nextTo (p.point u.1) (q.point v.1) := by
    rcases local_turn.mp t with ⟨m,_⟩|⟨m,_⟩
    · exact Or.inr (near2 m)
    exact Or.inl m.symm
  obtain rfl := R.remove h l p q b
  obtain rfl := film_label t
  obtain rfl := Subsingleton.elim p q
  exact ⟨v,rfl,with_stage.mp t⟩

theorem stable (h : R.here i w) (k : R.here i w') (p : Turn w c w') :
    R.active i w c ↔ R.active i w' (up c) := by
  rcases h with ⟨x,g,rfl⟩|⟨x,d,q,u,b,l,rfl⟩
  · rcases k with ⟨y,n,rfl⟩|⟨y,e,q,v,b,a,rfl⟩
    · rw [R.plain_active g,R.plain_active n]
      exact R.along (plain_turn.mp p)
    obtain ⟨u,m,t,r⟩ := R.film_left b a (Or.inl ⟨x,g,rfl⟩) p
    rw [m,r]
    have z := R.stage_active (p:=q) b v
    rw [next_carry t] at z
    exact iff_of_true (R.stage_active b u) z
  obtain ⟨v,rfl,t,rfl⟩ := R.film_right b l k p
  have z := R.stage_active (p:=q) b v
  rw [next_carry t] at z
  exact iff_of_true (R.stage_active b u) z

theorem exit_plain (k : R.here i w) (t : Turn (plain P i x) c w) :
    ∃ y, x.forward c y ∧ ((y ∉ R.marked i ∧ w=plain P i y) ∨
      (y ∈ R.marked i ∧ ∃ q : Bridge y (up c), w=film P i q (0,1))) := by
  rcases k with ⟨y,h,rfl⟩|⟨y,d,q,u,b,l,rfl⟩
  · exact ⟨y,plain_turn.mp t,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := plain_in l t
  refine ⟨y,q.enter,Or.inr ⟨b.1,?_⟩⟩
  rw [up_down]
  exact ⟨q,rfl⟩

theorem entry_plain (k : R.here i w) (t : Turn w c (plain P i x)) :
    ∃ y, y.forward c x ∧ ((y ∉ R.marked i ∧ w=plain P i y) ∨
      (y ∈ R.marked i ∧ ∃ q : Bridge y c, w=film P i q (2,2))) := by
  rcases k with ⟨y,h,rfl⟩|⟨y,d,q,u,b,l,rfl⟩
  · exact ⟨y,plain_turn.mp t,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨rfl,rfl,a⟩ := plain_out l t
  obtain rfl : c=d := by simpa using congrArg down a
  exact ⟨y,q.leave,Or.inr ⟨b.1,q,rfl⟩⟩

theorem same {z : Film I} :
    ((x ∉ R.marked i ∧ w=plain P i x) ∨
      (x ∈ R.marked i ∧ ∃ q : Bridge x c, w=film P i q u)) →
    ((x ∉ R.marked i ∧ z=plain P i x) ∨
      (x ∈ R.marked i ∧ ∃ q : Bridge x c, z=film P i q u)) → w=z := by
  rintro (⟨a,rfl⟩|⟨a,q,rfl⟩) (⟨b,rfl⟩|⟨b,k,rfl⟩)
  · rfl
  · exact (a b).elim
  · exact (b a).elim
  rw [Subsingleton.elim q k]

theorem unique {z : Film I} (a : R.here i z) (b : R.here i w) (d : R.here i w')
    (p : Turn z c w) (q : Turn z c w') : w=w' := by
  rcases a with ⟨x,_,rfl⟩|⟨x,f,r,u,h,l,rfl⟩
  · obtain ⟨x,m,n⟩ := R.exit_plain b p
    obtain ⟨y,k,t⟩ := R.exit_plain d q
    obtain rfl := m.unique k
    exact R.same n t
  obtain ⟨v,rfl,t,_⟩ := R.film_right h l b p
  obtain ⟨j,rfl,g,_⟩ := R.film_right h l d q
  rw [same_number (t.trans g.symm)]

theorem once {z : Film I} (a : R.here i z) (b : R.here i w) (d : R.here i w')
    (p : Turn w c z) (q : Turn w' c z) : w=w' := by
  rcases a with ⟨x,_,rfl⟩|⟨x,f,r,u,h,l,rfl⟩
  · obtain ⟨x,m,n⟩ := R.entry_plain b p
    obtain ⟨y,k,t⟩ := R.entry_plain d q
    obtain rfl := m.once k
    exact R.same n t
  obtain ⟨v,rfl,t,_⟩ := R.film_left h l b p
  obtain ⟨j,rfl,g,_⟩ := R.film_left h l d q
  rw [same_number (Nat.add_right_cancel (t.symm.trans g))]

theorem stages (a : openStage u) :
    (∃ v, number v=number u+1) ∧ (∃ v,number u=number v+1) := by
  obtain ⟨l,h⟩ := a
  let build (n : ℕ) (g : n<12) : Stage :=
    (⟨n/4,by omega⟩,⟨n%4,by omega⟩)
  have read (n : ℕ) (g : n<12) : number (build n g)=n := by
    simp only [number,build]
    omega
  exact ⟨⟨_,read (number u+1) (by omega)⟩,⟨build (number u-1) (by omega),by rw [read _ (by omega)];omega⟩⟩

theorem forward (h : R.active i w c) : ∃ v, R.here i v ∧ Turn w c v := by
  rcases h with ⟨x,g,rfl,h⟩|⟨x,d,p,u,k,l,rfl,rfl⟩
  · obtain ⟨y,a⟩ := h.1.forward
    by_cases b : y ∈ R.marked i
    · have l := (R.along a).mp h
      have m : R.bypass i y (up c) := ⟨b,l⟩
      obtain ⟨q⟩ := Bridge.exists_of_live l.1
      have o := q.enter
      rw [down_up] at o
      have e := a.once o
      refine ⟨film P i q (0,1),R.enabled (R.stage_active m _),?_⟩
      rw [e,← film_start P i q]
      apply with_stage.mpr
      exact ⟨rfl,((emit (up c)).1.trans (down_up c)).symm⟩
    exact ⟨plain P i y,Or.inl ⟨y,b,rfl⟩,plain_turn.mpr a⟩
  obtain ⟨v,t⟩ := (stages l).1
  exact ⟨film P i p v,R.enabled (R.stage_active k v),with_stage.mpr ⟨t,rfl⟩⟩

theorem back (h : R.active i w c) : ∃ v, R.here i v ∧ Turn v (down c) w := by
  rcases h with ⟨x,g,rfl,h⟩|⟨x,d,p,u,k,l,rfl,rfl⟩
  · obtain ⟨y,a⟩ := h.1.reverse
    by_cases b : y ∈ R.marked i
    · have l : R.alive i y (down c) := by
        rw [R.along a,up_down]
        exact h
      have m : R.bypass i y (down c) := ⟨b,l⟩
      obtain ⟨q⟩ := Bridge.exists_of_live l.1
      have e := a.unique q.leave
      refine ⟨film P i q (2,2),R.enabled (R.stage_active m _),?_⟩
      rw [e,← film_end P i q]
      apply with_stage.mpr
      exact ⟨rfl,(by decide : ∀ t, t=carries t 2 2) _⟩
    exact ⟨plain P i y,Or.inl ⟨y,b,rfl⟩,plain_turn.mpr a⟩
  obtain ⟨v,t⟩ := (stages l).2
  exact ⟨film P i p v,R.enabled (R.stage_active k v),with_stage.mpr ⟨t,by rw [next_carry t,down_up]⟩⟩

end Layout
end
end Triad.Interlace.Bypass
