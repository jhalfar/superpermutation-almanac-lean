import Mosaic.Bridge

namespace Triad.Interlace.Bypass
noncomputable section
open scoped Classical
open Finset
variable {s : ℕ} {I B C : Type} {x y z a : Arc s 1} {c d e : Color}
variable {P : Pack s 1 I B C} {i j : B} {u v : Stage} {f g : Pad → Color}

abbrev Film (I : Type) := I ⊕ Pad → Color

def atPad (P : Pack s 1 I B C) (i : B) (x : Arc s 1) (g : Pad → Color) : Film I :=
  Sum.elim (P.put (i,x)) g

theorem atPad_eq : atPad P i x f = atPad P j y g ↔ i=j ∧ x=y ∧ f=g := by
  constructor
  · intro h
    have q : P.put (i,x) = P.put (j,y) := funext fun l => congrFun h (.inl l)
    have z := Prod.mk.inj (P.put.injective q)
    exact ⟨z.1,z.2,funext fun l => congrFun h (.inr l)⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem atPad_turn : Turn (atPad P i x f) c (atPad P j y g) ↔
    (Turn (P.put (i,x)) c (P.put (j,y)) ∧ f=g) ∨ (i=j ∧ x=y ∧ Turn f c g) := by
  constructor
  · rintro ⟨l|l,h,m,n⟩
    · exact Or.inl ⟨⟨l,h,m,fun k d => n (.inl k) (fun u => d (Sum.inl.inj u))⟩,funext fun k => n (.inr k) (by simp)⟩
    have q : P.put (i,x) = P.put (j,y) := funext fun k => n (.inl k) (by simp)
    have z := Prod.mk.inj (P.put.injective q)
    exact Or.inr ⟨z.1,z.2,⟨l,h,m,fun k d => n (.inr k) (fun u => d (Sum.inr.inj u))⟩⟩
  rintro (⟨⟨k,h,m,n⟩,rfl⟩|⟨rfl,rfl,⟨k,h,m,n⟩⟩)
  · refine ⟨.inl k,h,m,?_⟩
    rintro (l|l) d
    · exact n l (fun e => d (congrArg Sum.inl e))
    rfl
  refine ⟨.inr k,h,m,?_⟩
  rintro (l|l) d
  · rfl
  exact n l (fun e => d (congrArg Sum.inr e))

theorem local_turn : Turn (atPad P i x f) c (atPad P i y g) ↔
    (x.forward c y ∧ f=g) ∨ (x=y ∧ Turn f c g) := by
  rw [atPad_turn,and_iff_right rfl]
  exact or_congr (and_congr_left fun _ => ⟨fun t => (P.read rfl t).2,P.write⟩) Iff.rfl

section
variable [Fintype I]

def shade (P : Pack s 1 I B C) (i : B) (x : Arc s 1) := ∑ k, P.put (i,x) k

def light (P : Pack s 1 I B C) (i : B) (x : Arc s 1) (c : Color) (u : Stage) :=
  glyph (shade P i x) c u.1 u.2

def film (P : Pack s 1 I B C) (i : B) (p : Bridge x c) (u : Stage) :=
  atPad P i (p.point u.1) (light P i x c u)

def plain (P : Pack s 1 I B C) (i : B) (x : Arc s 1) := atPad P i x clear

omit [Fintype I] in
theorem plain_eq : plain P i x = plain P j y ↔ i=j ∧ x=y := by
  simp [plain,atPad_eq]

omit [Fintype I] in
theorem plain_turn : Turn (plain P i x) c (plain P i y) ↔ x.forward c y := by
  have n : ¬Turn clear c clear := fun t => turn_ne t rfl
  simp [plain,local_turn,n]

variable {p : Bridge x c} {q : Bridge x d}

@[simp] theorem film_start (P : Pack s 1 I B C) (i : B) (p : Bridge x c) :
    film P i p (0,0) = plain P i p.left := by
  simp [film,light,plain,first]

@[simp] theorem film_end (P : Pack s 1 I B C) (i : B) (p : Bridge x c) :
    film P i p (2,3) = plain P i p.right := by
  simp [film,light,plain,last]

theorem film_ne (a : openStage u) : film P i p u ≠ plain P j y := by
  intro t
  exact ((base_iff _ _ _).mpr a) (atPad_eq.mp t).2.2

theorem film_eq (h : film P i p u = film P i q v) : c=d ∧ u=v := by
  obtain ⟨_,m,f⟩ := atPad_eq.mp h
  obtain ⟨a,b⟩ := p.agree q m
  have l : c=d := by
    rcases b with b|b
    · have r : oneApart (light P i x c u) (light P i x d v) := ⟨(0,0),fun k _ => congrFun f k⟩
      unfold light at r
      rw [b] at r
      exact (middle r).2
    exact b
  subst d
  exact ⟨rfl,same_height a f⟩

theorem film_label (h : Turn (film P i p u) e (film P i q v)) : c=d := by
  rcases local_turn.mp h with ⟨m,f⟩|⟨m,f⟩
  · have a : oneApart (light P i x c u) (light P i x d v) := ⟨(0,0),fun k _ => congrFun f k⟩
    unfold light at a
    rcases p.passes q m with ⟨_,t,_⟩|⟨t,_⟩
    · rw [t] at a
      exact (middle (apart_symm a)).2.symm
    rw [t] at a
    exact (middle a).2
  rcases (p.agree q m).2 with t|t
  · have a := turn_apart f
    unfold light at a
    rw [t] at a
    exact (middle a).2
  exact t

theorem with_stage : Turn (film P i p u) e (film P i p v) ↔
    number v=number u+1 ∧ e=carries c u.1 u.2 := by
  rw [film,film,local_turn]
  constructor
  · rintro (⟨m,f⟩|⟨m,f⟩)
    · rcases p.passes p m with ⟨a,b,t⟩|⟨a,b,t⟩
      · obtain ⟨q,_,r⟩ := level_gap (i:=u) (j:=v) (by rw [a,b];decide) f
        rw [q,a]
        exact ⟨r,t.trans (emit c).2.1.symm⟩
      obtain ⟨q,_,r⟩ := level_gap (i:=u) (j:=v) (by rw [a,b];decide) f
      rw [q,a]
      exact ⟨r,t.trans (emit c).2.2.2.1.symm⟩
    have a := (p.agree p m).1
    unfold light at f
    rw [← a] at f
    obtain ⟨t,r⟩ := tick_iff.mp f
    exact ⟨by unfold number;rw [← a,t];omega,r⟩
  rintro ⟨m,rfl⟩
  rcases next_stage m with ⟨a,l⟩|⟨a,l,r⟩
  · right
    unfold light
    rw [← a]
    exact ⟨rfl,tick _ _ _ l⟩
  left
  have t := (by decide : ∀ i j : Color, i.val+1=j.val → (i=0 ∧ j=1) ∨ (i=1 ∧ j=2)) u.1 v.1 a
  unfold light
  rw [l,r,join]
  rcases t with ⟨aa,bb⟩|⟨aa,bb⟩
  · rw [aa,bb,(emit c).2.1]
    exact ⟨p.enter,rfl⟩
  rw [aa,bb,(emit c).2.2.2.1]
  exact ⟨p.leave,rfl⟩

theorem turn_on_path (a : Turn (film P i p u) e (film P i q v)) :
    c=d ∧ number v=number u+1 ∧ e=carries c u.1 u.2 := by
  obtain rfl := film_label a
  obtain rfl := Subsingleton.elim p q
  exact ⟨rfl,with_stage.mp a⟩

theorem plain_in (a : openStage u) (h : Turn (plain P i y) e (film P i p u)) :
    y=p.left ∧ u=(0,1) ∧ e=down c := by
  rcases local_turn.mp h with ⟨_,f⟩|⟨m,f⟩
  · exact (((base_iff _ _ _).mpr a) f.symm).elim
  have t := touch_clear a (turn_apart f)
  rcases t with rfl|rfl
  · have r : y=p.left := m
    rw [r,← film_start P i p] at h
    exact ⟨r,rfl,(with_stage.mp h).2.trans (emit c).1⟩
  have r : y=p.right := m
  rw [r,← film_end P i p] at h
  have t := (with_stage.mp h).1
  exact ((by decide : number (2,2)≠number (2,3)+1) t).elim

theorem plain_out (a : openStage u) (h : Turn (film P i p u) e (plain P i y)) :
    y=p.right ∧ u=(2,2) ∧ up e=up c := by
  rcases local_turn.mp h with ⟨_,f⟩|⟨m,f⟩
  · exact (((base_iff _ _ _).mpr a) f).elim
  have t := touch_clear a (apart_symm (turn_apart f))
  rcases t with rfl|rfl
  · have r : y=p.left := m.symm
    rw [r,← film_start P i p] at h
    have t := (with_stage.mp h).1
    exact ((by decide : number (0,0)≠number (0,1)+1) t).elim
  have r : y=p.right := m.symm
  rw [r,← film_end P i p] at h
  obtain ⟨l,w⟩ := with_stage.mp h
  exact ⟨r,rfl,(congrArg up w).trans ((next_carry l).symm.trans (emit c).2.2.2.2.2)⟩

end
end
end Triad.Interlace.Bypass
