-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Plots

/-! The qualification and erasure rules come from a single allocation.
The color of a gap with no allocated slot can be fixed arbitrarily. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

variable {α U : Type} {s t g : ℕ}
def Fits (tag : α → Tag s) (l : Block s) (x y : α) :=
  Triad.key (tag x) l.level=l ∧ Triad.key (tag y) l.level=l ∧
  tag y l.level=up (tag x l.level)
def Accept (tag : α → Tag s) (l : Block s) (v : List α) :=
  ∃ x y, v=[x,y] ∧ Fits tag l x y

theorem Accept.pair {tag : α → Tag s} {l : Block s} {x y : α}
    (p : Accept tag l [x,y]) : Fits tag l x y := by
  obtain ⟨u,v,e,f⟩ := p
  simp only [List.cons.injEq,and_true] at e
  obtain ⟨rfl,rfl⟩ := e
  exact f

theorem Accept.contains {tag : α → Tag s} {l : Block s} {x : α} {v : List α}
    (p : Accept tag l v) (e : x∈v) : Triad.key (tag x) l.level=l := by
  obtain ⟨y,z,rfl,h⟩ := p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact h.1
  exact h.2.1

namespace Plot
variable (P : Plot U g s t) (tag : α → Tag s)
  {r : Patch U s t} {a b : Fin g} {z : Box} {u : U} {l : Block s}
  {k : Fin t} {W V : Gaps α g} {x y : α}

def digit (a : Fin g) (x : α) : Hue :=
  if m : ∃ r, a∈P.raw r then tag x m.choose.2.2.1.level else 0

def test (a : Fin g) (v : List α) : Option ℕ :=
  if h : ∃ r, a∈P.raw r ∧ Accept tag r.2.2.1 v then some (prefixId h.choose.2.2.1) else none

def flags (W : Gaps α g) : Flags g := fun a => P.test tag a (W a)

variable {P tag}
theorem level_of {w : Patch U s t} (p : a∈P.raw r) (q : a∈P.raw w) :
    r.2.2.1.level=w.2.2.1.level :=
  congrArg (fun z => z.2.2.1.level) (P.disjoint _ _ _ p q)

theorem digit_of (p : a∈P.raw r) : P.digit tag a x=tag x r.2.2.1.level := by
  have m : ∃ r, a∈P.raw r := ⟨_,p⟩
  rw [digit,dite_eq_left m,level_of m.choose_spec p]

theorem test_real {v : List α} (e : (P.test tag a v).isSome=true) :
    ∃ r, a∈P.raw r ∧ Accept tag r.2.2.1 v := by
  by_contra h
  rw [test,dite_eq_right h] at e
  contradiction

theorem test_of (p : a∈P.raw r) {v : List α} :
    P.test tag a v=some (prefixId r.2.2.1) ↔ Accept tag r.2.2.1 v := by
  constructor
  · intro t
    obtain ⟨w,h,q⟩ := test_real (P:=P) (tag:=tag) (a:=a) (v:=v) (by rw [t];rfl)
    unfold test at t
    have e : ∃ r, a∈P.raw r ∧ Accept tag r.2.2.1 v := ⟨w,h,q⟩
    rw [dite_eq_left e] at t
    rw [←prefixId_inj (Option.some.inj t)]
    exact e.choose_spec.2
  intro q
  have e : ∃ r, a∈P.raw r ∧ Accept tag r.2.2.1 v := ⟨_,p,q⟩
  have shared : ∃ x, x∈v := by
    obtain ⟨x,y,t,_⟩ := q
    exact ⟨x,by rw [t];simp⟩
  obtain ⟨x,m⟩ := shared
  have k := e.choose_spec.2.contains m
  rw [level_of e.choose_spec.1 p,q.contains m] at k
  rw [test,dite_eq_left e,←k]

theorem test_consistent {v w : List α} (u : x∈v) (l : x∈w)
    (b : (P.test tag a v).isSome=true) (d : (P.test tag a w).isSome=true) :
    P.test tag a v=P.test tag a w := by
  obtain ⟨r,h,q⟩ := test_real b
  obtain ⟨y,p,k⟩ := test_real d
  have e := q.contains u
  rw [level_of h p,k.contains l] at e
  rw [(test_of h).mpr q,(test_of p).mpr k,e]

theorem pick.good (t : P.pick (P.flags tag W) r a) :
    Accept tag r.2.2.1 (W a) := (test_of t.raw).mp t.passes

theorem pick.fit (t : P.pick (P.flags tag W) r a) (e : W a=[x,y]) :
    Fits tag r.2.2.1 x y := Accept.pair (e ▸ t.good)

theorem empty_same (q : W a=[x]) : P.flags tag W=P.flags tag (emptyAt W a) := by
  funext i
  by_cases t : i=a
  · subst i
    simp [flags,test,emptyAt,q,Accept]
  simp [flags,emptyAt,t]

theorem pick.same (p : P.pick (P.flags tag W) r a) (q : Accept tag r.2.2.1 (V a))
    (off : ∀ j, j≠a → V j=W j) : P.flags tag W=P.flags tag V := by
  funext j
  by_cases t : j=a
  · subst j
    exact p.passes.trans ((test_of p.raw).mpr q).symm
  simp only [flags,off _ t]

theorem test_valid {v : List α} (p : (P.test tag a v).isSome=true) :
    ∃ x y, v=[x,y] ∧ P.digit tag a x≠P.digit tag a y := by
  obtain ⟨r,m,x,y,e,_,_,q⟩ := test_real p
  exact ⟨x,y,e,by rw [digit_of m,digit_of m,q];exact ne_up _⟩

theorem selected_real {f : Flags g} (e : P.select f a=true) : (f a).isSome=true := by
  obtain ⟨_,q⟩ := selected e
  rw [q.passes]
  rfl

theorem joined {b : Patch U s t} (h : P.pick (P.flags tag W) r a)
    (o : P.pick (P.flags tag V) b a) (l : x∈W a) (d : x∈V a)
    (off : ∀ j, j≠a → V j=W j) : P.flags tag W=P.flags tag V := by
  have k := h.good.contains l
  rw [level_of h.raw o.raw,o.good.contains d] at k
  exact h.same (by rw [←k];exact o.good) off

variable (P tag)
def rule (L : Labels α) : Gap.Rule α (Fin g) where
  lab := L
  digit := P.digit tag
  order := order g
  all := order_all
  once := order_once g
  test := P.test tag
  select := P.select
  qualified _ _ p := test_valid p
  real _ _ p := selected_real p
  compatible _ _ _ _ t q p r := test_consistent t q p r

variable {P tag} {L : Labels α} {v w : Local α g}

theorem act_flags (e : Act (P.rule tag L) v a w) :
    P.flags tag v.W=P.flags tag w.W ∧ ∃ r, P.pick (P.flags tag v.W) r a := by
  obtain ⟨r,h⟩ := selected (P:=P) (f:=P.flags tag v.W) e.pre
  obtain ⟨b,o⟩ := selected (P:=P) (f:=P.flags tag w.W) e.post
  obtain ⟨x,l,d,off⟩ := e.rot
  exact ⟨joined h o (x:=x) (by rw [l];simp) (by rw [d];simp) off,_,h⟩

end Plot
end
end Barrier.Lift
