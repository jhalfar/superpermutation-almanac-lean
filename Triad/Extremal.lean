import Triad.Optimal
import Triad.Chronological
import Triad.Harmonic

/-! A rule attaining the largest possible domain in chronological order. -/
namespace OrderedTurn
open Triad Barrier
open scoped Classical
noncomputable section

variable {t : ℕ} {u w v : Tape t} {a c : Color} {i j : Fin t}

def play (w : Tape t) (c : Color) (i : Fin t) :=
  Right (flipTape w) (opp c) i

def landing (v : Tape t) (c : Color) (i : Fin t) :=
  Left (flipTape v) (opp c) i

theorem unopp (e : opp c = opp a) : c=a := by
  simpa using congrArg opp e

theorem reflected_tally (h : ℕ) (w : Tape t) (a : Color) :
    tally (flipTape w) h (opp a) = tally w h a := by
  have f (i : Fin t) : bit (flipTape w i) (opp a) = bit (w i) a := by
    simp only [bit,flipTape,show opp (w i) = opp a ↔ w i = a from ⟨unopp,congrArg opp⟩]
  simp only [tally,f]

theorem reflected_hit (h : ℕ) (w : Tape t) (c : Color) :
    Hit (flipTape w) (opp c) h ↔ Hit w c h := by
  have f (a : Color) : bit (opp c) (opp a) = bit c a := by
    simp only [bit,show opp c = opp a ↔ c = a from ⟨unopp,congrArg opp⟩]
  constructor
  · intro p a b
    simpa only [reflected_tally,f] using p (opp a) (opp b)
  intro p a b
  have e (q : Color) : tally (flipTape w) h (opp (opp q)) - bit (opp c) (opp (opp q)) = tally w h (opp q) - bit c (opp q) := by
    rw [reflected_tally,f]
  have z := (e a).trans ((p _ _).trans (e b).symm)
  simpa only [opp_opp] using z

theorem plays (w : Tape t) (c : Color) : (∃ i, play w c i) ↔ ∃ h, Hit w c h := by
  unfold play
  rw [right_exists]
  exact exists_congr fun h => reflected_hit h w c

theorem lands (e : Switch w v c i) : play w c i ↔ landing v (up c) i := by
  have z : Switch (flipTape v) (flipTape w) (opp (up c)) i := by
    refine ⟨congrArg opp e.2.1,?_,fun a h => congrArg opp (e.2.2 _ h).symm⟩
    exact (congrArg opp e.1).trans (reflected c)
  unfold play landing
  rw [z.chosen,← reflected]

theorem live (l : landing v c i) : ∃ j, play v c j :=
  right_exists.mpr (left_exists.mp ⟨_,l⟩)

theorem prior (p : play w c i) (e : Switch w v c j) (b : i.val < j.val) :
    ∃ u k, play u c k ∧ Switch u v c k ∧ k.val < j.val := by
  have z : Switch (flipTape v) (flipTape w) (opp (up c)) j := by
    refine ⟨congrArg opp e.2.1,?_,fun a h => congrArg opp (e.2.2 _ h).symm⟩
    exact (congrArg opp e.1).trans (reflected c)
  unfold play at p
  rw [reflected c] at p
  obtain ⟨k,q,a⟩ := no_block z p b
  have y : Switch (Function.update v k c) v c k := by
    exact ⟨Function.update_self _ _ _,unopp q.color,fun m ne => Function.update_of_ne ne _ _⟩
  exact ⟨_,k,(lands y).mpr q,y,a⟩

def Link (x y : State t) : Prop :=
  (∃ i, play x.1 x.2 i ∧ Switch x.1 y.1 x.2 i ∧ y.2=up x.2) ∨
    (¬ ∃ i, play x.1 x.2 i) ∧ y=x

theorem play_color (p : play w c i) : w i = c :=
  unopp p.color

theorem total (x : State t) : ∃ y, Link x y := by
  by_cases a : ∃ i, play x.1 x.2 i
  · obtain ⟨j,l⟩ := a
    obtain ⟨z,h⟩ := switch_at _ _ (play_color l)
    exact ⟨(z,up x.2),Or.inl ⟨j,l,h,rfl⟩⟩
  exact ⟨x,Or.inr ⟨a,rfl⟩⟩

theorem link_landing {x y : State t} (e : Link x y) (p : play x.1 x.2 i) :
    Switch x.1 y.1 x.2 i ∧ y.2 = up x.2 := by
  rcases e with ⟨j,b,f,g⟩ | ⟨a,_⟩
  · exact (Right.unique b p) ▸ (show Switch x.1 y.1 x.2 j ∧ y.2 = up x.2 from ⟨f,g⟩)
  exact (a ⟨i,p⟩).elim

theorem incoming_eq {x y z : State t} (f : Link x z) (g : Link y z)
    (p : play x.1 x.2 i) : x=y := by
  obtain ⟨l,r⟩ := link_landing f p
  have v : landing z.1 z.2 i := by
    rw [r]
    exact (lands l).mp p
  rcases g with ⟨j,a,b,s⟩ | ⟨n,u⟩
  · have eq : x.2=y.2 := by
      simpa only [down_up] using congrArg down (r.symm.trans s)
    have h : landing z.1 z.2 j := by
      rw [s]
      exact (lands b).mp a
    have ij : i=j := Left.unique v h
    subst j
    refine Prod.ext (funext fun k => ?_) eq
    by_cases ki : k=i
    · rw [ki,l.1,b.1,eq]
    exact (l.2.2 _ ki).trans (b.2.2 _ ki).symm
  exact (n (u ▸ live v)).elim

theorem link_inj {x y z : State t} (f : Link x z) (g : Link y z) : x=y := by
  by_cases p : ∃ i, play x.1 x.2 i
  · obtain ⟨i,p⟩ := p
    exact incoming_eq f g p
  by_cases q : ∃ j, play y.1 y.2 j
  · obtain ⟨j,q⟩ := q
    exact (incoming_eq g f q).symm
  have e {w : State t} (s : Link w z) (u : ¬∃ i,play w.1 w.2 i) : z=w := by
    rcases s with ⟨j,b,_,_⟩ | ⟨_,a⟩
    · exact (u ⟨j,b⟩).elim
    exact a
  exact (e f p).symm.trans (e g q)

def go (x : State t) : State t := Classical.choose (total x)

theorem step (x : State t) : Link x (go x) := Classical.choose_spec (total x)

theorem go_injective {x y : State t} (p : go x = go y) : x=y := by
  apply link_inj (step x)
  rw [p]
  exact step y

theorem advance_go (p : play w c i) : ∃ v, Switch w v c i ∧ go (w,c) = (v,up c) := by
  obtain ⟨e,f⟩ := link_landing (step (w,c)) p
  exact ⟨_,e,Prod.ext rfl f⟩

theorem fixed (p : ¬∃ i, play w c i) : go (w,c) = (w,c) := by
  rcases step (w,c) with ⟨i,a,_,_⟩ | ⟨_,b⟩
  · exact (p ⟨i,a⟩).elim
  exact b

def pantone (t : ℕ) : Rule t where
  play := play
  step := go
  inj := fun _ _ e => go_injective e
  edge := advance_go
  idle := fixed
  earlier := prior

def waiting (r : Rule t) (c : Color) : Finset (Tape t) :=
  Finset.univ.filter (fun w => ¬ ∃ i, r.play w c i)

theorem best (c : Color) : waiting (pantone t) c = missed t c := by
  ext w
  simp only [waiting,Finset.mem_filter,Finset.mem_univ,true_and,missed_iff,left_exists]
  exact not_congr (plays _ _)

theorem dominates (r : Rule t) (c : Color) : waiting (pantone t) c ⊆ waiting r c := by
  rw [best]
  intro w h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,excluded h⟩

theorem minimum (r : Rule t) (c : Color) : 3/(Walk.harm ((t+2)/3)+6) ≤
    ((waiting r c).card:ℝ)/3^t := by
  have b := dominates r c
  rw [best] at b
  refine (harmonic_bounds t c).1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Finset.card_le_card b

end
end OrderedTurn

#print axioms OrderedTurn.pantone

#print axioms OrderedTurn.best

#print axioms OrderedTurn.dominates

#print axioms OrderedTurn.minimum
