-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Quota
import Triad.Moment
import Triad.Seal
import Triad.BillPool

/-! Integrate over the tags last. On atypical orders we use just
the trivial probability bound of one. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

def mix {X : Type} (p : Lottery X) (d : X → Pool β g k) (n : ℕ) :=
  p.bind fun t => (d t).sample n

def risk {X : Type} (p : Lottery X) (d : X → Pool β g k) (F : Fleet α β) (q : ℝ) (D : List α) :=
  p.prob fun t => ¬ (d t).Typical F D q

open Assemble
structure Scale (F : Fleet α β) (a : List α) (o : α) (q C : ℝ) : Prop where
  distinct : a.Nodup
  anchor : o∈a
  size : 2≤a.length
  tracks : F.count≤a.length
  size_tracks : 1≤F.count ∧ F.count^10≤a.length
  population : ∀ i<F.count, F.count^9 ≤ (residents F a i).card*premium
  inhabited : ∀ i<F.count, 0<(residents F a i).card
  decay : 0≤q ∧ q<1
  rate : (a.length:ℝ)^4*q^F.count≤1
  positive : 0≤C
  half : 1≤2*q
  big : ∀ i<F.count, 4≤(residents F a i).card
  ordered : ∀ i<F.count, ∀ j < i, (residents F a i).card ≤ (residents F a j).card

def RootPrice (d : Pool β g a.length) (F : Fleet α β) (a : List α) (o : α) (C : ℝ) :=
  ∀ i<F.count, (d i).erases (residents F a i).card ∧
    (d i).sealedAt (residents F a i).card ∧
    ∀ P∈station F a o i g,
      (a.length:ℝ)*(residents F a i).card*(d i).initial (P.scan F i)≤C*((phase i:ℝ)+1)^4

variable {X : Type} {p : Lottery X} {deal : X → Pool β g a.length}

theorem integrate {b z : ℝ} (p : Lottery X) (d : X → Pool β g k)
    (F : Fleet α β) (D : List α) (q : ℝ) (P : Design β g k → Prop)
    (l : 0≤b) (m : 0≤z)
    (h : ∀ t, (d t).Typical F D q → b*((d t).sample F.count).prob P≤z) :
    b*(mix p d F.count).prob P≤z+b*risk p d F q D := by
  let f (t : X) := ((d t).sample F.count).prob P
  let v (t : X) := flag (¬ (d t).Typical F D q)
  have r (t : X) : b*f t≤z+b*v t := by
    by_cases e : (d t).Typical F D q
    · simp [v,e,flag,f];exact h _ e
    simp [v,e,flag]
    exact (mul_le_of_le_one_right l (((d t).sample _).prob_le P)).trans (le_add_of_nonneg_left m)
  have k := p.mono r
  rw [p.mul,p.add,p.const,p.mul] at k
  exact k

theorem integrate_payment {b z : ℝ} (p : Lottery X) (d : X → Pool β g k)
    (F : Fleet α β) (D : List α) (q : ℝ) (i : ℕ) (P : Point α g)
    (l : 0≤b) (m : 0≤z)
    (h : ∀ t, (d t).Typical F D q →
      b*((d t).sample F.count).avg (billed F i P (passes F i P D))≤z) :
    b*(mix p d F.count).avg (billed F i P (passes F i P D))≤z+((i:ℝ)+2)*b*risk p d F q D := by
  let f (t : X) := ((d t).sample F.count).avg (billed F i P (passes F i P D))
  let v (t : X) := flag (¬ (d t).Typical F D q)
  have r (t : X) : b*f t≤z+((i:ℝ)+2)*b*v t := by
    by_cases e : (d t).Typical F D q
    · simp [v,e,flag,f]
      exact h _ e
    simp [v,e,flag]
    have w : f t ≤ (i:ℝ)+2 := by
      apply Lottery.le
      intro u
      exact (mul_le_of_le_one_right (paid_nonneg u) (flag_le _)).trans (paid_bound u)
    exact (mul_le_mul_of_nonneg_left w l).trans (by linarith)
  have c := p.mono r
  rw [p.mul,p.add,p.const,p.mul] at c
  exact c

theorem integrate_fault (h : Scale F a o q C) (u : ∀ t, RootPrice (deal t) F a o C) (D : List α) :
    (F.count:ℝ)^9*(mix p deal F.count).prob (fun z => Fault F a o z.B D) ≤ premium*risk p deal F q D := by
  let f t := ((deal t).sample F.count).prob (fun z => Fault F a o z.B D)
  have bound (t : X) : (F.count:ℝ)^9*f t ≤ premium*flag (¬ (deal t).Typical F D q) := by
    by_cases v : (deal t).Typical F D q
    · simp [f,v.blocked,flag,v]
    rw [flag,ite_eq_left v]
    have b := blocked_price (D:=D) (a:=a) (o:=o) (d:=deal t) (N:=F.count^9)
      (K:=premium) (fun i l => ⟨_,(h.population i l).trans (Nat.mul_comm _ _).le,(u t i l).2.1⟩)
    simpa only [Nat.cast_pow,mul_one] using b
  have v := p.mono bound
  rw [p.mul,p.mul] at v
  exact v

theorem averaged (h : Scale F a o q C) (u : ∀ t, RootPrice (deal t) F a o C)
    (b : (a.length:ℝ)^4*(∑ D∈orders a o, risk p deal F q D)≤(F.count:ℝ)^9*(faultCap*(volume a.length:ℝ))) :
    Odds F a o (mix p deal F.count) q C (risk p deal F q) := by
  have t := h.decay.1
  have y := h.positive
  refine ⟨h.distinct,h.anchor,h.size,h.tracks,h.size_tracks,h.inhabited,h.decay,h.rate,h.positive,
    fun _ _ => p.prob_pos _,b,?_,?_,?_⟩
  · intro D _
    simpa only [one_mul] using integrate (b:=1) p deal F D q (fun z => ¬ Wins F z.R D)
      zero_le_one (by positivity : 0≤q^F.count)
      (fun _ s => by rw [one_mul];exact s.miss)
  · intro D _
    exact integrate_fault h u D
  intro i e P m j _
  rw [mul_assoc ((i:ℝ)+2) (a.length:ℝ) _]
  apply integrate_payment _ _ _ _ _ _ _ (by positivity) (by positivity)
  intro x s
  obtain ⟨A,W,t,z,f,_⟩ := s
  rw [t]
  have low (j : ℕ) (l : j < i) : (deal x j).erases (residents F a i).card :=
    (u x j (l.trans e)).1.mono (h.ordered i e _ l)
  have d := Pool.weighted f z e P h.half (h.big i e) low
    ((mem_station.mp m).active h.distinct)
  apply le_trans (mul_le_mul_of_nonneg_left d (by positivity))
  have r := mul_le_mul_of_nonneg_right ((u x _ e).2.2 _ m) (by positivity : 0≤q^i)
  linarith only [r]

end
end Barrier.Lift
