-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Moment
import Triad.Quota
import Triad.FaultInjection
import Triad.FiniteLaw

/-! Local probabilistic hypotheses for one order and one
stationary deletion. All types here are finite or can be sampled
by a finite lottery. -/
namespace Barrier.Lift
noncomputable section
open Finset Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m c : ℕ}
  {F : Fleet α β} {P : Point α g} {R : Relays β g} {B : Catalogue β g}
  {q C : ℝ} {w : List α → ℝ}

structure Design (β : ℕ → Type) (g k : ℕ) where
  R : Relays β g
  B : Catalogue β g
  regular : B.Regular R k
  disjoint : DisjointRuns R

def passes (F : Fleet α β) (i : ℕ) (P : Point α g) (D : List α)
    (z : Design β g m) := Started F z.B i P ∧ Leads F z.R D i

def spent (F : Fleet α β) (a : List α) (o : α) (z : Design β g m) :=
  (losses F z.R a o).card+a.length*totalFaults F a o z.B
def weight (F : Fleet α β) (a : List α) (o : α) (z : Design β g m) :=
  totalSweeps F z.R a o z.B

def paid (F : Fleet α β) (i : ℕ) (P : Point α g) (z : Design β g m) :=
  (penalty F z.R.toContest i P.W:ℝ)+2

theorem paid_nonneg (z : Design β g m) : 0≤paid F i P z := by
  unfold paid
  positivity

theorem paid_bound (z : Design β g m) : paid F i P z ≤ (i:ℝ)+2 := by
  exact add_le_add_left (by exact_mod_cast penalty_le F z.R.toContest i P.W) _

def billed (F : Fleet α β) (i : ℕ) (P : Point α g)
    (test : Design β g m → Prop) (z : Design β g m) := paid F i P z*flag (test z)

structure Odds (F : Fleet α β) (a : List α) (o : α)
    (p : Lottery (Design β g a.length)) (q C : ℝ) (w : List α → ℝ) : Prop where
  distinct : a.Nodup
  anchor : o∈a
  size : 2≤a.length
  tracks : F.count≤a.length
  size_tracks : 1≤F.count ∧ F.count^10≤a.length
  inhabited : ∀ i<F.count, 0<(residents F a i).card
  decay : 0≤q ∧ q<1
  rate : (a.length:ℝ)^4*q^F.count≤1
  positive : 0≤C
  harmless : ∀ D∈orders a o, 0≤w D
  budget : (a.length:ℝ)^4*(∑ D∈orders a o, w D)≤(F.count:ℝ)^9*(faultCap*(volume a.length:ℝ))
  none : ∀ D∈orders a o, p.prob (fun z => ¬ Wins F z.R D)≤q^F.count+w D
  stalled : ∀ D∈orders a o, (F.count:ℝ)^9*p.prob (fun z => Fault F a o z.B D)≤premium*w D
  root : ∀ i<F.count, ∀ P∈station F a o i g, ∀ m<a.length-1,
    (a.length:ℝ)*(residents F a i).card*p.avg (billed F i P (passes F i P (expand P m))) ≤
    6*C*((phase i:ℝ)+1)^4*q^i+((i:ℝ)+2)*(a.length:ℝ)*(residents F a i).card*w (expand P m)

namespace Odds
variable {p : Lottery (Design β g a.length)} (h : Odds F a o p q C w)
include h

theorem no_winner : p.avg (fun z => ((losses F z.R a o).card:ℝ)) ≤
    (volume a.length:ℝ)*q^F.count+∑ D∈orders a o, w D := by
  rw [losses_eq]
  have s := sum_le_sum h.none
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,orders_card h.distinct h.anchor] at s
  exact s
where
  losses_eq : p.avg (fun z => ((losses F z.R a o).card:ℝ))=
      ∑ D∈orders a o, p.prob (fun z => ¬ Wins F z.R D) :=
    by simp only [losses,count_flags,Lottery.prob]; exact p.sum _ _

theorem no_exit : (F.count:ℝ)^9*p.avg (fun z => (totalFaults F a o z.B:ℝ)) ≤ premium*∑ D∈orders a o, w D := by
  refine le_trans (mul_le_mul_of_nonneg_left (p.mono (g:=fun z => (((orders a o).filter (Fault F a o z.B)).card:ℝ))
    (fun z => by exact_mod_cast fault_bound h.anchor F z.B)) (by positivity)) ?_
  rw [p.count (orders a o) (fun D z => Fault F a o z.B D),mul_sum,mul_sum]
  exact sum_le_sum h.stalled

theorem rare : (a.length:ℝ)^3*p.avg (fun z => (spent F a o z:ℝ)) ≤
    (2+(premium:ℝ))*faultCap*(volume a.length:ℝ) := by
  simp only [spent,Nat.cast_add,Nat.cast_mul,p.add,p.mul]
  exact split_bill (by exact_mod_cast (show 1≤a.length from le_trans (by decide) h.size))
    (by exact_mod_cast h.size_tracks.1) (by exact_mod_cast h.size_tracks.2)
    (Nat.cast_nonneg _) h.budget h.rate h.no_winner h.no_exit

end Odds
end
end Barrier.Lift
