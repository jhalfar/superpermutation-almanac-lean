import Triad.PoolPriority
import Triad.Soft

-- Charge erasures against the residue at the stationary word.
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j N : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

def Deal.blank (e : Deal α g k) (U : Gaps α g) (u : Fin g) (x : e.A) :=
  ((e.guide x e.r.defaultOf).check.corrected U) u=0

def Deal.erases (e : Deal α g k) (N : ℕ) :=
  ∀ (U : Gaps α g) (u : Fin g), (N:ℝ)*(population U u:ℝ)*e.p.prob (e.blank U u)≤1

theorem Deal.erases.mono {e : Deal α g k} (h : e.erases N) (l : i≤N) : e.erases i := by
  intro U u
  refine le_trans ?_ (h U u)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)) (e.p.prob_pos _)

theorem Point.Sound.active (h : P.Sound F a o i) (n : a.Nodup) :
    (activeGaps F i P.W).card ≤ (residents F a i).card := by
  have nd : (word P.A P.W).Nodup := (List.nodup_cons.mp (h.perm.nodup_iff.mpr n)).2
  have pick (u : Fin g) : ∃ x : α, u∈activeGaps F i P.W → x∈P.W u ∧ F.belongs i x=true := by
    by_cases b : u∈activeGaps F i P.W
    · have y := (mem_filter.mp b).2
      rw [Policy.occupancy,F.size,population,project] at y
      obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos y)
      exact ⟨x,fun _ => List.mem_filter.mp m⟩
    exact ⟨P.x,fun e => (b e).elim⟩
  choose x f using pick
  have b (u : Fin g) (p : u∈activeGaps F i P.W) : x u∈band P.A P.W u :=
    List.mem_cons_of_mem _ (f _ p).1
  apply card_le_card_of_injOn x
  · intro u m
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,(f _ m).2⟩)
    exact h.perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,order_all _,b u m⟩))
  intro u m v l e
  exact Gap.gap_unique nd (order_all _) (order_all _) (b u m) (e.symm ▸ b v l)

namespace Pool

theorem weighted_gap (h : d.Fair F W q) (p : Clean F.anchor A W) (l : i<F.count) (P : Point α g)
    (half : 1≤2*q) (big : 4≤N) (small : ∀ j < i, (d j).erases N) (u : Fin g) :
    (N:ℝ)*(priorLoad F i P.W u:ℝ)*(d.sample F.count).prob (fun z => cleared F z.R.toContest i P.W u ∧ passes F i P (word A W) z) ≤
      4*q^i*(d i).initial (P.scan F i) := by
  obtain ⟨r⟩ := suppression h (some i)
  apply r.charged (fun j => (d j).blank (F.data P.W j) u) l
    (fun j => Policy.occupancy (F.data P.W) j u) big half
    (fun j m => small j m _ u)
    (P:=fun x y => cleared F (d.make x y).R.toContest i P.W u ∧ passes F i P (word A W) (d.make x y))
    (fun t v => ((d i).guide t v).launch (P.scan F i))
  intro x y e
  refine ⟨?_,e.2.1⟩
  intro j m
  refine ⟨first_fail p l x y e.2.2 _ m,?_⟩
  have w := e.1 _ m
  change ((d j).guide (x j) (y j)).check.corrected (F.data P.W j) u=0 at w
  rw [(d j).fixed (x j) (y j) (d j).r.defaultOf] at w
  exact w


theorem price_sum (F : Fleet α β) (i : ℕ) (P : Point α g) (μ : Lottery (Design β g k))
    (H : Design β g k → Prop) :
    μ.avg (billed F i P H) =
      (∑ u∈activeGaps F i P.W, (priorLoad F i P.W u:ℝ)*μ.prob (fun z => cleared F z.R.toContest i P.W u ∧ H z))+2*μ.prob H := by
  let f (u : Fin g) (z : Design β g k) :=
    (priorLoad F i P.W u:ℝ)*flag (cleared F z.R.toContest i P.W u ∧ H z)
  have e (z : Design β g k) :
      billed F i P H z=(∑ u∈activeGaps F i P.W, f u z)+2*flag (H z) := by
    unfold billed paid penalty
    rw [add_mul,Nat.cast_sum,sum_filter,sum_mul]
    apply congrArg (· + 2*flag (H z))
    apply sum_congr rfl
    intro u _
    unfold f
    rw [flag_and]
    by_cases b : cleared F z.R.toContest i P.W u
    · simp [b,flag]
    simp [b,flag]
  rw [μ.congr e,μ.add,μ.sum (activeGaps F i P.W) f,μ.mul]
  simp only [f,Lottery.prob,μ.mul]

theorem weighted (h : d.Fair F W q) (p : Clean F.anchor A W) (l : i<F.count) (P : Point α g)
    (half : 1≤2*q) (big : 4≤N) (small : ∀ j < i, (d j).erases N)
    (few : (activeGaps F i P.W).card ≤ N) :
    (d.sample F.count).avg (billed F i P (passes F i P (word A W))) ≤
      6*q^i*(d i).initial (P.scan F i) := by
  let T := (d i).initial (P.scan F i)
  have ps : 0≤T := (d i).p.nonneg (fun _ => (d i).r.prob_pos _)
  have q0 : 0≤q := by linarith
  have n0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have t := sum_le_sum (s:=activeGaps F i P.W) (fun u _ => weighted_gap h p l P half big small u)
  rw [sum_const,nsmul_eq_mul] at t
  have v := le_trans t (mul_le_mul_of_nonneg_right (by exact_mod_cast few)
    (by change 0≤4*q^i*T;positivity) : _≤(N:ℝ)*(4*q^i*T))
  simp only [mul_assoc (N:ℝ),← mul_sum] at v
  have y := le_of_mul_le_mul_left v n0
  rw [price_sum]
  unfold T at y
  linarith only [y,priority h p l P]

end Pool
end
end Barrier.Lift
