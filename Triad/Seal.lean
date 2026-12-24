import Triad.TypicalOrder

namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α Z : Type} {β : ℕ→Type} {g k i j N : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {d : Pool β g k}

def Deal.sealedAt {α : Type} (x : Deal α g k) (N : ℕ) :=
  ∀ s L, (N:ℝ)*x.p.prob (fun u => ∃ v, (x.guide u v).blocked s L) ≤ 1

theorem Deal.sealedAt.mono {x : Deal α g k} {M : ℕ} (h : x.sealedAt N) (e : M ≤ N) : x.sealedAt M :=
  fun s L => (mul_le_mul_of_nonneg_right (by exact_mod_cast e : (M:ℝ)≤N) (x.p.prob_pos _)).trans (h s L)

theorem draw_at {A : ℕ → Type} (p : (i : ℕ) → Lottery (A i))
    (E : A i → Prop) (u : i<N) :
    (Lottery.draws p N).prob (fun a => E (a i)) = (p i).prob E := by
  simpa only [prod_const_one,one_mul,Lottery.const,Lottery.prob] using
    Lottery.together p (fun _ _ => (1:ℝ)) (fun v => flag (E v)) u

theorem blocked_price {K : ℕ} (h : ∀ i<F.count, ∃ M, N≤K*M ∧ (d i).sealedAt M) :
    (N:ℝ)*(d.sample F.count).prob (fun z => Fault F a o z.B D) ≤ K := by
  by_cases pos : ∃ z : Design β g k, Fault F a o z.B D
  swap
  · have no : ∀ z : Design β g k, ¬ Fault F a o z.B D := not_exists.mp pos
    simp only [Lottery.prob,flag,ite_eq_right (no _),Lottery.const,mul_zero,Nat.cast_nonneg]
  obtain ⟨z,i,u,P,p,r⟩ := pos
  let E (v : (d i).A) := ∃ w, ((d i).guide v w).blocked (P.scan F i) (F.load i P.W)
  have covers (x : d.First) (y : d.Second) (t : Fault F a o (d.make x y).B D) : E (x i) := by
    obtain ⟨j,l,Q,m,q⟩ := t
    obtain ⟨d1,d2⟩ := at_zero (mem_station.mp (mem_filter.mp p).1)
      (mem_station.mp (mem_filter.mp m).1) (r.trans q.symm)
    subst j
    subst Q
    exact ⟨y i,(mem_filter.mp m).2⟩
  let dx := Lottery.draws (fun i => (d i).p) F.count
  let dy := Lottery.draws (fun i => (d i).r) F.count
  have bound : (d.sample F.count).prob (fun z => Fault F a o z.B D) ≤ (d i).p.prob E := by
    rw [←draw_at (fun i => (d i).p) E u]
    change dx.avg (fun x => dy.avg (fun y => flag (Fault F a o (d.make x y).B D))) ≤ _
    exact dx.mono fun x => dy.le fun y => flag_mono (covers x y)
  obtain ⟨M,price,rare⟩ := h i u
  have cmp : (N:ℝ)≤(K:ℝ)*M := by exact_mod_cast price
  refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right cmp ((d i).p.prob_pos E)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (rare _ _) (Nat.cast_nonneg K)).trans (mul_one _).le

end
end Barrier.Lift
