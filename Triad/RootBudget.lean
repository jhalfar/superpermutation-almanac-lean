-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Retained

/-! Deterministic domination by events on individual rooted
stationary orders, before any probabilities are taken. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

def totalFaults (F : Fleet α β) (a : List α) (o : α) (B : Catalogue β g) :=
  ∑ i∈range F.count, (failed F a o B i).card
def totalSweeps (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (B : Catalogue β g) :=
  ∑ i∈range F.count, ∑ P∈picked F R a o B i, (penalty F R.toContest i P.W+2)

namespace Roster
variable (h : Roster F R a o B L)
include h

theorem faults : countEnds L≤totalFaults F a o B := by
  apply le_trans _ (card_biUnion_le (s:=range F.count) (t:=failed F a o B))
  unfold countEnds Paths.excess
  apply card_le_card
  intro P p
  obtain ⟨q,r⟩ := mem_sdiff.mp p
  obtain ⟨E,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp q)
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (h.track m),h.failed_stop m
    (fun w => r (List.mem_toFinset.mpr w))⟩

theorem class_bound (i : ℕ) :
    (L.toFinset.filter (fun E => E.track=i)).card≤(picked F R a o B i).card := by
  refine card_le_card_of_injOn Edge.s ?_ ?_
  · intro E e
    obtain ⟨u,rfl⟩ := mem_filter.mp e
    exact h.picked_start (List.mem_toFinset.mp u)
  intro E e Y y w
  exact Edge.valid.start h.regular h.nodup
    (h.get (List.mem_toFinset.mp (mem_filter.mp e).1))
    (h.get (List.mem_toFinset.mp (mem_filter.mp y).1)) w

theorem sweeps : weight F R L≤totalSweeps F R a o B := by
  have t : ∀ E∈L.toFinset, E.track∈range F.count :=
    fun _ e => mem_range.mpr (h.track (List.mem_toFinset.mp e))
  unfold weight totalSweeps
  rw [← List.sum_toFinset _ h.once,← sum_fiberwise_of_maps_to t]
  apply sum_le_sum
  intro i _
  let S := L.toFinset.filter (fun E => E.track=i)
  have f : S.image Edge.s ⊆ picked F R a o B i := by
    intro P p
    obtain ⟨E,u,rfl⟩ := mem_image.mp p
    obtain ⟨e,rfl⟩ := mem_filter.mp u
    exact h.picked_start (List.mem_toFinset.mp e)
  have v : Set.InjOn Edge.s (↑S : Set (Edge α g)) := by
    intro E e Y y w
    exact Edge.valid.start h.regular h.nodup
      (h.get (List.mem_toFinset.mp (mem_filter.mp e).1))
      (h.get (List.mem_toFinset.mp (mem_filter.mp y).1)) w
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg f (by intros;omega))
  rw [sum_image v]
  exact le_of_eq (sum_congr rfl fun E e => by rw [(mem_filter.mp e).2])
end Roster

theorem Catalogue.Regular.report (n : a.Nodup) (e : o∈a) (h : B.Regular R a.length)
    (d : DisjointRuns R)
    (rare : a.length^3*((losses F R a o).card+a.length*totalFaults F a o B) ≤ c*volume a.length)
    (first : a.length^2*totalSweeps F R a o B ≤ c*volume a.length) :
    ∃ ls y, Report a ls y c := by
  obtain ⟨L,b⟩ := Roster.make h n F o
  exact b.report e d ((Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ b.faults) _)).trans rare)
    ((Nat.mul_le_mul_left _ b.sweeps).trans first)

end
end Barrier.Lift
