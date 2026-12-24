import Triad.ReserveEvents
import Triad.BeforeConditioning

-- A common half-array contains the tests at every height.
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {S n i g t : ℕ}

namespace Ticketed
variable (F : Ticketed S g n i t)

def inspected (n g : ℕ) := (univ : Finset (Fin g)).filter (fun j => j.val < (n+1)/2)

theorem reserve_size (F : Ticketed S g n i t) : 2*(inspected n g).card ≤ n+1 := by
  have t : (inspected n g).card ≤ (range ((n+1)/2)).card := by
    refine card_le_card_of_injOn Fin.val ?_ ?_
    · exact fun _ e => mem_range.mpr (mem_filter.mp e).2
    exact fun _ _ _ _ h => Fin.ext h
  rw [card_range] at t
  omega

theorem within {ι : Type} {S : Finset ι} (f n : ι → ℕ) (r : ℕ) {x : ι} (h : x ∈ S) :
    beginAt S f n r x+n x≤r+∑ y∈S, n y :=
  _root_.Barrier.Lift.Layout.enough (insert_subset_iff.mpr ⟨h,filter_subset _ _⟩)

theorem placed (a : Branch) : family F.rooms.P a ⊆ inspected n g := by
  intro j u
  obtain ⟨r,k,_⟩ := (mem_filter.mp u).2
  let R := F.rooms.mapOut
  have e : j∈tiles R.S (origin R.S) R.length (F.s*t) g (footprint r) := k
  obtain ⟨m,_,l⟩ := tiles_mem.mp e
  have x := within (origin R.S) R.length (F.s*t) m
  have size : F.s*t + ∑ p∈R.S, R.length p ≤ (n+1)/2 := by
    have budget := gap_budget (g:=(n+1)/2) F.track (by omega) F.trials
    exact (Nat.add_le_add_left (total_cost F.rooms.dims F.rooms.lower F.rooms.trials) _).trans budget
  exact mem_filter.mpr ⟨mem_univ _,l.trans_le (x.trans size)⟩

theorem reserve_uses : Uses (inspected n g) F.excess := by
  intro X Y e
  have f (h : ℕ) (a : Branch) : F.faults h a X = F.faults h a Y :=
    ((broken_on F.rooms.P (upper S) h a).enlarge (F.placed a)) X Y e
  unfold excess over countFaults
  simp_rw [f]

end Ticketed
end
end Barrier.Lift.Growth
