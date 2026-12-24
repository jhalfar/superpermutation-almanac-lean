import Triad.SpanDispatch

-- Pay for each earlier disappearance only in a gap used by the winning track.
namespace Barrier.Lift
noncomputable section
open Passage Tracks Gap Finset
open scoped Classical
variable {α : Type} {β : ℕ→Type} {g i : ℕ}
  {M : Mask g} {F : Fleet α β} {C : Contest β g} {W : Gaps α g}

def activeGaps (F : Fleet α β) (i : ℕ) (W : Gaps α g) :=
  univ.filter (fun u => 0<Policy.occupancy (F.data W) i u)
def cleared (F : Fleet α β) (C : Contest β g) (i : ℕ) (W : Gaps α g) (u : Fin g) :=
  ∀ j∈range i, (C.check j).corrected (F.data W j) u=0
def priorLoad (F : Fleet α β) (i : ℕ) (W : Gaps α g) :=
  total (Policy.occupancy (F.data W)) (range i)
def penalty (F : Fleet α β) (C : Contest β g) (i : ℕ) (W : Gaps α g) :=
  ∑ u∈(activeGaps F i W).filter (cleared F C i W), priorLoad F i W u

theorem penalty_le (F : Fleet α β) (C : Contest β g) (i : ℕ) (W : Gaps α g) :
    penalty F C i W ≤ i := by
  apply Nat.le_trans _ (card_range i).le
  apply excess (Policy.occupancy (F.data W)) ((C.policy F.count).fixed (F.data W)) (range i) (range i)
    (fun j => (C.check j).excess (F.data W j))
  intro u m
  have t := (mem_filter.mp m).2
  unfold Passage.mask
  apply sum_eq_zero
  intro j hj
  rw [ite_eq_left hj]
  exact t _ hj

theorem Contest.Claim.penalty_cost (h : C.Claim F.count i M (F.data W))
    (S : Finset (Fin g)) (e : ∀ u∈S, M u=0) (f : S⊆activeGaps F i W) :
    ∑ u∈S, F.load i W u ≤ penalty F C i W+1 := by
  obtain ⟨l,Z,_,r,d,_⟩ := h
  let V := winner (C.policy F.count).test Z (behind F.count i)
  let O := (range F.count).erase i
  let occ := Policy.occupancy (F.data W)
  let fix := (C.policy F.count).fixed (F.data W)
  have lo : range i⊆O := by
    intro j m
    have := mem_range.mp m
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have zero (u : Fin g) (s : u∈S) (j : ℕ) (m : j∈O) :
      (if j∈adjust i V then fix j u else occ j u)=0 := by
    have x := single_le_sum (f:=fun j => if j∈adjust i V then
      (C.policy F.count).fixed Z j u else Policy.occupancy Z j u) (fun _ _ => Nat.zero_le _) m
    change _≤C.mask F.count i Z u at x
    rw [r,e u s] at x
    unfold fix occ
    unfold Policy.fixed Policy.occupancy at x ⊢
    rw [d _ (mem_erase.mp m).1] at x
    exact Nat.eq_zero_of_le_zero x
  have before : S⊆(activeGaps F i W).filter (cleared F C i W) := by
    intro u s
    refine mem_filter.mpr ⟨f s,?_⟩
    intro j m
    have y := zero u s j (lo m)
    rw [ite_eq_left (early V (mem_range.mp m))] at y
    exact y
  have cost : ∑ u∈S, total occ (O \ range i) u ≤ V.toFinset.card := by
    apply excess occ fix (O \ range i) V.toFinset (fun j => (C.check j).excess (F.data W j))
    intro u s
    unfold Passage.mask
    apply sum_eq_zero
    intro j m
    obtain ⟨p,q⟩ := mem_sdiff.mp m
    simpa only [adjust,mem_union,q,false_or] using zero u s j p
  have split (u : Fin g) : F.load i W u=priorLoad F i W u+total occ (O \ range i) u := by
    exact (add_comm _ _).trans (sum_sdiff lo (f:=fun j => occ j u)) |>.symm
  simp only [split,sum_add_distrib]
  exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg before (by intros;omega))
    (Nat.le_trans cost (by cases V <;> simp))

variable {R : Relays β g} {a : List α} {o : α} {K : List (Trip α g)}

theorem Batch.billed (h : Batch F R o i M K)
    (w : R.Claim F.count i M (F.data W)) (c : ∀ T∈K, F.load i W=F.load i T.W)
    (d : ∀ T∈K, population (F.data W i)=population (F.data T.W i)) :
    charge K ≤ 2*K.length+2*(penalty F R.toContest i W+1) := by
  let S := (K.map Trip.j).toFinset
  have b : ∀ j∈S, M j=0 := by
    intro j u
    obtain ⟨t,f,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    exact R.clear _ _ _ _ _ _ (h.all _ f).runs
  have f : S⊆activeGaps F i W := by
    intro j u
    obtain ⟨t,f,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Policy.occupancy,d _ f,F.size,population,project,(h.all _ f).valid.target.project]
    exact Nat.zero_lt_succ _
  have z := w.penalty_cost S b f
  unfold S at z
  rw [List.sum_toFinset _ h.once,List.map_map] at z
  have toll : (K.map (fun T => T.toPair.r.length)).sum ≤ penalty F R.toContest i W+1 := by
    refine le_trans (List.sum_le_sum ?_) z
    intro t m
    rw [Function.comp_apply,c _ m]
    exact Fleet.load_at (h.all _ m).valid
  unfold charge Trip.fee
  rw [List.sum_map_mul_left,List.sum_map_add,List.map_const',List.sum_replicate,smul_eq_mul]
  omega

open Paths Catalogue
variable {P Q : Point α g} {A : Trace (Point α g) g}
  {B : Catalogue β g} {u v : Port α} {L : List (Edge α g)} {E : Edge α g}

theorem Full.resident_count (h : Full F R a o i M P A Q) {d} (w : d∈A) :
    population (F.data P.W i)=population (F.data d.s.W i) := by
  induction A generalizing P
  · contradiction
  rename_i e rest ih
  rw [←h.part.1]
  rcases List.mem_cons.mp w with rfl|p
  · rfl
  exact h.part.2.1.population.trans (ih h.part.2.2 p)

theorem Dispatch.bill (p : Dispatch F R o L E u K v)
    (h : Roster F R a o B L) (e : E∈L) :
    charge K ≤ 2*K.length+2*(penalty F R.toContest E.track E.s.W+1) := by
  apply (p.batch h e).billed (h.get e).full.start.claim
  · intro T y
    obtain ⟨_,t,b⟩ := List.mem_map.mp (p.entry y)
    have r := (h.get e).full.constant t
    rw [b] at r
    exact r
  intro T y
  obtain ⟨_,t,b⟩ := List.mem_map.mp (p.entry y)
  have r := (h.get e).full.resident_count t
  rw [b] at r
  exact r

end
end Barrier.Lift
