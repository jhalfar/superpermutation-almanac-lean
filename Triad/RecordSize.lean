-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.AddressSize

/-! Two noninterfering groups of temporary slots, both below the
common cut of any two adjacent levels. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem note_limit {r : Record} (t : inRange h j r) : short (code r) (j/16+9) := by
  cases r with
  | none => exact fun _ _ => rfl
  | some n =>
    have e := (t n rfl).2.2
    exact fun i u => support n e u

theorem note_min {r : Record} (t : inRange h j r) : short (code r) (width j) := by
  by_cases z : 4 ≤ j
  · rw [show width j=j/16+9 by unfold width;omega]
    exact note_limit t
  cases r
  · exact fun _ _ => rfl
  rename_i n
  have e := (t n rfl).2.2
  intro i l
  unfold width at l
  simp only [code,ite_eq_right (by omega : ¬i<6)]
  exact fits (by omega : n.level+1 < 3^2) _ (by omega)

theorem note_space (x : Badge.Good (stock K c) X) (i : ℕ) :
    short (records X i) (width X.place.level) ∧ short (stubs X i) (width X.place.level) := by
  obtain ⟨p,r,e⟩ := x.copies
  unfold records stubs Copies.logs Copies.receipts
  constructor
  · split
    · exact note_min p
    split
    · exact note_min r
    exact fun _ _ => rfl
  split
  · exact note_min e
  exact fun _ _ => rfl

theorem check_space (x : Badge.Good (stock K c) X) (i : ℕ)
    (t : width X.place.level≤2*i) : pageCheck X.log.page i=0 := by
  obtain ⟨p,r,e⟩ := x.copies
  have g (a : Record) (h : short (code a) (width X.place.level)) : bend (code a) i=0 := by
    rw [bend,h _ t,h _ (by omega),zero_mul,zero_add]
  rw [pageCheck,Pi.sub_apply,Pi.add_apply,g _ (note_min p),g _ (note_min r),g _ (note_min e),
    add_zero,sub_zero]

theorem merged_space (x : Badge.Good (stock K c) X) (i : ℕ) :
    short (merged X i) (width X.place.level) := by
  intro k l
  obtain ⟨p,q⟩ := note_space x i
  rw [merged,Pi.sub_apply,Pi.sub_apply,p _ l,q _ l,sub_zero]

theorem temp_size (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    short (temporary X) (start d (max 1 (X.place.level-1))) := by
  have h := (range_place a x).2.1
  obtain ⟨_,u⟩ := a.overlay _ h
  unfold temporary foldPacket
  refine short_weave (j:=X.place.level) (y:=headLanes (merged X))
    (z:=pairedLanes (merged X) (pageCheck X.log.page)) (sig_fit a x) ?_ ?_ u ?_ ?_
  · intro i
    rw [headLanes]
    split
    · exact merged_space x _
    exact fun _ _ => rfl
  · intro i
    rw [pairedLanes]
    split
    · exact merged_space x _
    split
    · exact fun k l => check_space x k (by omega)
    exact fun _ _ => rfl
  swap
  · intro _ low i l
    have chk := check_space x i (by unfold width; omega)
    simpa only [pairedLanes,ite_eq_right (by decide : (1:ℕ)≠0),
      ite_eq_right (by decide : (1:ℕ)≠3),ite_eq_right (by decide : (3:ℕ)≠0),
      ite_true,Pi.zero_apply,zero_add] using chk
  intro small low i k last extra
  by_cases tiny : X.place.level≤2
  swap
  · have hi : X.place.level=3 := by omega
    have f : start d 2<112 := by rw [hi] at small; exact small
    have w := a.third f
    obtain ⟨v,t⟩ := early_sign a x low w.1 w.2
    obtain ⟨m,hy⟩ := extra hi
    unfold pulse
    split
    · rfl
    split
    · rw [signalCurve]
      split
      · exact curve_limit v (by omega)
      split
      · rw [Pi.neg_apply,curve_limit t (by omega),neg_zero]
      rename_i u
      exact fits (n:=1) (lt_of_le_of_lt (signal_short x u) (by decide)) _ (by omega)
    have dep : depthValue X<3^32 := by
      unfold depthValue
      split
      · exact Nat.pow_pos (by decide)
      exact v
    exact fits dep _ (by omega)
  have p : short (X.B X.face.phase) (phaseWidth X.place.level) :=
    phase_short x.B (stages_mem a x)
  rw [phaseWidth,ite_eq_left (show X.place.level<3 by omega)] at p
  have small' : start d 1 < 112 := by
    rwa [max_eq_left (show X.place.level-1 ≤ 1 by omega)] at small
  obtain ⟨v,t⟩ := early_sign a x tiny a.tall (a.early small')
  unfold pulse
  split
  · rfl
  split
  · unfold beacon showAt
    split
    · rw [beaconBit,ite_eq_right (by omega : ¬ k/4=0),p _ (by omega)]
    rfl
  split
  · rw [signalCurve]
    split
    · exact curve_limit v (by omega)
    split
    · rw [Pi.neg_apply,curve_limit t (by omega),neg_zero]
    rename_i u
    exact fits (n:=1) (lt_of_le_of_lt (signal_short x u) (by decide)) _ (by omega)
  have f : depthValue X<3^24 := by
    unfold depthValue
    split
    · exact Nat.pow_pos (by decide)
    exact v
  exact fits f _ (by omega)

theorem Sized.sufficient (a : Sized K c d b) : Sufficient (stock K c) d := by
  intro X x j r m
  obtain ⟨l,t,h⟩ := r
  refine ⟨physical_size a x,?_,(temp_size a x).extend (start_mono d (by omega))⟩
  intro i u
  rw [physical,Pi.sub_apply,address,place_zero a x (by omega),trits_zero,shadow]
  split
  swap
  · exact sub_zero _
  rename_i v
  obtain ⟨k,w⟩ := v
  have g := m k
  have q : i=0 := by omega
  rcases x.place with ⟨p,e,o,y⟩|⟨j,_,o,y⟩
  · rw [o] at k w
    change p.fromKind=2 at k
    change p.fromLevel=i+1 at w
    have d : p.op=3 := by unfold fromKind at k;split_ifs at k <;> omega
    rw [fromLevel,ite_eq_right (by omega : p.op≠2)] at w
    have t := e.returned
    rw [w,Nat.add_sub_cancel,q,a.tree.zero] at t
    rw [y]
    change 0 - trits (oldR p) = 0
    rw [oldR,ite_eq_left d,Nat.eq_zero_of_le_zero t,trits_zero,sub_zero]
  rw [o] at k
  change kind c.k j=2 at k
  unfold kind at k
  split_ifs at k <;> omega

def lines (H : ℕ) (d : Width) := rangeSet (range (H+1)) (fun i => strings (d i)) 0

theorem lines_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    combine d (physical X) (temporary X)∈lines c.H d := by
  refine in_range.mpr ⟨?_,?_⟩
  · intro i _
    exact string_mem.mpr fun k t => ite_eq_right (not_lt.mpr t)
  intro i h
  rw [mem_range] at h
  have r := (range_place a x).2.1
  have w : max 1 (X.place.level-1) ≤ i := by omega
  funext k
  have t := temp_size a x (start d i+k) ((start_mono d w).trans (by omega))
  have v : ¬(X.place.kind=2 ∧ X.place.level=i+1) := by omega
  simp only [combine,physical,Pi.sub_apply,shadow,ite_eq_right v,sub_zero,address,far_zero a x (by omega : c.H < i),trits_zero,t,Pi.zero_apply,add_zero,ite_self]

end
end Barrier.Lift.Wiring
