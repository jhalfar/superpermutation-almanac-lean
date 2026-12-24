-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Dimensions

/-! The ordinary fields are supported at and above the current level,
with field zero always free for temporary data. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem place_zero (a : Sized K c d b) (x : Badge.Good (stock K c) X) (t : i<max 1 X.place.level) :
    placeAt X.place i=0 := by
  unfold placeAt
  split
  · next e =>
    have q := (range_place a x).2.2
    rw [show X.place.level=0 by omega,a.tree.zero] at q
    omega
  exact no_lower x (by omega)

theorem far_zero (a : Sized K c d b) (x : Badge.Good (stock K c) X) (t : c.H < i) :
    placeAt X.place i=0 := by
  have l := (range_place a x).2.1
  rw [placeAt,ite_eq_right (by omega : i≠X.place.level)]
  exact (limb x _ (by omega)).2 t

theorem address_size (a : Sized K c d b) (x : Badge.Good (stock K c) X) : small d (address X) := by
  intro i
  refine fits ?_
  by_cases l : i<max 1 X.place.level
  · rw [place_zero a x l]
    exact Nat.pow_pos (by decide)
  by_cases u : i≤c.H
  · refine lt_of_le_of_lt ?_ (a.arity (by omega) u)
    unfold placeAt
    split
    · next e => rw [e];exact (range_place a x).2.2
    exact ((limb x _ (by omega)).1 u).le
  rw [far_zero a x (by omega)]
  exact Nat.pow_pos (by decide)

theorem bounds_sign (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    X.sign.count<3^b X.place.level ∧ X.sign.terminal<3^b X.place.level := by
  obtain ⟨_,l,t⟩ := range_place a x
  have y := t.trans_lt (a.below le_rfl l)
  rcases x.place with ⟨p,e,o,s⟩|⟨i,_,o,s⟩
  · rw [o] at l y ⊢
    rw [s]
    refine ⟨y,?_⟩
    change oldR p<3^b p.fromLevel
    unfold oldR
    split
    · have h : p.d-1≤p.fromLevel := by unfold fromLevel;split <;> omega
      exact e.returned.trans_lt (a.below h l)
    exact Nat.pow_pos (by decide)
  rw [s,o,Config.mark,signature]
  rw [o] at y
  split
  · have u : c.A≤3^b c.H := by
      rw [a.chunk];exact Nat.pow_le_pow_right (by decide) (a.cover _ a.tree.positive le_rfl)
    have t : 1<3^b c.H := lt_of_le_of_lt (Nat.succ_le_of_lt (a.tree.live _ a.tree.positive le_rfl))
      (a.below le_rfl le_rfl)
    exact ⟨lt_of_lt_of_le (Nat.mod_lt _ c.pos) u,(Clock.carry_le _ _).trans_lt t⟩
  exact ⟨y,Nat.pow_pos (by decide)⟩

theorem early_sign {j u : ℕ} (a : Sized K c d b) (x : Badge.Good (stock K c) X)
    (lo : X.place.level≤j) (tall : j<c.H) (small : ∀ i, i≤j → K i<3^u) :
    X.sign.count<3^u ∧ X.sign.terminal<3^u := by
  have y := (range_place a x).2.2.trans_lt (small _ lo)
  rcases x.place with ⟨p,e,o,s⟩|⟨i,_,o,_⟩
  · rw [o] at lo y
    rw [s]
    refine ⟨y,?_⟩
    change oldR p<3^u
    unfold oldR
    split
    · have h : p.d-1≤p.fromLevel := by unfold fromLevel;split <;> omega
      exact e.returned.trans_lt (small _ (h.trans lo))
    exact Nat.pow_pos (by decide)
  rw [o] at lo
  change c.H≤j at lo
  omega

theorem phase_short {H : ℕ} {B : Latent} {u : Phase}
    (e : B∈options H) (h : u∈stages H) : short (B u) (phaseWidth u.2) := by
  rw [options,in_range] at e
  exact string_mem.mp (mem_erase.mp (e.1 _ h)).2

theorem options_length {H : ℕ} {B : Latent} {u : Phase}
    (e : B∈options H) (h : u∈stages H) : short (B u) (width u.2) :=
  fun i l => phase_short e h i ((phaseWidth_le u.2).trans l)

theorem small_shadow (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    small d (shadow X) := by
  intro i
  rw [shadow]
  split
  swap
  · exact fun _ _ => rfl
  rename_i h
  apply fits
  obtain ⟨k,l⟩ := h
  rcases x.place with ⟨p,e,o,s⟩|⟨j,_,o,s⟩
  · rw [o] at k l
    change p.fromKind=2 at k
    change p.fromLevel=i+1 at l
    have q : p.op=3 := by unfold fromKind at k;split_ifs at k <;> omega
    rw [fromLevel,ite_eq_right (by omega : p.op≠2)] at l
    rw [s]
    change oldR p<3^d i
    rw [oldR,ite_eq_left q]
    have t := e.returned
    rw [l,Nat.add_sub_cancel] at t
    by_cases v : i=0
    · rw [v,a.tree.zero] at t
      exact t.trans_lt (Nat.pow_pos (by decide))
    have z := (e.legal.first.trans e.legal.last).trans e.legal.high
    exact t.trans_lt (a.arity (by omega) (by omega))
  rw [o] at k
  change kind c.k j=2 at k
  unfold kind at k
  split_ifs at k <;> omega

theorem physical_size (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    small d (physical X) := fun i => (address_size a x i).sub (small_shadow a x i)

theorem signal_short (x : Badge.Good A X) (k : X.place.kind≠2) : X.sign.terminal≤1 := by
  rcases x.place with ⟨p,_,o,s⟩|⟨j,_,o,s⟩
  · rw [o] at k
    change p.fromKind≠2 at k
    rw [s]
    change oldR p≤1
    unfold fromKind at k
    unfold oldR
    split_ifs at * <;> omega
  rw [s,Config.mark,signature]
  split
  · exact Clock.carry_le _ _
  exact Nat.zero_le _

theorem curve_limit {r n j : ℕ} (u : r<3^n) (l : n≤2*j) : curve r j=0 := by
  rw [curve,bend,fits u _ l,fits u _ (by omega),zero_mul,zero_add]

theorem sig_fit (a : Sized K c d b) (x : Badge.Good (stock K c) X) (i : ℕ) :
    short (pulse X i) (pulseWidth (b X.place.level)) := by
  intro j l
  unfold pulseWidth at l
  unfold pulse
  split
  · rfl
  split
  · unfold beacon showAt
    split
    · have h : short (X.B X.face.phase) (width X.place.level) := options_length x.B (stages_mem a x)
      have v := (a.overlay _ (range_place a x).2.1).1
      rw [beaconBit,ite_eq_right (show j/4≠0 by omega),h _ (by omega)]
    rfl
  obtain ⟨v,h⟩ := bounds_sign a x
  split
  · rw [signalCurve]
    split
    · exact curve_limit v (by omega)
    split
    · rw [Pi.neg_apply,curve_limit h (by omega),neg_zero]
    rename_i k
    have q := a.lower _ (range_place a x).2.1
    have u := signal_short x k
    exact fits (n:=1) (by omega : X.sign.terminal<3^1) _ (by omega)
  have t : depthValue X<3^b X.place.level := by
    unfold depthValue
    split
    · exact Nat.pow_pos (by decide)
    exact v
  exact fits t _ (by omega)
end
end Barrier.Lift.Wiring
