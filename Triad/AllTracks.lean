-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.CountLetters

/-! Choose the track parameters and the common alphabet once, and
apply the local construction separately on all occupied tracks. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {α : Type} {a : List α} {x o : α} {n i j g S L A T D t M : ℕ}

theorem amount_decreases (l : 100≤L) (n : ℕ) (e : j < i) :
    amount n L i ≤ amount n L j := by
  have p : phase j ≤ phase i := by
    unfold phase stair
    exact Nat.add_le_add_left (Nat.div_le_div_right e.le) _
  have d : charge n j ≤ charge n i := min_le_min_right _ p
  apply Nat.div_le_div_left
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ d) _)
  unfold divisor
  exact Nat.mul_pos (by omega) (by positivity)

theorem scale_ok (w : WindowSize S L a.length T) (d : a.Nodup) (v : o∈a) :
    Scale (trackFleet o w.space) a o (rejection S) (maxFee S) := by
  refine ⟨d,v,w.size,w.count,⟨by change 1≤T;have := w.two;omega,w.lower⟩,?_,?_,rejection_bounds S,w.rate,?_,?_,?_,?_⟩
  · intro i e
    obtain ⟨_,r⟩ := stock_count d w.space e (w.strip e).positive o
    rw [r.roster]
    exact w.population_size e
  · intro i e
    have p := (w.strip e).positive
    obtain ⟨_,t⟩ := stock_count d w.space e p o
    rw [t.roster]
    exact p
  · unfold maxFee
    positivity
  · unfold rejection
    linarith [(minChance_bounds S).2]
  · intro i e
    have p := w.strip e
    obtain ⟨_,t⟩ := stock_count d w.space e p.positive o
    rw [t.roster]
    have lo := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ((w.degree (by decide)).trans p.scale)
    exact le_trans (le_trans (by decide : 4≤100) (w.dilute.trans w.small)) lo
  intro i e j m
  have r : j<T := m.trans e
  obtain ⟨_,t⟩ := stock_count d w.space e (w.strip e).positive o
  obtain ⟨_,y⟩ := stock_count d w.space r (w.strip r).positive o
  rw [t.roster,y.roster]
  exact amount_decreases w.dilute _ m

theorem tracks_available (tune : Accuracy S L t D) (fine : 46≤D)
    (w : WindowSize S L a.length T) (d : a.Nodup) :
    Provided a (rejection S) (maxFee S) := by
  obtain ⟨o,u,v⟩ := has_anchor d w.space
  refine all_supplied (scale_ok w d u) v (fixed_count d L T) (fun i => deal_exists _ _ _) ?_
  intro i e
  have p := w.strip e
  obtain ⟨_,m⟩ := stock_count d w.space e p.positive o
  refine supplied tune fine w.size u v m (min_le_left _ _) p (w.paid tune.start) (labels _) ?_
  change ((max 1 (amount a.length L i):ℕ):ℤ)=_
  rw [max_eq_right p.positive]

theorem all_large :
    ∃ (q C : ℝ) (K : ℕ), ∀ {α : Type} (a : List α), a.Nodup → K≤a.length → Provided a q C := by
  obtain ⟨S,L,t,y⟩ := tune 46
  obtain ⟨K,z⟩ := windows S y.dilute
  refine ⟨rejection S,maxFee S,K,?_⟩
  intro α a h p
  obtain ⟨T,w⟩ := z _ p
  exact tracks_available y le_rfl w h

theorem upper_word : Assemble.Upper := by
  obtain ⟨q,C,K,h⟩ := all_large
  exact from_tracks ⟨q,C,K,fun a d v _ => h a d v⟩

end
end Barrier.Lift.Growth
