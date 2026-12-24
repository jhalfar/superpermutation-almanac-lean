-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Shares
import Triad.ReserveSupport

/-! Assemble all local hypotheses for a single track. -/
namespace Barrier.Lift.Growth
noncomputable section
set_option exponentiation.threshold 1000
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling Assemble
variable {α : Type} {B : ℕ → Type} {i g A b S L D t : ℕ}
  {F : Fleet α B} [Fintype (B i)] {a : List α} {o : α}

theorem minChance_bounds (S : ℕ) : 0<minChance S ∧ minChance S≤1 := delta_bounds _

def rejection (S : ℕ) := 1-minChance S/(1296*3^4)

theorem rejection_bounds (S : ℕ) : 0≤rejection S ∧ rejection S<1 := by
  have q := minChance_bounds S
  unfold rejection
  constructor <;> linarith

theorem supplied {idx : ℕ} (tune : Accuracy S L t D) (fine : 46≤D)
    (n : 2≤a.length) (v : o∈a) (anchor : F.anchor o=true) (m : Census F a i g A b)
    (smaller : idx ≤ phase i) (y : Shares L idx g A a.length)
    (room : RoomFor S (price S idx) a.length F.count)
    (lab : Gap.Labels (B i)) (u : lab.size=(A:ℤ)) :
    Supply F a o g i (rejection S) (maxFee S) := by
  have j := y.anchors
  obtain ⟨b',H,q,precise⟩ := choose_track tune.start room
  let J : Ticketed S g a.length idx t := ⟨b',H,q,by omega,tune.tape,tune.budget⟩
  have l : 1≤lab.size := by rw [u];exact_mod_cast y.positive
  let R := fun τ : B i → Tag J.s => J.press τ lab l
  have high (τ : B i → Tag J.s) : (R τ).high (maxFee S*((phase i:ℝ)+1)^4) := by
    refine le_trans (J.high τ lab l) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by unfold maxFee; positivity)
    exact pow_le_pow_left₀ (by positivity) (add_le_add (by exact_mod_cast smaller) le_rfl) 4
  refine supply (Lottery.all (B i → Tag J.s)) R m.plain v (minChance_bounds S).1.le
    (fun _ => ?_) high (fun _ => J.low _ _ _) ?_
  · change ((residents F a i).card:ℤ)≤lab.size
    rw [m.roster,u]
  obtain ⟨r,c⟩ := composition m.size (by omega)
  obtain ⟨μ,w⟩ := iid_exists (ι:=Fin g) (r.cell_finite J.s (a.length+3))
  have z := Ticketed.exception_prob (F:=J) tune fine (y.proportions c) w n (y.abundant c)
    ((Nat.le_self_pow (by decide : 10≠0) _).trans room.scale) (le_trans (Nat.pow_pos (by decide)) room.many) precise
  refine m.reserved (Q:=fun τ => (R τ).typical) v anchor n j c w J.excess (shortfall A)
    J.reserve_uses J.reserve_size z.1 z.2 ?_
  exact fun _ _ _ _ h e => Ticketed.typical h e lab u l

end
end Barrier.Lift.Growth
