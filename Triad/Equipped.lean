-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.Rent

/-! From a physical placement to the two deterministic bounds needed
for one track. These are uniform over all label and tag maps. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset

variable {α : Type} {g s t n i : ℕ} {D : Mount Display g s t} {d b : Width}

def delta (j : ℕ) : ℝ := 18/(rent j:ℝ)

theorem delta_bounds (j : ℕ) : 0<delta j ∧ delta j≤1 := by
  have head : heads.card=3^8 :=
    (pad_card _).trans (congrArg₂ (fun a b : ℕ => a^b) (ZMod.card 3) grid_size)
  have p : 18 ≤ rent j := by
    rw [rent,head]
    exact (by decide : 18≤3^8*3).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have g : (18:ℝ)≤rent j := by exact_mod_cast p
  have h : 0<(rent j:ℝ) := by linarith
  exact ⟨by unfold delta;positivity,(div_le_one h).mpr g⟩

structure Equipped (D : Mount Display g s t) (d b : Width) (n : ℕ) : Prop where
  sizing : Sized D.K D.c d b
  big : ∀ i, 1≤ i → i≤D.c.H → i+2≤d i
  layout : Listed D (stock D.K D.c) d
  clock : n^2≤D.c.A^D.c.k

namespace Equipped
variable (a : Equipped D d b n) (tag : α → Triad.Tag s) (L : Gap.Labels α) (l : 1≤L.size)

def book := Space.book (space a.sizing) a.sizing.sufficient a.layout

def press : Press α g n Display FreeData :=
  a.book.press tag L (branches D.K D.c.H) l a.clock

theorem low : (a.press tag L l).low (delta (d 0)) := by
  let Y : ℝ := ((branches D.K D.c.H).card:ℝ)*(stock D.K D.c).free.card
  change 2*delta (d 0)*(deck D.K D.c d).card≤Y
  have v : 36*((deck D.K D.c d).card:ℝ)≤rent (d 0)*Y := by
    unfold Y;exact_mod_cast abundant_leaves a.sizing a.big
  have h : 0<(rent (d 0):ℝ) := by exact_mod_cast rent_pos _
  rw [delta]
  field_simp
  linarith only [v]

theorem high {G : ℕ} (h : n≤G*(i+1)^4*volume d D.c.H) :
    (a.press tag L l).high ((64*G:ℝ)*((i:ℝ)+1)^4) := by
  change (n:ℝ)*(stock D.K D.c).free.card≤64*G*((i:ℝ)+1)^4*(deck D.K D.c d).card
  have j : n*(stock D.K D.c).free.card≤64*G*(i+1)^4*(deck D.K D.c d).card := by
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (volume_cost a.sizing))
    exact le_of_eq (by ac_rfl)
  exact_mod_cast j

end Equipped
end
end Barrier.Lift.Wiring
