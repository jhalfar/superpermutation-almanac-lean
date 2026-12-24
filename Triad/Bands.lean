-- Adapted from Jay Pantone's L-0047 for the smaller uniform bound. See NOTICE.
import Triad.House
import Triad.Batches

/-! Each depth and column has a single physical pool.
The grade test for each prefix still uses its own tag digits. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}

def crop (n : ℕ) (x : Tag s) : Tag n :=
  fun i => if h : i.val<s then x ⟨i.val,h⟩ else 0

def spread (s : ℕ) (x : Tag n) : Tag s := crop s x

theorem from_crop (x : Tag s) (r : Fin s) (h : r.val<n) : spread s (crop n x) r=x r := by
  simp only [spread,crop,dite_eq_left h,dite_eq_left r.isLt]

theorem restored (l : Block s) (h : l.level.val<n) :
    Triad.key (spread s (crop n l.name)) l.level=l :=
  (Triad.key_eq l.level (fun r e => from_crop _ r (Nat.lt_trans e h))).trans
    (Board.name_id _)

def bandSites (m : Width) (s t : ℕ) (z : Box) :=
  univ.filter (fun l : Site s t => representative m z l)

theorem in_band {m : Width} {l : Site s t} :
    l∈bandSites m s t z ↔ representative m z l := by simp [bandSites]

theorem band_card (m : Width) (s t : ℕ) (z : Box) :
    (bandSites m s t z).card≤m z.height*t := by
  let f (l : Site s t) := (l.1.level.val,l.2)
  have h : (bandSites m s t z).card≤
      (range (m z.height) ×ˢ (univ : Finset (Fin t))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro l e
      exact mem_product.mpr ⟨mem_range.mpr (in_band.mp e).1.2,mem_univ _⟩
    intro l v k w p
    obtain ⟨u,j⟩ := Prod.mk.inj p
    have a := (in_band.mp v).2
    have b := (in_band.mp w).2
    have e : l.1.level=k.1.level := Fin.ext u
    rw [e] at a
    exact Prod.ext (a.symm.trans b) j
  simpa only [card_product,card_range,card_univ,Fintype.card_fin] using h

end
end Barrier.Lift.Layout
