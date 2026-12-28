import PivotBulkK
import PivotFlashK
import Seven.Profile
import LowerBounds.K16Thm

/- Use the previous full D16 rows, already proved in increasing order.
   The final reference to Utab only changes the cap for the current row. -/
namespace SuperpermLowerBounds.Seven.Ports.Prior
open Diagram T5901
open PS (capF SeqCapLt)
open Flash (BaseRows advanceRows)
open Braid (Full)

abbrev Step (s bot hi : Nat) := BaseRows s → K16.FRow D16tab s bot hi

theorem transfer {P : List (List Nat)} {s bot hi : Nat}
    (size : hi + 6*s ≤ 96)
    (low : ∀ i, i < bot+1 → capF P s i ≤ capF D16tab s i)
    (high : ∀ i, i < hi+1 → capF D16tab s i ≤ capF P s i)
    (base : BaseRows s) (h : Step s bot hi) : K16.FRow P s bot hi := by
  intro _ seed
  have up := h base (K16.lowE _ _ base size) (K16.capWeaken seed (le_refl _) low)
  exact K16.capWeaken up (le_refl _) high

theorem row5 {ds nt : Nat} (hn : 0 < nt)
    (h : Bulk.Piece profile D16tab 5 38 66 150 ds nt 0 nt) :
    Step 5 37 66 := by
  intro base
  exact Bulk.standard (bot:=37) hn (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (base 4 (by decide)) h

theorem out5 (base : BaseRows 5) (h : Step 5 37 66) : K16.K5 :=
  transfer (P:=Utab5) (by decide) (by decide +kernel) (by decide +kernel) base h

theorem row6 {ds nt : Nat} (hn : 0 < nt)
    (h : Bulk.Piece profile D16tab 6 38 60 150 ds nt 0 nt) :
    Step 6 37 60 := by
  intro base
  exact Bulk.standard (bot:=37) hn (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (base 5 (by decide)) h

theorem out6 (base : BaseRows 6) (h : Step 6 37 60) : K16.K6 :=
  transfer (P:=Utab6) (by decide) (by decide +kernel) (by decide +kernel) base h

end SuperpermLowerBounds.Seven.Ports.Prior
