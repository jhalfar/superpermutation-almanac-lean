import TwinReady
import CheckK1A404D28M19
import BatchGlue
import CheckK0A493M8
import CheckK1A632M8
import Fast7.BK1P3D18N673A633B634PeakQ1C1000000
import CheckK0A494M11
import AlmanacDefs
import Seven.Grid

/- The assertion about the remaining indices is evaluated by the kernel.
   The computation certificates used to remove each index enter through
   the imported theorem Grid.finish. -/
namespace SuperpermLowerBounds.Seven.Prefix.Grid

theorem no_parents_left : parents = [] := by decide +kernel

theorem all_T : Remaining := by
  intro i hi
  simp [no_parents_left] at hi

/-- All the arithmetic and geometric cases have been discharged. -/
theorem after_T : AfterRows := finish all_T

open SuperpermLowerBounds.Seven.Ports

theorem first_493 :
    Bulk.Piece Wind.p3 T5901.D16tab 0 66 96 150 18 509 493 494 :=
  Bulk.batch_refine (nt:=509) (m:=8) (q:=1) (cap:=1000000)
    (by decide) (by decide) Bulk.Native.CheckK0A493M8

theorem second_632 :
    Bulk.Piece Wind.p3 T5901.D16tab 1 56 90 150 18 673 632 633 :=
  Bulk.batch_refine (nt:=673) (m:=8) (q:=1) (cap:=1000000)
    (by decide) (by decide) Bulk.Native.CheckK1A632M8

theorem second_633 :
    Bulk.Piece Wind.p3 T5901.D16tab 1 56 90 150 18 673 633 634 :=
  Bulk.peak_part Bulk.Native.BK1P3D18N673A633B634PeakQ1C1000000

theorem by_eleven :
    Bulk.Piece Wind.p3 T5901.D16tab 0 66 96 150 18 509 494 495 :=
  Bulk.batch_refine (nt:=509) (m:=11) (q:=1) (cap:=1000000)
    (by decide) (by decide) Bulk.Native.CheckK0A494M11

theorem second_404 :
    Bulk.Piece Wind.p3 T5901.D16tab 1 56 90 150 18 673 404 405 :=
  Twin.peak_part (nt:=673) (tp:=404) (level:=28) (parts:=19) (q:=1) (cap:=1000000)
    (by decide) Twin.Native.CheckK1A404D28M19

/-- Every word over seven letters which covers all seven-letter permutations
    has at least 5901 letters. -/
theorem s7_lower (w : List (Fin 7)) (h : SuperpermutationBounds.Covers w) : 5901 ≤ w.length :=
  after_T (Bulk.append first_493 by_eleven) (Bulk.append second_632 second_633) second_404 w h

/-- Convert the Almanac predicate to the form used by the search proof. -/
theorem covers_of_almanac {n : Nat} {w : List (Fin n)}
    (hw : Almanac.IsSuperpermutation n w) : SuperpermutationBounds.Covers w := by
  intro p hlen hnd
  obtain ⟨u, v, huv⟩ : ∃ s t, s ++ p ++ t = w := hw p hnd hlen
  exact ⟨u, v, huv.symm⟩

theorem lower_seven : Almanac.LowerBoundAt 7 5901 :=
  fun w hw => s7_lower w (covers_of_almanac hw)

end SuperpermLowerBounds.Seven.Prefix.Grid
