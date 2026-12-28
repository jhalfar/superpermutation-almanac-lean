import PriorSeed
import BatchGlue

/- Join arbitrary checked batches with the following endpoints, so that
   the cost of each interval is independent of the order of compilation. -/
namespace SuperpermLowerBounds.Seven.Diagram
open Ports T5901

def Checked5 (a b : Nat) : Prop :=
  Bulk.residueBatch profile D16tab 5 38 66 1 1000000 150 13 787 0 1 a b = false

theorem assemble5 (base : UpTo 5)
    (h0 : Checked5 0 100)
    (h100 : Checked5 100 200)
    (h200 : Checked5 200 300)
    (h300 : Checked5 300 400)
    (h400 : Checked5 400 500)
    (h500 : Checked5 500 600)
    (h600 : Checked5 600 700)
    (h700 : Checked5 700 787) : K16.K5 := by
  have p0 := Bulk.batch_piece h0
  have p100 := Bulk.batch_piece h100
  have p200 := Bulk.batch_piece h200
  have p300 := Bulk.batch_piece h300
  have p400 := Bulk.batch_piece h400
  have p500 := Bulk.batch_piece h500
  have p600 := Bulk.batch_piece h600
  have p700 := Bulk.batch_piece h700
  apply Prior.out5 base
  apply Prior.row5 (ds:=13) (nt:=787) (by decide)
  exact Bulk.append
    (Bulk.append (Bulk.append p0 p100) (Bulk.append p200 p300))
    (Bulk.append (Bulk.append p400 p500) (Bulk.append p600 p700))

end SuperpermLowerBounds.Seven.Diagram
