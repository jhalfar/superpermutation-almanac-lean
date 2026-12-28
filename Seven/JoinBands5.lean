import PriorAssemble5
import CheckD5Prior0
import CheckD5Prior100
import CheckD5Prior200
import CheckD5Prior300
import CheckD5Prior400
import CheckD5Prior500
import CheckD5Prior600
import CheckD5Prior700

/- Row 5 of the kernel from eight checked batches covering 0..787.
   The batches use the full D16 table, so the rows 0..4 enter as a premise. -/
namespace SuperpermLowerBounds.Seven.Diagram
open Ports

theorem k5Verified (a : UpTo 5) : K16.K5 :=
  assemble5 a
    Bulk.Native.CheckD5Prior0
    Bulk.Native.CheckD5Prior100
    Bulk.Native.CheckD5Prior200
    Bulk.Native.CheckD5Prior300
    Bulk.Native.CheckD5Prior400
    Bulk.Native.CheckD5Prior500
    Bulk.Native.CheckD5Prior600
    Bulk.Native.CheckD5Prior700

end SuperpermLowerBounds.Seven.Diagram
