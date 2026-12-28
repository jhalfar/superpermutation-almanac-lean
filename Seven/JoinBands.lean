import PriorSeed
import BatchGlue
import CheckD6Prior

namespace SuperpermLowerBounds.Seven.Diagram
open Ports

theorem k6Verified (a : UpTo 5) (k5 : K16.K5) : K16.K6 :=
  Prior.out6 (Prior.following a k5)
    (Prior.row6 (ds:=11) (nt:=127) (by decide)
      (Bulk.batch_piece Bulk.Native.CheckD6Prior))

end SuperpermLowerBounds.Seven.Diagram
