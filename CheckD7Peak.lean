import HingePeak

namespace SuperpermLowerBounds.Seven.Ports.Hinge.Native
open Diagram T5901

theorem CheckD7Peak :
    Hinge.peak profile Utab7 7 36 54 true 1 1000000 150 10 31 0 31 = false := by
  native_decide

end SuperpermLowerBounds.Seven.Ports.Hinge.Native
