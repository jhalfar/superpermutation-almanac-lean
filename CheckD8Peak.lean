import HingePeak

namespace SuperpermLowerBounds.Seven.Ports.Hinge.Native
open Diagram T5901

theorem CheckD8Peak :
    Hinge.peak profile Utab8 8 36 48 true 1 1000000 150 0 1 0 1 = false := by
  native_decide

end SuperpermLowerBounds.Seven.Ports.Hinge.Native
