import Seven.Joint
import Seven.JsD0
import Seven.JsD1
import Seven.JsD7
import Seven.JsD28
import Seven.JsD49
import Seven.JsD70

namespace SuperpermLowerBounds.Seven
open Djokovic

theorem passD (hK : K16.TheoremK16) (rx : LimitedRX) :
    K16.T2up 32 39 17 :=
  close_high (by decide) (by decide) (by decide) (by decide) hK rx
    (parts (f := tightHigh 32 39 17)
      jsD_0_1 jsD_1_7 jsD_7_28 jsD_28_49 jsD_49_70 jsD_70_91)

end SuperpermLowerBounds.Seven
