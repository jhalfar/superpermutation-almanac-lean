import Seven.Joint
import Seven.JsH0
import Seven.JsH1
import Seven.JsH7
import Seven.JsH28
import Seven.JsH49
import Seven.JsH70

namespace SuperpermLowerBounds.Seven
open Djokovic

theorem passH (hK : K16.TheoremK16) (rx : LimitedRX) :
    K16.T2up 48 55 23 :=
  close_high (by decide) (by decide) (by decide) (by decide) hK rx
    (parts (f := tightHigh 48 55 23)
      jsH_0_1 jsH_1_7 jsH_7_28 jsH_28_49 jsH_49_70 jsH_70_91)

end SuperpermLowerBounds.Seven
